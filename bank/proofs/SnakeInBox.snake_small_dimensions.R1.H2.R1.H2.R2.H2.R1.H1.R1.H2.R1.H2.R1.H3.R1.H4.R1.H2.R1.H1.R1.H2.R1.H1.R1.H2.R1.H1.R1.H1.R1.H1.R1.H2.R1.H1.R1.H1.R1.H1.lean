import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022725570691) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 92919001391241))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42332338626565)))) (.fork (.fork (leaf 42333143932933) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (leaf 112711552966797)) (.fork (leaf 1171471) (.fork (leaf 25839664226311) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43432789811215) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113810124955783) (leaf 1187857)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 1237015) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47830836371463)) (.fork (leaf 47832447049751) (leaf 47832446984199))) (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782210711) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 31337759301653) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))))) (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 122606218076311) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528357404677) (leaf 88255274414894044227608610)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 126945623585576176900653188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005875298439) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 22542605918217) (leaf 31338833158153)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59927477723179) (.fork (leaf 33538124849165) (leaf 59927477723173)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 95119232770189) (leaf 103915460059277)) (.fork (leaf 103915460010125) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 61026049810471) (leaf 61027123585067)) (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 105015105904807) (leaf 96218744414351)) (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (.fork (leaf 106114751733905) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 33538661720085))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)) (.fork (leaf 134702859460773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161687)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 105015642841255) (leaf 135802505322675)) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 1564735) (leaf 35738356211759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 64) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921)))))) (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681115943859833552900)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))) (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))))) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398))) (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57729259986953) (.fork (leaf 57730333745221) (leaf 57729259970569))))) (.fork (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 51132458688581)) (.fork (leaf 59928551710789) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 59929625468997)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121510062301381) (leaf 130306155323589)))) (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 52232104534087)) (.fork (leaf 61028197556239) (.fork (leaf 61029271330887) (leaf 61028197523471)))) (.fork (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 131405666967751) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)))) (.fork (.fork (leaf 1712209) (leaf 62128917192783)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858316945) (leaf 140244250521373594172883144)) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (.fork (leaf 134705007239381) (leaf 134704738771141)) (.fork (leaf 134704738771093) (.fork (leaf 121510330671253) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 47834326425623) (leaf 65427317907527)) (.fork (leaf 52232641372183) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))))) (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038389123694614) (leaf 135804250415303)))) (.fork (.fork (leaf 1777753) (leaf 53332287348809)) (.fork (leaf 53332287348761) (.fork (leaf 66526963769417) (leaf 53332287234073))))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 136903762043033)) (.fork (leaf 136903762026649) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (leaf 68725987057741))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699514015)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051105) (leaf 53332555800609)))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (leaf 15504007331))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))))) (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (.fork (leaf 134705544192165) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 57731273482279) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 62129453998121) (.fork (leaf 136904835915945) (leaf 136904835899561)))) (.fork (.fork (leaf 147497805479605312215908520) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (leaf 1974385))) (.fork (.fork (leaf 62129856946281) (leaf 62129856913457)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582258228) (.fork (leaf 112434528969722038816768052) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 2023543)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (leaf 136905775554777))) (.fork (.fork (leaf 141303956299993) (leaf 136905641238745)) (.fork (leaf 141303956185305) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16980599003)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889919)) (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4227337) (leaf 4276489))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276537)))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4325725))))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4227437) (leaf 4243821))) (.fork (.fork (leaf 4292973) (leaf 4309357)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4522397)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4555183) (leaf 4407731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4555189) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4424129) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4538829)))))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4538831) (.fork (leaf 4424145) (leaf 4456913)))) (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4440531) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4538837) (.fork (leaf 4456927) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4424169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (leaf 4456951))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (leaf 745483))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (leaf 1925139))) (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096)))))) (.fork (.fork (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (leaf 15771828248))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 100066832859176)))))) (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 16308830248) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 11543470124)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 15771992108)) (.fork (leaf 11543666732) (leaf 16308863020))) (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))))) (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 112162400469046) (.fork (leaf 12214558774) (leaf 14698332214))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (leaf 942139))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))))) (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 113263388508236) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 13825171534) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 1925211) (leaf 1925339)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0506b185e4255331f7d16748388c1a461f2306018276c1bb60a8b0f458252c14d61f6b0ba5835ac2dd63d19047c88c6678a236689e8cc5ad410722119049085ae448a20ad11e7048466100216b5047e8d9a466d20cf90bcc88fa41a3e1eb9055c8240c3cbe0ad90f6c85bbc1b3e0dc50402830143fca0d63045285b042f2123e9840085ad411fa09c511c887e14108a0ad1048982284180a16ef056c8236412060d9f06dc8b4a43cbd2ce98b5a823f46a1239490b77837146f523669067c85de417863b6999b48fa0256d32d890fc24cda6180208c90f738379c17ce0b7b067d827ec100e170704c387bec60d136698600823241c8e0d4705a382dec19f616fb06bd85a1c140e0c871834c2d041692174904108f2226f530c010b5a87df411fa17991ea48598c1ac609df10648f72410722a290481827643db20b4106cf835ec4d820b7b040e85c1c17be0b490ba4827c410e23529060187b8c68621f13068f87cec15720a8b0f2f82bac5a531fe504b24d4a62d6a09db06ed82a2c3d161f6b06b58229447221fe51cf08347a545308010fbe8350c3d720c03068f8276c1bb60a8b0f458252c14d6174b06b5820143f0a23910bc88280415a13dc9840087df411fa22c904818350c180609db05458252c14d608050bc8828043e8227509164c300411fa09d9062182d0411f228c986bd8c32616f60e469064c30043dce0be705bd827ec2e0e1efb0ba48308416813d4986028224c2cd625498f45822ea72930c01047e8f58473123d89066c82b6411b20b4104818367c1af60b7b0b8382d242e9209f104388b4242d6a083906dc8797c3fca09651c3082bac15161f6a9ec4cc50411f92d89856882a841a421ecc9cc4c300411921ee706f382f9c16f60cfb04fd8201c2e0e09870f7d8a982791309711a304b226180208fd0b8387c1c110e0b7b0fbd833ec1af616870f7382fec140e0b4104818210c41c12d098b51823e26a1308c90b5a823f412423c5117788fbc4138a0dc5068f85bbc2d7209d10bbc823e42e620ad90528824144be20b7b0b8382d241a121ea90f438261c3ef60cfb06e38379c198a0dc30481497c61192168704e38c7c63d5208b50fa24fbc65fc220f09778c300411fa0807050382dec19f61ee7044382d242f421779047c8310c7c8130f1854582baa41e31f7d047e832c42e6216911018894c42ef208f90bcc8310c78e216ef0402859ac3d1608bb044987c4c5e82166304ef8300c103a1ee305ef4f1c610021e5104828236413be0d9f145887cec11760cbb054587a2c1b160c8b0f4d823ac173609bb064d85e043e1a26b10531822b4179a0d5d06c6833324d631f7d047e8300c76a20d4304388240c2e921ee71c58c2dec2e0d28b18fbe823f411261f13053182b8c18060d4304f18240c1a3e09e7066287dec1b8d2531860087df411fa08390bd085ae417720b49068f85c1c16f61ee704818340c58630c031a18c278c48631f13042287cec1516096a9018c200413b60ddb0fed82a2c3d161f8b053587dac3e761ebb0ba5835ac2f1608930f8985e0415c63d5105ef82b44103a09df17a08298c2dde38d1041c85ae45dc138d1840085de42f3208d906cf8ed441182275186ae8ba4276a316b51c3087a94122a0c529ea8c384c18fa086d122885f8c2ef20d1f0bcc820142dde1e51048283074198a166705bd8271a78a30e47172082dec2d0d2451841c85ae447220d1e9828c34243d51205194f087df27f231ee306014be462d6a0851062885bbc13be0dc517a048e462d6a09c50bf1821126b2329910fbe4964616c60b129cc8c2ee41205299184e687b34111a3e918fc68300a5d23080104ed87f6c15161f8b053587c6c14761f3b0bc582734112617810be087c34111a09c11b88c201416c52711840087df4139a1ecd1d088230c2f02088d0601494463efa081d0fe88277c1a3e0a6304f18300a6c23081d1840498461b9a0b6c9d08c7df41916178b054587e2c3e361f3b0fed87b343e260893046182a0c18052fe184e8837446bc20d1f05ef825ac2fc60a8b16f0c7cec3e2535e185a88db824bc308c306014e78615721e5e94f0c7c4c11261ee305318300a5dc31f85068f4db8613a20dd1068f82f7c2fc60a449170c5ae411f13ce1868f827143f0934e1840382dec1af538e18fbe8248c2e460c029070c232410a20e210b98825c417a21ea895b0c20e4157209650f2f4f586180208c907238351c168e0b7b067d85bec1af6168705038321c5c822a6185a485d241682097104288d1863d521ee90b984e1862f3208d904528367a40c31f490f5987b7413ba0d7c93d0c20042d6a1f7d07088c404178a33c1119085e041916098b0bc582a2c1b161f8b045587aac3e361f3b051587f6c6f8217ed055187c4c11263f210541882861aba09cc9f90c5ad43efa0c030661859e412f20a150fac48c8610021f7d07088c4046782178106458262c2f160a8b06c587e2c1a361f1b0f9d828ac3fb617ed055187c4c11262f410b318df04180608c317e0c32344e8137c18fa487acc2ce61e7305944cf0610021f7d0bfa87fd419be340113a08a70615161f1a98e0c232415620cb10b2887b443d5126c186bd823ec16f60cfb040385c1c130e0b490ba48232415620cb1053487ba43d512f4185f68358c112527418bf682a8c2d992b418600823f440820b7b06bd85a1c3dce0b4117208c50619f221418f518f9062d4609029720c300411920d4705a3833ec2df60a07064382d242e920ba1068485cc414d21ea89020c30042e0e0e4705a4833e42ef216a30bd088e0616823d81847e835ec3df60b7b04fd8391c17ce2181867c8fa063d4609029740c31442ee22a810ba44ea063f1a1ecc9540c23f42e0e1f0705bd87dec3dce0bfb048187a341c41308186008232419620ab106e885f4476030c510b288cc0616821ea9047d8b40619f609869a80c300411920891064885cc2620308010fa4821bc14de0d6f0bc082ca41316320186c5828aa44031f490b7787fbc16513401840087d241916082b0bc082afc1651) (ReplayFast.packedGroup 6 0x33cd860185e047b9b1fdb16e6c7e2c2f1535cd867d82a5c7bc939cd847e87bec4d9a09fb05f38240a5d9b0d710bb88cc024d9b09b306bd823ec6f1a0b7b067d82f4c122e0a970bb98794c2d6530cd84518300a419b1f7105a04fd3611920b490ba482c2412e21ea895a6c2a2c3e75334d8f2882ac2469b1fd106584f53612c208e10bc04d53610021f3b065d82a2c1b160c8b06d585e04198209789326c2a2c11b53a4d854582e2c13b60abb10284f1363cea09651a26cc3c41035244d8f6c85b64509b090305dc82d02409b0e1b044982e2c1575378d86bd823ec16f60cfb048b82a5c7b1b3de505594b6367bca16b29ac6c5b541be9258d8fbe825ac13b60c0305a185d0c10892e8d840085ad43efa17ed16fc8263c18321f5d1eb28b8d41a3e25f507118348c3e460ca306018276c1bb617db054587a2c17160acb06e5829ac1036174b0b55835ac3cb60bbb052d879d4182a0e150f6989fd4456a08f90b778351c19f60a071ccc822e414020d610b50879c43f1127f58400820e43f0a2391050e82b44109a08a1052e497d6180216b5047e89ed43cea0c15070a8797c1b3e27750b7788ad411b2083904dc836e468623d81153c82d041a060851048189f645b712775840087df450ea2859153a82a2c3e361f3b0f898278c18062a7906ed87a2c2d5608b906b0826843d992a75840087df413b637590601899642f8209c104024a1d62cc608931ea487cec12b20a8b1bac49ed610021f7d040d8286c1c360a8b06c582e2c191609db064d82aec3e26089304f18300c150609cd155ac358419c21780915ac23242d6a0c15070a8797c1b3e08d90b6a85de41c8e094706a382dec3ef60cfb0b4385d1c112e0cc70f93827e47bca170506fa829442e6a1ea8971ac97947a2a3325040085ad43efa08fd0b77895542ef208f90bcc8310c7a92166306b188b543cea081b060d8286c1c360a8b0f458362c171609db06a5859ac19360abb0601820143e2608c30bc887d0413820acc916ac30042d6a08fd070a8367c2db216a304818279c1bce0be70fbd833ec13f60dc70fa387bec3df20b4104e88a2524aab0c01046485ad41c260c7d07238351c16f60cfb06bd85a1c2e8e09c7044b8281c3e4e09670f7c8a2545fc21fd105e88fbe416821ea90ba08ade415620c1d04168da543cea0c15070a8797c1b3e0b350f6a8f7941be936958fbe8206c18360a8b0f458276c1a96166b060185e442cc60a04944ac5ad43e8a0cc5059a82b8c3cbe1f13060a8ac56157633158f3a82e2c1c353d15846485ad43efa0e23069187c8c11f20c0307238351c13b60b7b067d82a2c2d0e1747044b87c9c10361e75060a838543cbe0d9f059a8f7941bea16d50f6a87be467cb1ea905e8897c27bcb09b3044587c2c2ee525e5840085ad410720ab90f2f830543cea081b060d8286c15161e8b06c58322c15d6166b0be58326c12ca17f10bc08338414920dc10b6082f04100a09cd1ac285bba7acb16b5047e827141b8a0d1f0b778cc942d721eb91f9c8ac9410a235f919324a99616b208a49932c232411fa0e13063e85cc415621fd105e883514594a0b7b0b4387a9c3dce1ea90fe68240c1baa1705066382b1c3d8e1f7b067d827ec128e1e670bfd87e9c19f20c1d0bc18210c1c421e690bd64b296119208fd07238231c19f208850b8285e0c1baa09030f548ec965a020de69592c8e041801332591e28d4942ef20ad91ba24d496180208c904d98384c18fa0e4706a382dec19f60d7b0b438271c112e0a070f938259c168209d10b98832c451b21e510528830743d5225f10509822d41a0a307891e2c23241c260c7d066c821442ef20e4704a38351c16f61f7b067d85a1c17f60cc705038259c2e620ab10fe882f44183a1ea906ea85a143d5a0cf107104dd1618020e13063e8f1142d4608f907238351c16f60cfb06bd85a1c138e0a0704b382d0413a2173106588a3643ca20c13060e4f11611fa090313ec8e112488b0b7b04034e116119208fd04818fce413ce0de704e887dec19f6173106e38261c14a2090518f84d61610020c010fbe8384c18fa0e23069187c8c180609db06ed87f6c15161e8b0fc58372c11b616eb0bc585df4147a33f9047c8391c128e0d4705bd87dec19f60d7b0ffd85a1c138e178705038259c480a0b410490827442f02173106588a36419c21e5106248307413e229d89202c200411921741042885e042e620d6105e8829243d5208711c6c4cfe656c20ab904048797a5bf30add154c4d7e6100e0a0705bd833ec3dce0d4710c04fbe616a21fd105ef87b8c171a1f130f9d822ec19760a8b0f458362c3d36179b0b358326c2eda0ccd06e6828b41c5a0a0495bcc5a4418a2303917c84f5e61192174505e8837d43d521e890b348392242f334311bac8a9e4151616631d3cc7cec11252a798fbe8d1e418060d6b0f458376a68f31f7d1a1888e445f720c02983cc5dcc11160df49fdcca32416812fb984008276c1bb60a8b0f4587c6c2e960d6b15b44b6e62e620ab105a887e1412d60d6b054587a2c3e760ddb0f898224c4a2217e305ef48ae611920807060382dec3ef61687066387aa41baa17049f9cc300411fa0cd9056c82d04567309030f7d827ec17cd3d398600823241c260c7d0bbc8391c128e0d4705bd87dec19f60d7b0ffd85a1c138e0bfb0bc38281c12ce31d905a08274457b1303984ef822ec1ac61e8b0b35828124fb308071decc2dec3dcd2bd98b98832c451b20a510f2887aa4183a0d0914ecc23b418c131d98600823241c260c7d0428883842e620ab1051087f4417a20c1d0f5485ab471b30dd504b44a366119217310b6282944116a1ea89bacc20043efa0c8b04ed85e046cb20c030b318224c7a920cbb06c18362c19360ccd0f90827326cb317391a18499663efa343104f187b0c3e260ccd065d8d1661b160c9a922cc2a2c13b538598f45823aa50b31f7d0535859ac15161e8b04ed822ec18061f1306618d0c2473308010bc08378419160a8b05254e6663f0a084505a88244c2e62169105024da66100a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25530f594b34e3e921f7d0f598300c13b60ddb05ed82a2c3d160d8b046d85d2c1ad6173b0515821ac10f6325312a9c2e542f2a1f95042a831542eee1ec90be487ecc14e62a539ff68ba3264a71eb3057c8814c1bc617e304b9879dc113e2ced15764814e100216b510c98271453da35930ff482ed459da1f850f8082b426b270b7d0bbe82af41c7a2ac3053f4864e13660b1f0ff182fcc2ee5269386008232411fa09b30b6e87f74187a0b73049b8203c2e5e1fdf0b5f82ffc1ae637a307238251c1a8e0b471c2182dec3ef60cfb0b7d8218c1af6174704e38329c10ce0bfb06638259c2e2e0b410ba08214419b21f310b98827b42fd209f505ba833d42e3217050527827e454c62f4310318280c1a0627c305218390c12ba1f330710821c446c632e3057187bb43cba0e4c9971c20042d6a1f7d0b8982c4c18ea0d2306018276c3fb60a8b0fc58372c2f160849052482c842f012363840087df43e760cbb05458362c191609db064d85e0418060d610691831343d992a63847e85d8c3d5a3343071087ae42d8a17c3055982c743e6520638709831f418392fa3855c830ca6f470c010b5a823f419f208f9145e8fce419b2083906dc87f0c184608230b4f82d043ebe09c50fea835ec2ef608fb05bd87dec19f608c7048b8319c3e8e1eed04fc87dfc1bda17e31c91879443cfe25430b8987cec15161fab04b58f5f2724717310bf4827d419ea0ab306428257410c61713055d85af417162a2c9e11c3004100e0a0705bd833ec1af60d47109e4808e11fa2f43156187f0c11f127c38600823f414060ad91ec0833e416820d4705a38e10c10a20cfb0b7d8290c140e17170b98827d42d652ac38600823f466862f43067c823e419b20c2305a087bb42ef61f7b06334bd0e1c2609471c2187dec142e08e299a1c23f47e720903067c8c3243dcd25438b5a87df410c60a630f318e10c19f208f9145e8fce410720db90b4f8350c3ebe09c50fea8fdf270870c0107238251c1a8e0b7b0fbd833ec1af60cc7050382d0410a20cd91e1e4b60e3efa1eb30b898378c3dc609731dee8300c2e0609f29b41c30042d6a08fd0709831f46d7a0b4106bd85dec11f60b7b0fbd833ec100e170707238599c122e0c6706d3833e411f228bd0bcc8fce411b2083906dc8350c10461fc306118de3415660cb305ca85b5c3eee0bcf0b6f820fc1a7e0b1f05cf8257c13ea1f9304e287f543fca1731065885a443ca209ed06ef85f34677a0c1d04368f3f41832087516768363c105617490545821c43ed609a49e7ec7df45f7a0e3d193e8b5f415163e7d05318fdf6180629ed06ed82f6c3d160d8b06b5821ac7afb0af904224b5f63d661fab04b585eec15f2097310bec2f8c10893e7d86cd8236c3e7608ad05be85d341125327d8f5982f34125a1e9b04cd82a2c17161f3b063d85c4c7f7b0be304b94bef61afa2dbd046d8eef6179a0a8b0f4d4cef6157a1eed0b5e85f7a5b7b1f7d046d8336c15161e8b04ed82e6c18060a6306564daf6119209b304288336419f209471f9e87dec14aa1e55066385c12517b0cf9047c87ae47e713f3d86008391c1a8e0b7b067d835ec2d0e0a071c9e4f4f6195a272d066d4d4f62d6616fb0b8b4e4f616823fed042885cc2427b2bed05a04f8f616f60cfb0723823ec1bce0cf9191ec2d0413b209029e1ec5a1419ea17309a1ec7b9c1205243d85bd8245a707b3fed0b984a0f63d6608db0b6d82a2c171617bb055d8e77277bb1f490f59838f4127a265c9eeec7e2c12552ddd8b5c82d026bbb0af304b9497763cc217809ceec5c4c53bb1e6304b94c7766eba1f3a90eec235418093edd8fbe87acc3e2608930f718378c70b932dd8fa485df417520a48966ec2b143d3d34dd8fa487acc105617bb186eca074165120dd85ae8d9727ebb173506fa4bd763f8217809baec2a2c2f35275d850382d2419f6088699aec322c1316178b05458362c3f161f3b043d87f6c66d9215d84de87af44cb92e5d9d768262a6cbb16bd05be4997616520973049587e2c14f5225d9ea68200278bb0b29190082f6a68bb09e305f18e17618060c6304b94c176137a0b7c902ec7d243d66082b0bdd89e765c3a0b289dcec20042cc217610bc048e7660a20b409ecec38641a321ea89acec3004169217490fd088332633b0c0b04b9486763ef61f069f4ec236c151609db17968ec72753b0d8b0be54aa761a8e08f8994ec236c2db60a8b05c58276c2f760abb19b64a27618921f6905be4827618020cf9047c85b6413720b409d8ec7df415b616db06c582e2c1b560abb04bc835e411261f1306618f8762d060c02970ec5ef412e5361d846d85b6c15160b8b04ed85eec15762f2d19b64d07616520c7105244e07616ba0a48940ec34f412e5301d8ff882d7418913fed84648246416321ea893f6c2a1411ea088495f6c336419f133ed85b088fb6109a1ecc9ef6cd1643d992ded844987c4c2cc6096314f6c7df43d6609e305f18bbb61806097305ed8ebb61b16087a9576c38f42ef932ed84d487aa42fa217309676c7d242d6a1fe9040c82ca251db082b0515824ac15160d8b0fc587cec17b60a7b19b6c7df43d6608930f898598c12c6396d86018a5b62dc6097298b6c35742ef9216d8400891b415160c8b143685e042cc60b610449835e419760d8b06d5491b610022ead0fbe4a1b610021f7d06458276c2f020c0305b082ce4189a097904d5836ac2f561e8b06c587e2c16360cbb0b4d8bd045f812ead8f5587cec1af20a79044987c4c16c20cc30b318cf32695b17ab0fc585a6a715b09a113a04a2b613c61f129856c79d43d160c1a9f96c37342ed92f2d8fbe82c8c6199272d8f4582e6a765b08db066d82a2c3d161e9b05cd82f341959252d93268276a725b08db1d2685b6a625b1ed504b4484b615763e2d85c585b6a5c5b0d8b056d4d8b6137a0b289316c375419093a2d8492833e2545b16db05be4c8b61916178b054587e2c3e761fdb10284e0b618023b0104644c0b6191617809016c38e468613fcd84d98f7942d660ab30f2982f4c2ee5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8b04ed82aec4f0d26478f5987cec11760a8b0f4585eec3cf609f304b94911e5df617129c23c7df41b360b9b054587a2c13b608bb13c3c300c3dc6171295c3c20043efa17f5040685cb25b0f1f490b5a87acc2f2a1f950f3a4c61e112e177290c3c20043e920d110f88832b24d0f0d39071c834d2550f16b50baa82292450f08a30f45822ec112534878f6a8921e2e4a08649c43c35746ff528878468838c2610f09b306bd823ec16f60cfb048b82a5c2ee63de5103d48c1e3fa639cc9e83c387411392d0784128adea6a0f0c01050887f84168129078b8382a1c16f609fb044b87c5c4c0f3de504594e81e105628071903c7acc1056092b054587e2c3e760a7b1f7d4a01e15161e631d3c4801e3e920d9106d48a9926ff70b7d06de88c2a77f71eb316fd825cc40a22b4d0bdd4b7ee3d6609db05ed82a2c1b161f3b043d8fbee3e262efb86f1825ca6df7080106bc829e42e4232fb857085e0245f70c01046485ec43f620d4904db4e3ee11fa1707064382dec2df61ee705a38240c3d7208f895bdc2ae411f1337b847e8391c4b760b7b0be98d0f24af708f91aed82d1c111609531a9e4f9ee10460902973dc20042d6a17e5064a87ebc106a0df10fb285ba419421f38923dc2d7416f9387b8b8585dca50f70953048b85aca40f709530b594feee12ce0cfb06a34deee1ba6177293ddc26cc2d0e0d8705bd827ec122e1697196585cca4b770e47106d82d1a53771ea918ddcffb414a217309f5dc236c2efa1f7d0f59828ec3e76171305818fcea797717d304814b2ee2ee63de504e982aca71771f2306918300a61771f5d06c7482ee3ef617a69f9dc2bcc16c52f3b86de8b4ea6e7709b30f738379c16f60cfb048b82a5c72752d3b85be85df4177a34dc9c9dcf7942ee60dd30559484ee140e37db1e11833ec17722a9c9d1dc23f42d0e098719cd82dec19f60e4706f3833e411f20ad91cc8480ee3ca2383c9fedc5acc5fb70b5304814df6e11fa0807050382dec19f61ee706a38856c120535db84d9823e41c8e0b7b04e38225c2d8a2edb865a85dca6db708c90709831f417a209d10f548f08c517a0a5105588351c183a0cfb04b34836e16f616fb044b85c5c7b19275b8b9e837ca76b70b7d06de82ef44cb5235b9f6e85eec14f60a8b0fc58236c12562ced1b2e4856e15b20cf89f2dc356c11b60b3d06be4996e3e762feb05458d37264b7285b0b5a4896e1b2a0b710ba4825a43e0e1f7b0bc34a16e17e216e9062e820d43da52f9b859482ef416f9279b8fa4885743d652b9b9ff68d84267370c010b438261c16f60cfb0723823ec4279299b8b6f85afc117e36110b9f4ba6e2efa0b7d0f5e85ad477ba1fe9182e48a6e3d661f3b17f58d26e15160e3d0bdd825ca51372ced05be4c26e151608db182e4fc6e18160b7c978dc298c4265371b8b5a87acc138a167505be8302c3fc609730b9d87a2c3f75391b840087df411b60cdb056d82a2c3d160d8b0f4d8276c1a960b9b064d82f3418060a630f9185c34115a09cd0fa082e425fd71f3b055d82a2c1716082b0b6d8b3b42ef93deb94f582df42efa093d071e8abaa53d71f7d046d85b6c15160b8b04ed82aec5ed60c029575c7d243efa1eb3102e82a2c3e762f6b060182f6c1b160a2b043d89e725ed71f23053182c4a4ed7093d102e4edae1c7a1e630bbe884b416253d6b921e85a1a5ad71f7d071e8798c2efa08db0b6d82a2c171609db055d884cc18053a6b8b5a859d459da304b0f894f1ae16fa177d1a35c7af477b9246b84f4839343dd9286b8600823f44d2636bd1b4182d0412ba0d7b0bbd823ec16f61f7b067d8391c118e17270b338305c122e0c670b738261c1b4e0a97067c823e4517a3f39046c82b6410721fc306dc8350c10460c231ae58b4ac13da0bed0f98832c43ca20ddf1ff64b4ae1192382b109588b2c2dbe362b045f484ae11920d3f067f8d8ae7bca3fed0b988794414a20b050be687aa41bea0de90f764e0ae1c260c7d04368af2c1a7e3fed0b98832c43ca20c1c95e5c8b2c2dbe3fed0b9887944521535cb8464826cc179e3de51ff687ccc2e620a51058287aa41bea0ab51965c254c2ee522cb846485ad413662a4b0f2887cc42e62081d0bf4833d47fda0b950f2a85b5c3eee083f058f82e7c12be17df0642827143fca1fd50bf18218c2e26244b055d85d5466292a4b8be68eacc7d16088b04a987cca68970a8b06e54912e40962ced1cb98c12e569a082a9025c7acc571609730bdd82a2c11b6365c95c5c36f416fa08db054587eac12d6097b057c8242c472216d3048f4fa2e2d6a1eb307098238c5c16086d148582e542dae1f77058f8257c1bbe09c50bf187f546a16330b06d9836f45afa2b0b932682df26617283d1185c2df42efa0bbd1dee4d42e1c260c7d0bf48f82a52170e13063e8ffb47c170c1d06584b82e119209b31e398882c2dae3873061b4882e119216b504d9831f445a632731f7982fcc2ee60a550f2a87ca4163e17df06ef83214138a0e35101185a44157a087d066e8f3f418320d8e9f79c7df43d6635b31cb98adcc18063f73101182af416fa08db054585eec12e60c630f9182c4a7ee716b5064f829fc138a0a630b894adce3d6609db05ed82a2c1b1608db043d89aca72e716b50fbe859d459da17130f89828ac16060d8b05ed8300a64e720331bd98b34a78e708c904d987ddc17ee38738bb98ffb4404617310fde829443d5137b38f598d6cc41660c6304b98f8cc14f63ddd16764d6ce3d661f3b055d82a2c1716082b0bdd85b6c59da26b39ac9825ca75671f490f5987b7413ba0bdd041f859fc12fa3fed16de85a442e6120b38b5a8b34c45a63b331899879da766716b51199859d4426523338b5a8f8cc6b2608db054582cec4326313384e2884ce3e4608929f19c5ad43d6609730bdd87eec15161e8b046d85cec16fa2193055e82714558627d3053f480ce13660bf305f182c7c2ee527d38fa487acc12e617bb0fdd831ec15161e8b05c58236c1ad6173b063582df42efa2193057c8ef7415d20ce90fc248b4e3e92) (ReplayFast.packedGroup 6 0x21269e2fc23c43ea620a718138d41c2e91285f8b5a8306440cd205f99d385e027f3f1f490b5a8d67c3cea08691be0820ac15160a3b0f9d8fa7a6b3f0c1b070d8e67e3d160b8b071d82aec7d3f0b6304494ba7e2d6a08db066d85b6c3db60a8b0f4582e2c3f16082b071d82aec123637c10449879d43eaa0b629b8fc5ad415b616db0f6d8362c17161f8b06d582aec12360d79044987fe43ce9211f84008c07c15160c8b04158df04127a177d056d8362c19360ccd0f6687c341ac21780980fc7c6c11b60ccd17f7c34b42ef937ef8b5085e024fdf0e2710ce8252257df08011af785a043d0217371a774d7be63de0db706e782cbc59d931ef84008ebbc15ee0cdf05808320468013aef9977830fc69dd32ef9a778383c2dfe3e2e9677c2a2c105534ef9077832dc161e093f06ff8f8ba41df1f490f5989cbc1a520b95042a8315415ae1ed70bbb823dc2f9e0adf0fef87ecc14e6098f11578224c645a1f3b045d832ec15161e8b06c58276c17360dab064d836545f5e086f07088daba5f5f08010fbe8dbec735e178105b085e3412f22741059c85c34180539af840082b843e1a1ec104e6879f4155936af84928ba324d5f081105f08d59c168132af8f8685e02455f0d9515e78276c15161f3b0b8985f8c1a3e0c250551821bc1c222e8c9397c35747a5d3b2f8ba482d242ee2088905a04f4be505e1f490fbe87acc3dba09dd05ee8a43c12f93e2f8fa482ca410560a2b04958e81c15160d8b0fc587cec2cf60bdb053d8b60a505f33cf071e8839c579e0893065d8362c193629ce95e7ce2ec3ef933cf96e787c8c728e39ce96e7ce4b4739d35cf840882f84168139cf8b5e825f2539f0e3d0b3e8efec1bc60d8d1c73830b419993acf842485df4659f2e2d0be548b3e10021f490b5a87df43d663f0f0b6487b241392093d104787c6411320a990b4c8595c2f6e0bcf041785cbc195e1eaf0f7e8e21c19b60adb0b6d8c99c3d160d8b05c5836cc19aa0d2b0b35823ac13761e7b0be582aec507a0c0504f98224c2fc61f4f07118333c3f8a16b505198923c15460b4f0fae8d23c18d2169115478298414920e150b294aa3e42763a3b1ff68eb1a791f0c110bf082d02691f0a710b294923e2fca16950b678c23e14e208a49047cec3c638d3f0f931b8ac3c19be0abf1d87cb85c41b92b0f8fa487df43d66260f0f6e82f74165e20611487ce4b419b639470f4587c0c1736172c9307c20043e921f7d0f5989ddc11320a99062b8373c1a020bfd1c438236c19b616db193382a2c3d160b8b06d9838f41056172b042d8596c1b760d4b0b3582e6c11960abb141e82ca4558e089305de828cc3eba3f771963832b414da0a1d192d4c3de2d6a0c151aab4fdde2dc21f4d05c882ab24eef1f490b5a87acc7a6e0b950bca87e5418aa0ad70f6b823dc3fbe0c3f049f8c9dc10de0d15100b891646fcd32778b5a8a1dc182a1e75048d87e2c3db620dc943bc797c5f6e0e231c96883725f6f3bb7068f85f8c476d3bb7859a82094157225b691dbc5c4c15760b8b0b6d883724b6f16b50fbe8837419b61edb1ca38e4b43d161f8b0441859ac12360c0516c385bbc1c2a0d9f046c85b543ef20e4706a382dec19f61687044b87c9c7bca3fed06fa4f4de638e08010fa4834443e2220dd0fbe8e51c64ce0cfd071e8b6f24c6f08010fa485f9467ae16810f4082c443e220e290494880dc132a0956901bcef5c1c7a218705cd88a1c708d3bd790738bcb466cd33d7952b8b55c6fce0a8b041585cac15560aeb04ed836ec65ae22d706e78797c402e1f1504374cb5e192a175e916bc7d2416520bbd1c4385b6c17160abb044985c4c2fc60de30f718ad5c192a09ce95abce3845e5a1ed304ca8b9ea5aaf0c9506af4d55e10021f490b5a87df41932169906e782cbc1652083506f88259254af1f490b5a826542d2a239706e782cbc2d9e37e71c4382a2c3db63267041587e2c2eaa0b29048d8bd1a472f3217040085ad43efa1eb30bfa87fd4101a0cdf055f82c041902179f170b8dfec722e0e3d053e8e39c1bc63bdd04b9820d41be217bb0fdd82a2c3d16094b040d8366c3e561e75045685ba41aaa08d105c84e45e570e0d7d06cd82ef415163400970bc336c64ce1e8b071e82e6c570d32179bf382a2c191609db140b835bc10de31c6940bc89745fce201796c38bcb440992fe79f4e8af9a6fcf081b046d8b61c57cf20611c434cf9e18e2178091f3c20cc2e6a0a8905f24d79e180208fd0412833e411f21eb90b5c8c8f25dcf1ee71b9d82dec1116287a9573c236c65cf2ba7062e48b9e119217750f9a85cd44f761ea89c73c5c4c63ba0d6c9873cf674119120e78f598276c17b60a8b06c587cec10f6244699b3cfa9c1125236784d987c5c2d2e2cba9ab3ce59c11f925678f48824c272cf0d7b0f7d8c21c6f1a0b7b04fd87c2c13a6091705f38ff6a64cf35a70f594899e3d6616bd19538236c1516179b0bdd8bbec1ad920678b5e835741b1a32a70fce8236c574f0a8b0b2d4ce9e10b20a59056a4f69e3fca0d550f3a4d69e11b616db054582e2c2f760abb12234fa9e3e763bfb05458378c1b7a179b0fb64ca9e1aba365c9153c391c168e337b05bd85bec16a608970b8b8b632414f08fd06bd823ec3df60b7b067d827ec122e0a9705f38f794744e0ab3184385acc13a62fda9093ca41c12913e2784788a41c2e9136278b8c8ba324c4f09870f544e89e428208fc9513c26cc3dce0de705bd833ec122e0a971ef28a71c2ee53027847e85c1c6e8e0b7b0f5185a8c68793bc7854b8981a578f0e110fb74cf1e12720a39069a4f71e180208fd15a0833e43f023b6894e3c374c116531c797638e51c710d3ec792a3832b25d8f1f231c968e21a4d8f22e1145e4eb1e6db617309563c87742d6932c78fa483324510e0b909663c7e5c3d2a09569263c3654132a0a8e9463c3654129d30c78fa9823c46e8e174897a3c20d43ce937478b8382a1c16f609fb044b87c5c5b193d478ba48b51e433a0e269aa3c33ec140d25479396822ea728f1f7d046d85b6c1516)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdab064d835e4139a085906465a1462e322d7ea428c7d24199209bd06ae9a64410025c9105be8302411b660211b8f82a2c19166d010bc05ae4613f20c84a5c8c336c2db6371f1ccf58e4613ea0b75187385a1c3d0e098705bd87dec19f6091705938209ce32169918fa499b04fd21719184198379411661f5305925fa4615d20b7caf48d9a442d696e91a6b0835fca9c20e23314859a463d56081b051d87cec1af21e75044987fe416c562918f4e8819cd9220cfeae48cab9c16f96c91840087d242d6a0d5d3288826f416fa08db066d85b6c3db60a8b0f4582e2c3f160aab04b58596c16760e3b055d8246c18ba1f9d044987c4c2ed20a090f5082da416c61fe30f3a8dc7c17f208b90fc25944610021f49250882a2c3d561f6b068d87c6c1ab608db04e685df4191a0bc1059e821a42f820aa506bc8297c78be1f6ea508c300411920c8b041582bac2cb60b3b1be0826a4cbc217070f8382dec3ef60d7b0b438211c1ace1ee7067387aa41c3a3a270fb79f78487c20b7d0bbe82af4147a53e105a087dc42d1a1f1ca9f0c342410620be8a1f0d9b045d3d7de18bea822d42e6a099f046f830e41ac965e1840085ad42e920b490438823c413e20a5f052e82d54109a0aa50bc0823ac19d61e8b06c58306c113608bb0f35824ec3cea09cd044987c4c2f8209c105b187f8c1b0a0804aa70c3004119208fd1ab39fc842e920b490fb882dc416820d0936505fd8618022ecd04645bd86109a1780a7b0c23f42e0e0a8705bd827ec3dce08970f8b8f79415663fcd0fe98240a86c3175304815f5861bea0bd50bb95b58610e24560a6b0c819cf2c1756185ea837d2aac30871047891586154a0a5ebcb0c2004180216b5067f9a8841c467aa126d0991843d6a356718639fc8414be1749043887dc4154a0b410fb5833ac12420a8b06c58322c10560b2b0bc08df0413220c68b230d6e84180216b51ab38c31cfe420a5f0ba482d2416aa1f7104f88df0416820c2b0f8487a2c11be16eb05b256e862d6a1e75060d87a2c11d630c73f908297c2e9208710552536862d6a0d692750926843cea091b0fc587b6c7afd49a18b5a828d4106a099f046f8309446322d072f1053a86bc4216b52e208287c1aaa38debd50c232411fa093d18638297cd6420d693f9085d2416e26ca18f5485a1c130e0d8705bd833ec13f6091706f385a5ce1433de50b5982d4c12a65b20bf90c23f42e0e0a871ba382dec13f60b5304a987b9cb643236704815ac86119216b51be0830ac3d1616eb3f1087ad41aaa0a1f07128f58415461f6f186f9510411f21ea9041c9fd041aca1735046f5f886d2825e21855187dbadc43080104988959c1c620b2d0bc085d443fc61712b510db3048042093d22108b5fc6f82082b061582a2c3d161eab0f9d85cec858144218fa4835a4e04266c12410c2ba4f88170219dff9be04143d6021abe085ad280431f490b5a9db0419925bc11ebf95f063db666c10fc58246c3ce95bc18b5a87ad477fe43c105458236c7afd43c184008322c16763d7f066d82b6c2db61e8b06c582e2c1bd60dab055d82b541af209790f89829643fc60a390bc053b061472205ebb60cb5fc62da66c1846d82b6c2db60a8b06c582e2c16760dab055d90b0612f21f130bc287f8ad98316b50fb7999045afe17d50f5a9a504c6820a1f05128c37c119254410f549fd06136617d129a08342416921707181382dec12a60847044b85dcc3f7a0be8a9a0cf1fc6d05634186b18bd043e7608bb054587a2c10561e9b05cd8df04179a0d9106565a5061002093d1be08f17c10560a5f054582b2c3ed60ca50552837042ce166418fa4835a4b8820a1f17a08effc15760ae905c585b6cf8830d5d05be5710611920a25186f87aa4a88308fd05b885d242e0e0a87181382dec13f60b5304a987b9c12063a2711b35be06180208c9047e828f4c3021f6f10538289461be35070f548375416e2225b0ba4825442e0e0c87181382d0416f616fb05a987b9c168e09031d1382ee411f16181840085ad489021e75040d8286c1c360a8b06c582e2c19160b3b06d582aec1af209790f8987f8c14721781052c8297c2daa08f1304088d7a89030955204082a2c3e361f3b0449834b44141608185f099c0281030801064582cecec026d010bc082484ce030c0104648204416820d7b047d82dec19f60b8704c387aa416e23e5eb680c200482021e8b0475837ac15aa33a706bc85a942f560bc10fc585a6c414141018400826ac11360d790be088282ec030801360087a2c135608bb06bc825e43e261fe3051c85e0446be0a5904788297ad80308eb06f582b5446be080106008232410e21f7105b885a943d5233a704c385e0419f60921047d82d0277ff16b506b18bd043e7608bb065d82aec15161e8b06c582e2c3d360b9b06d58386c2db60bcd0f3a825541aaa0a5f1ebf828f478be1f53047887dbc1af217990bfc82994115a09270586827ec15ce169c9ebfc26f41af92d7f8b5a8a9fc143e2f410f9d82aec15160b8b04158386c6f821f550f3a4a9fe1bf22c7e993fc200416c232fa9e3fce624744d2c7f92df87dbc4f7e1e8b044d8336c1176089306ae8defe5fde09cc93dfc5ad4185637c1049e8d37c12361f8b0f6d8c5b24b7f08010b5a8d0fc15160c8b041587a6c167637c105e6824f45a7e1e75060d8286c1c361e8b06c582e2c17360dab055d835e412f21f130ff1828e42f0217c10f6087cb25a7f1f490b5a85ea416aa2c3f0f45832ac17361f2d111f835e41b560d8b056d8c5b2447f08010be087d62587f0cdb18b64d0fe2d6a1eab04f58206c1b3608db0f9d835e412f21e750f898f77c6f82093d18b64f77e10020c2b0515838ac3d160d8b05c585cec1316099b0ff182f34147217810be087b04674e093d0f964d37e3cea0b551c6fcf17c14bd28df84b687c4a61bf0987067d823ec1bce350713afce89c74753b5f865282a941b820b5891afc23242e9217070f8382dec3ef616870bc387aa47cbf0a5104b44b97e100209790660829e274bf08f10fa9832241066) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86906be52da6180208c906bd85a1c108e0b4129f087aa2dad30a8b06458c9faead370490415555a63efa1eab0f9d9e5a612f20cc30f895a5a63efa2ced1d35820ac19865248a0b4c20043efa1f3b065d82a2c1b160c8b06d58326c6df609790f6182ce4d2522740a934c7cec19760a8b06c58322c1b560c9b1b7d911a412f1646986ea87aa288d308010fbe879641b0638ad0bc05c1a611920bd1065a87aa41baa0df4afd4c7d243d665ea90f6e82774157e6cc904be5eea6f2920b7cadd4c336c733e16daa5d4c7a2c1c760b62a9d4c7e7410ba1e650f695f6a63e9216b50f5982bcc3de60893055d8996c17160e1b0b6d9fa443ce971a9859e825ccc3530c0b04be506a641760c06bf54c2cf42ef95ea98fa485ad43efa1eb328e49b324b05217e9040c821d4e9920855047b85f3c3f660e25251482cf412fa7329054587aac3ed61f1b051d87cec11261f1305b1836542d060a830641835e4194a0ccd05308367c2cda08f105ef85d249d623610b994c2004191609db193f924a419760d8b06d58326c6df609792294c27343d9a09a13494c5f042f0149298fbe8224c3e26662906c5824ec16c6168305418dbec695a09ccb314c7df41b56171b064d93d246df54a298fbe8356c16b61f5b054587a2c17160c8b04d5822ec1a7636fb044985a0c16c558298fa487acc2efa0b7d3be487b243f662d872fe4c2cf418364fc98f4582d6aef931f490b5a87accd3920a8b0bdd977241b660af30f798d37411260ae9158a577263e9216b50f59825cc40ba0c0b0705821a4562a1f12b4e4c7df4b6921eb2b8e4c2bcc112551c9840087df43d6617f50ffa8337c2dfa0ccd0f8d8226c19360a8b0f458362c10560e3b056d832ec59da08931f9d85df2d9933e9d05709d522e9931f7d16768e9ac10560a2b05458362c3d560d1b0f8d87cec13160bdb1b7d8224c9e93168306018330c11862e5f3da4c323419995b498f55828ec3e7608930f8982bcc16c60c0b0b41825cc5cba36fabaa4c200411b63e9d05459f922f2931eb30f5e826f469ba265b05458224c14763f3abf24c2d8460595e49860587f8adc930b3d05458356aec93081d0f28822c2cc93081118ec519263e360c9b2d24c2a2c1b1634dd056d85df2a4930a8b0f55825e284930a8b06458ee72b89308fd05b38279c1c3a090305a98327288931f7d0b418318c1af256313824c2a2c3d555049840087df43d660a3d05799ee24113216af06bc825ccf8621eaabdc4c7df43d66588904bc87aac13560dab0bd582a2c3d160d8b0fc58322c1896082b0fd582cec2f76166b058d838ec15b6169b04b982bf413fa08010fa492a242f027a8924108df02f513093d2c848216416c54a89840087d2414026c890594824f4191a20a0b644c7d242d6a0a35047485da43fc6178d06d05622610021f490b5a87df43d660cc30bc2944241af21eab04d582a2c3d16082b055587eac3d36179b059d85eec2cd60e3b0ff1825cc15fa59091be0820d415d208e9065c8268485e159098fa4824f43f526ad105b15442610021f490fbe87acc2d067671064982a4c2d261e9304c982adc2e1e09af069f821fc17fe1fff3fb88253cbde27bf12bf882ca4127a5ff105458322c167617810ff18216416c60e3b0f458336c654d5ff1846d8a31c15ba32a7241855fc618561e8b103397342f7e308010fa485ad41ad2083505748237c19720895055585aac15161e8b046d85a2c16fa178104ae8296410b21719052f8287cdd2216d5304057bc610021f49050082684194274f1066482ba4b9e20a8b0f4d85e6c16761fe32178c2db4125a0dccae78c7c6c4e820d2d1f2d5d3c63e9233c70bf587fac15161e8b068d87c6c18560b29049e832342d997f71840087d248ce245710594824f41752757105b18216486e216a119e385e24689617eaa1b8c20042f020c8b05458372c70397571871d87a2c17965bb0a2b8c200410560c2b051582a2c3d160d8b06e587fac131633c70bc083704703976718fbe8bbb43d65667186c582f6a8ce31f49057485da416ba4a7186248cb3c16f95271840087df43e7608bb065d82aec15161e8b06c582e2c3d96082b055585fac10b6165b04ed82c6c2f960dab064d85b6c1af20979103082264ed6271b139d856ec63e920b2905d48e072e7630d5d040087d243efa0b7d0bbe82ba44d0e59b1068782bf46f82093d3068566c63efa693106c182732e3631f490fbe822dc1792268706018360c41414eb19aa38221aed6316b50f59821cc10160e0b049a838d4186a0b7d28589d2c43efa68b1060187b0c167258b0ba58c20043e921eb104d885e243d6d58b185ae9e4c2d16308010fbe833f4fe6150b1840082624ee627f31865c87c04134216a12c985dcc63efa1ec3059c934c28e630c011360832c4100e0a0705bd833ec2d0e08873e98c2d247e9a1f0905a0534c610021f493c98826c41762165cbc98c2424b2630a1d0b2e5a4c610021f7d0f9d832ec15160d8b04ed836ac1806089906bc5d8c610d20b3cab18c7df43d6609db0bdd825cc5b0e2017050d85a0c1b160dab06bc5f0c6151617baae18c7acc13b60bdb05458362c10361f3b043d8b61c53ba0892a418c5ad43efa1eb30bfe87ff419260a930b4987a4c132616730f3982adc1a7e087f05ff87ffc15fa09fd05d9821cc90a26ed11be0820ac18560a8b0f4587aac13d6081b06cd87cecb9a20d7904bc87c4c3cea3ddf2f485bb462d6a46510f5a99b0462da093d06ae9b342b5a33a5f046f5ab461af2080506d585be41b160d85065d87c4ab9a3173b21a85b34610021f490bbe82ea43f527f51059d82a2c3d560d1b0f8d835e4c1a309cd0be083232fea343510f45832ac11d60e3b2ea882a9416c60893065d8362c1b560c9b06bc888fc1399435184d5822ec85815d518b3582c6c8aa21f13065d8362ca8a145518ff1836142f0a080504bc821642f560c8d0fc585a6c13995e518b438261c16f60cfb047385d9c7a0d46518fa485ad4d0a24b9106ae85df410d23f9f0f3a8306c14361e8b06c582c6ca8a3) (ReplayFast.packedGroup 6 0x16cb0be58232c16520e310498826f4d7096a45840087d243efa0b7d0bbe8ca9c137a1ebd0594820ac18560a8b0f458252c3e960a6b06ad87cec2e760e3104989fb642e261fe3328289e6c77ba0b85044c83404be721f90adc2c2cbcc8096b8585b4929c43f120e150b60879c2870b0db90fbc5f616dc420b3caec2d9614135e0d3f0fff9d4143edd6585a4c28295c2dae17373a828255a930b16b53e4287c641b6e0dcf05e782cbc195e0b4f0bf69c7e411f609951bc69f9e419f616cf054b838547bca76f92a025f2162d6a17ed0f918348c3eba64053f8282edc3eee0e0f043b91ae42fca0e1538fc9f9e41aed7f058b5a96414fa0a0b950be78337c187e2bcf38fc8265413b67e7905458367c10360e1516c35f416ca0a0c2f0b6f836fcea0b71f92a82c2654414d65058fa487acca20a2bceac82c7d243d66086f24fc9441613b60bdb21dc82a2c1b1608db0515821ecac0b177d04de87af461b97a05a102831bc2ede0a8f0ba79cfa2a40b0e1104c7588161c220b8ea102c3844191e0e4f06c79c7e4132a3566aa02c8c1c139d6405855f881844a5a2bceac02c24f42ef968058b5a87fa410320c1905519d7e4dff25ff995e38253adff31f492dfc821bc1ade0957043b8f17493f15bf9b9fc94fe41c221eb6b9fcc38443f2d53f9b2fc82f6c1b160a2b07088263c189e2cecbafcc2d3c1c22088eb2fcc2004579e0b01064089e84171d49f985378af3ae3f33c8f0600547e63fa27648b0fcc5b5411b21fa4bf7cc312465ba1f69059453be63ca21684bb7cc2d74101259d8b37ccd73c180146f9abbc823f2f5f30c01047e9b3e4dcf23de504458225c6e760b7b072392ee2d9f30c01047e8245ccf721716b27cc23f413ea16f5187385a1c130e0b7b067d8391c122e0de7067c823e415667ad90b5955de6faf209f5187385a1c130e0d8705bd833ec13f6091706f39bee2faf37a791ef2921e4b8f208fd0b838245ca8f216b304c38361c2ea60d53067d827ec1bce5b20bf3cc23ec6b9a4878b73cc5acc8db25678bb3cc7bec16815679a7dc823f2ccf30b7b044b8f792f4f30897054b85a5c16f60cfb04fd85c1c11f60d872a3c571e616f616870f7394ee4a8f30c01046482d242e92177106b888e7290f308fd06bd87bec16f609fb048b82f9cdf735dd90b5953ee6156616b30be990d82cf730b7b0b7d87b9c168e4bb8b5dccecbc18014bb9867c8913411f153b98543827ec87b143b984ed82f6c15160d8b046d828ac513555b98b8a879d2cb7308010fbe8226415320d011b4c526e66c22092eb8dcc29ac2cd60a8b0f458336cbd730b7d04de9dae29d730da905245dae616fa177d0f5e8d3728d7308010fa487df413020d810f58826c4180608493e5ccd12c13b55cb984d9827d416ea30e70f438361c3ef609fb06cb85a5c70f548b985bd85bec1af60b47104e502e63e867f39846182972be73096315635bce68e720cb1055882f4413a2382ca39cc201c140e0b7b067d835ec3dce0d471af358ce67476213b1ff68c202ba730b51101d5b4e613660e4706a382dec19f608970f938f794fac16939a09c8bfaa92731eb306d98798c45360892a09cc7cec15760a8b05c585b6c16fa1ebd04de8d3728c736c390bbe8bfac11b60adb0f8982a2c1b1609db064d970e647da2710b61cc2004ffb20b7d046d82b6c15160d8b06458276c193670399ac89bd843d996039846187d0c3f397fd98fbe87acc3d7a09bd23248996c3d9a09cd044987c4c11860a83057993562a7b309cd05418224a87b308fd1ba3977661aa617532d9053766b1b20c02baecc5eecbb9155d9a32499766173a1ecca2ecc230c3d9979d9846c85e92b3b30c4925388372c2f9609bd0f5e9692283b309433bac5fb663e921eb30fd482cb4ceb176d98f59836ccfb5166d98b6085e028db30d531b9d5eb6612863e7aad6cc7b641b720902a56cca7043d9972d98400822ec197616bb0f458362c3f160b1b064d8332c139a093104e083232b1b31f7d0f598224c3e2616e30461825cc3d9a0af3064d8b8b42ef97759847e8bb9c79756759857982cf28eb31f6112ee5ed663efa1eb3044987c4c5e361e6326ac85b8c118609733e188c07a9ab31f7d0f598300cece209db06058ac2ab2b30ab90f725a56611fa0947068b87de4c2b316b305598208c5fb55e598600823f43d32099906cc87edc2f9e0c2f071787cbc155e0841070185c6415461f7d0f5997e6459da3a6b0415828ac12560a8b06c587e2c3e760bdb053d8224c80b30a630f318e5b2bf33581933cc82574d9922e9aabccc24f44f3567998464826cc1c4a5a99044987c4ca2322f1b04318798c15c629ed052882b3c91321fd1066282cc44be20dc70be382dec3ef609fb046387a1c134e0c97053387c143d5217cd057682f543f7a1772ad4cc20043efa1f3b065d82a2c1b160c8b04ed836ac1936327f04bc949a418060b390f6185e043e1a2740a44cc232411261f13178d8218c3cc60ae314f682b3c3fa20cc512f88371c178e17c705bd87dec19f609fb0b838231c3d0e09a70b538299c3e0a1ea90be687dd41692170912355a4667d8e0892a48cc224c4a8e08aca88cc2324136608930f898218c14c61e6305718a7b44fda0acf046385b1c3f8a0b7b0b7d85a1c138e08970fc38231412ea08b5065a87aa42ee60b71045e825a2b0330d2f1c968e21c1a5d7019841682b74154659e8a00cc5a1c130e0d8705bd833ec13f6091706f385a5cf7d308fd06ca9c282d7d373e925f4c3654a9c173e98600836544d5d63e984d9835ec11f60b7b067d8231c3e8e0a9704fc85dcc3ec60c84acf4c3574bf5169e9855a85dca93d30dd505b89cba2a3d31eb3051d87cecddd23f3b04495bba63e9608db0f9d828c451be0d7ca374c7acc12e60b630bdd82a2c147572e98f9e825a2a5d30b6d06be90ba64c9a179abe74c7d242d6a0a1b0bad82b6c3cea763106be513a616f63186bc74c7acc9ed20972b474c7df41916178b054587e2c3d561fdb053c8330c18054f698fa485ad43d660a0b0605879d47cb6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d5052f87d4c199a166d0b8c833fc3fc617490fea85e142e0e2907046f829e416f61fd30bcc8ba0496d16b758fa4823242d6a17e50bda83454142a0815063c8253c14be08df056e8c9fc1916098b05458362c14d608db051d87cec1456086b047887d4c2efa0b7d0f898224c16520a3d0fd4824f4157a0ae304d4835fc16c608050b7c85f8c19fe1e9d0b8c979442e9263d50f5485c1c1aea0b090be882deced897fb5a7da8362c131667b4a7dac2b6c16fa0bbd241859ed61b560c9b3ddac35e412f24529040052ed610021f490b5a99854a56a0a8b064582cecad6a0d8b05f58286c15b60cbb0f3a82df43e260bbd0fb487f8c18921fcb05c582eac1af24ec104bc55ad6100217cb06d58292418920d7904bc837046fdd52b58fa48372c11b6289cbe5ac2004d16a0d8b04c585f2c1b560a490624825e418e237eeb45ac7d242d6a0a1b056d832ec2efa1f130449821a4a0921e74bb9adacd4a9c15735841582a2c3d560d7922b8825e2d66b4019187352cd62d6a0a15040a96b4414bd43358fb79fd54129e1e952ffc9d4d6bdaa47d4aa9ad6f54f7a965358b838ef6411fa1707064382a1c6e8e0b7b0b7d827ec112e0b470f8b8f79419f208f93d6c82aca8c6b09253d1ac5ad46c2263a5252a8201c42764739067c823e416f60a1f04cf820e41af65625046f87f54806a0a5f06aa87f943cea344d06b2500d61802244d047e57f5610020e0905ce85e0415820cccb3eac59b4199947d58b8c9ef5615ba4be8adeac2b74c9f16bd5867482df297ab309b06455cf5610020ac1064658f5611923611040e8201c140e26c105bd833ec2d0e0867044387aa41692359d0f7485bb2a3ab1ea905a485d241a1220ccaf6ace89c3d4616a30f738379c17ce0b7b067d827ec100e170705238391c130e1efb187382494e9a96cd5be988300299ab475904005d356180208c9056e951e42e920b4919b48f71c18420d0905d08a6ec3fb17f558b5a82624c62a17e5060a8385411be0a5f05ae9b95414c2761538aa8e89cb42a0c8b04c58249415160d8b046d828ac2efa0b7d1be0824f41afe63a5370a5c5563e925c550594828ac1b16098b2d0a5b956ec2a5654a72ac7cd42ee57655a32a823f2acab47952e2a916528cab63a5252a8e8b4b5b208f8a52ac391c1a8e0b7b067d85a1c140e2b9aae2ac2324136609a90fa982494f12a71f9104e8391c1a8e7ac505bd833ec17a61687044b87c9c2ee61ea91ff68f79413aa3f5ca3cace89c3dce0de705f382dec19f609fb0b938261c152e1efb1ef28819c19fe092538fc93a528b2b1f490594820ac15161f1b06ad8236c3e7609cd0bbe8224c1a5a0b3ca74ac7d247fda63a506bf972541652082b054587c6c11b61f3b04e685df41a5a0892ae4ac23241352093d0f5498d042e6a358d050f5e256119209b306bd823ec3df60b7b067d827ec2e4e091704c382a5c17ce1ea91ff68f794744e17350f9992c561bea0bd3298ac27542ee56315b50a97452862b09312a629c312ba2b0b5d3b0a87d241652082b051582a2c1b160dcb0f8d8236c13160b7d2f0a82e74fc2b5a150f6657856b42a0c48b70ac5af419fd4e15b2ec83122ec2b09bd05f897242cc2b1f49057485da494e15a15955a82002d42b1f490664826a4124a08010fae9ef941afe093d17f585df4112608db056d8847c15160d8b064585f2c19362ab5200ac2004189209cd0f508caba9fcb0987067d823ec1bce71f913af5ef962d6a09953ad28819c19fe081d2b728ffb42d0e098705bd833ec1c8e08fb06f39c7e4744e63391af3823e4ac4a0a1f04cf820e411be1f55040485d943faa6464ab72deb94c74a3a2727325eb96100208c90b5a82984e3f217e106bd85dec11f60b7b0fbd833ec100e0b0706238319c130e1ea90be89d924143e1f5522b28237c2e6a7b65046d82b6c15160d8b064585f2c99897b6585be8cb74157a0dcb0be582fa415160d8b04f88596c19760a5d0f898263415c616eca2b2c5ad42cca08090b449724418920abd0be582fa41b1617d5050d879d29ccb16b518409bce4c672080705038267c143e0b7b067d87d541af60d472b12823e411be0839040487f54789964659a26879d288cb08fd10539c7e4c74a3a2733d28c204100e0a0705bd833ec112e0d47058b8f794a74967a5847e827d47fda168705bd8391c122e53a5b0ac823e2c74b1ee706f39f69616f60cfb04038261c573575a5846e8829ce3f272a530d28e89c3dce0b7b04038d844914961a58b5a9ebe4454e2ee721128d79c14be08df04cf829c416aa0aa50fea8c2b411d572a5847e827d47fda16870f438261c16f61f7b067d8245c1bce3a2705599a56483b216b2a452ca17c19fd70a5847e826cc1c2616870f438261c1b0e0b7b0fbd833ec13f61fe7048b82c9c104e16971ef2822cc3ea61f8304a982c941346177305e187cd413c965258b5a8345414f1792585588c70418a20b40a492c2654169d71258600823f4745a08f93f12c2b6419b2284cb712c7af412e54e259ff69d922ec4b17f30f8955896180208fd04928e8b4b44b08f906dc826e464797225848b922e42e2d62259c2c8336a844b08fd041988b9cb04a0cb3055982d4c3dea090306dc823e2b04b0c010464823f4122e0d1705bd87dec2d0e1fc706938389c3d520a8911f38379413720db9059282d0412061f53367c85bc42fb208f505325b7163d6609730bdd821ec15160d8b0f9d82f6c5e5a5569044991124ece161c5860082de413720a650b7882d029d8b0c9b04e65db1611921687042382fa43d517ac5872382d1c16f616fb044b85c5c7bca1f32a162c7acc2efa0b7d069e8c672998b301d19f382922a98b0801062482924114266d8ac62c26f448f568c5b40282a8ca18970c58ff6838c2a18b5d853d025831615e6205ca062c391cccf216b2afa2df2e4579d6f458f59995141b9e1fb305398af3c13b60ddb0fed82a2c3d161f8b0fa58356c11b61f3b0b9d85e2c2efa32a73ec25951610021f490b5a9a91411b60cdb056d85b6c15161e8b06c582e2c1056) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7b0f738389c2e2e0b4104818340c13b2479d05458206c5b0e0e15276e8367a93bb30e73f6e5c776180208fd044b8f8f4152d7edd9ef282b74739a6b9ca76ecf7942ea61f33057285bc418c97add8b5a823f4136608f907238251c1a8e0b4705bd87dec19f616fb06bd8349c3dce0897071387c9c190e3fed1746828642f8a475d1ef29057417a61fd30bb98240cd83a495ca3aec367c96ba098f056e9b35296bb16b50fae85b841c2a2d87040d8286c1c360a8b06c582e2c191617cb046590c52b2bb177304819257613aa1ed90fd2833941be9415d84d99eb141aa617730f9a837d41b4a09e4b32ec5ad419f22d07047c92e742f320d1f041c826e41b720d9f04e28fce41c2a2d870b778206c18360a8b0f4591e742cd61663060254176180208fd0b438261c16f60cfb0723823ec1bce5a25067c51e763efa09db12c68b0c2d73b4f61366a52e7611fa0cf9047c882743db20db9159c57676b42a4cd51b138263aeb3b703904005567613b62e91054582134b33b1f1b0f665a6765d220a8b0ba887d2ce189619db01c87df2833b7ef90fa45fa761aba6f6caf4ec5c1c3e0e0b7b0fbd87f1c1c4e2486a34ed0a742e0e1f0705bd87dec3f8e781d07138d21a853b09490ba485c24111266f90408984741af60afb0f6a82dec2df60a2706138921aa13b08fd070987c1c190e290727b087dec2df61fd306738205cb892084304d15ac761af608fb05bd833ec122e7aed1de35f4763efa345d0f595b47618c60c02a68ec7b8c171a0d6caa8ec2bc46259651d84439b3528a3b16e30f895e47616f6080704585a47611fa09b305d187e8c59b9611d86008cc0411917e1d8b439587416f60851040382ac2ac3b0c010b438261c16f60cfb0403823ec19620dd105a0588762d1a0e20a10edc064bcb17c1d8712829442e096c1d847e826cc3dce089704818234c2ee5781d84d9835ec112e72ed337c9aee413aa37bb14835ffb63ec674ecaff6c3004119208fd04d985f74107a0b370507822bc137e1eff0bff8293c10be1f5f040f87d4c2daa08f1044e8239c19ce0ae705bd87dec13f60d7b069387b9c1a2e0927053282f641bb2090305a087f4c3e1217b937365ebb62e0e0a2704a485b9410c972ed846485a1c3f8e1ea9187385c942e1227ef04325d3b613663de513ad85dca89db08c7066382dec3ef61687060393892a1db1f7d05b18300c48b20a3aafb6c9114a3f16f6d840087df4e6da0899064c8373c165e167935b6d1734ecd94b6d86a8927a2e6db542d21b654db612ea0ce5043250db6de5a09893f368818411b60adb0b6d82a2c1b160b8b04ed836ac19360abb0f8982734d0da1eccbf36c5ad49f5a752cb736c22cc2eea0be4bb36c7acc3d560dab05458362c15b60cbb0bbe82df4c18a0892b136c7d4c11e2169d04738339c16f61f7b06bd85a1c3e0e30e7337c85d22d0db08010fbe89c44118609a106018360c2cf15fad846d9f0c4a6594fad840087d242d6a1eb30bca831542f921fb30539952b4102a79ad0f9d832ec15160d8b06458276c193633ed1ac885e02f35b1f130449906b415161f1b2e1c8cfb45d2141ad840087df43d96085b0b2d8276c143a5c39044d8326c2d361e8b06c587e2c19560b5b056d85eac2efa0b3d17a08298ce79954ad8fbe8b61c10360a1b070d82a2c1b160b8b04ed958c41b560abb3cb48300ade5b16b52196934b4131e0d1516c38206c14360a8b06c58322cad69532d8fbe9e3349bb1432d8b5a8313c40c20d151f4e534b62d6a752d8f59924b41a2a3e9d0bbe82df4edb2774ca496c5ad43efa69390f898224cb85a08db056d8fa7415160d8b040a8216c2cb609db0bdd836acdb9a502d050e8300c137a6038ae16c7acc2efa0b7d057989e6aa85b1f490f64827248c71782d8f8387dec19cd682d84fa8c39c7ad608b2a816c20043efa08db066d8d87415161e8b0f658216c2cb609db0bdd832ac143a6dcd39e6c300c7e421f4304618280412120a5cb6e6c7df43d660cfd063197b3412e545cd8f55836ac15160d8b0bdd82b6c197661cda16287c4a839b0c8931c88e97abd9b1eb3349c9d89410021f7d349c87af43e26089305be82f8c2d0608db056d82a2c1b160aab042d836ac143a16792e4885a84197178cd8fbe82b6c2db60d8b05c58326c157653d8a066c7df49ab20c030f898ad3413b5774dbaec9b714ce9b0a8b06058b782f69b1f7d0f5985ff43ffa0c93054985a4c3d2609930b39879cc156e0d0f0b87826bc1a7e087f05ff87ffc15fa09fd05d9821cc866a73f53e2682574f49a464d056e9f2d4129d464db52685ad2f49b16b525269a9361a2a424ca526d893415ba408d04a758936976a424d856e8253af89b790d3a2685f94911a28c6ba26c7d242d6a688d0bda83454142a081504a78297c11be4b8d0594820ac15161f1b06ad8236c3e76089306ae85df4167a0d2d04e652e36119209a90b8c92cd41aba08f10fa98819c19fe7e8d0bbe82df4147a0abd2f2887aa4161217350be882524716276c4bf46c200411b60cdb056d85b6c15161e8b06c582e2c19160b3b0b35836ac19360abb04e68cfb43e2617810ff185f043e1a09c10b3c96ea4130a0804b446d4234911b0b5d3e5a90232a11b094f1033920c2811b08010fa485ad41652082b051595cd415160d8b2f488372c3d5609eb040d87cec13162f4106bc825e43cea33a7056a85e043e4a16a10bc45e4363e920d69066483574100208c90b5a9afd4f7ea0d15050a8253c14be09bd2e4882df413e20c09046d82b6c15160d8b06458326c2e32178137fa82d242e0e1f0705bd87dec2d0e0ce70f54835c4139a0b0d0f86835fc3ea61f3d0b4e5bfd6cdf20be106bd9fd8416f6170704a45efd6976a7fb504a75afd62fca4bb514635cfd614c20d5d3efa92f5464fd7df5b5ba937d413c2094ea6fac2624518e0add3cfa9b5a411b579f58bbe82df4157a327f0fa485ad41916168b04c582a2c3d160d8b0f5587dac10360d1b0f8d87cec2e760a2b0f8982ca41352086905d4824f43cea55610552835fce7aa) (ReplayFast.packedGroup 6 0x55138b5a87acc12e654131d139444c3e260db504855444e1bc6772304975044e3d661ec50412828943e260893066787d3c12c63fbcbd09c5ad4ee463fed38fc93d8c4076092f066782d44138a17e306225304e2d6a0dc52f9c5504e2d6a1eb306d985fcc3e260b1306e282d8ae0273c450bbc5404e2d6a1eb304b987f8c138a4938b7f1c26542d461ea32ef155f8e3d660c8b04c582a2c1b1608db0f9d821ec2efa0b7d058982bccdc495de3847e87c642cae17b705e7820bc2e5e0caf0f578333c3e9e09032e3e93f943dce0de705f38ffb416f60cfb04fd8391c2e4e0a970f7d8f7949ec60a2f1db59338c151608db2e71c5df4af320b7ca671c23243d6609b3041582bac2f76097305f985dcc17aa0df5045a82cd43d5209cf04d48c3da9ec70c010f28880ec13a20b411f9c8c9942ef16b63840087df42fea1ff5066658d8e2d6a5ca30bf2831d4136a17b5068a83854182a4c630bbe9258c16f96963871e89daa92c708010fa487df43d66693938dc97ae4b18a1ebd0f8985c4c151646491dee8348c3e460af32e168faecff0676710fd48226415320804a631c236c15b616db05458362c1716096b064d82aec3e260e233fc1820043efa65050f8c83264153216570bdb82f3c105e172f065787abc169e09cf0b6782114199e0b35055c82094eb4776a338fc835ec11f60b7b067d8391c2e4e0987054b87de47fda3de506fa87b54174a7894bb51c26cc973a505d07238351c7fda0b7b067d8349c112e1f271ef292c5482b95ca3a0be9e48ad9470bf10ff89a28ae947080104509710ac94708bf2251c5af441ba42e906b65a28e10021f49046d82b6c15160d8b0645820ac2f96341d0bc05dc8e17ce63a504fd87bece3f17b23aa9190ee42d6a0bc52a918fa7413b60bdb05458362c1b960a2b20ce5d48e103a4464aa91c5ad4178a2f2d3f4e5e48e100264230415828ac15160d8b06e58346c3e3608db295a8262c14920c493fc185df416fa422332829288e139a1ecd05e087a842f014223840087df41a021efd25e182b3468d60c8cb211c20043efa4cfd3fc19e10c3e3216570bdb82f3c105e172f065787abc1a021efd23619af0ca8f947c3be188236af78716b505e2985f2d78773c325e1c2e74b3b173c38fa487acc159a41c320ce8292411b60cdb06d482ea415161e8b0bdd82c6c191a1ebd0b5e825cc3cc63b2ca0e1c2f2c2f961e8b06c582c6c15b6177d049e832328d870b7d25388236c19b60adb054587a2c1b161e9b042d8596c2f76097b058d82e6c2f960a4925218388c15460b4f24929d50c124a4b4338fc9b50c14e216cf050e87d4cedf21f9d04e78334cf58a4b9ca5a1db50c13520a710b6787d4cf12a76f904e75b50e3e920bf105945d50e3e92094d06c6824bc179a179d04ce9d854edf20b2904e7826a414e20da905d485b3c3e5a0a2f0fa982494d486789538fc5a90e124a7654a521c5ad4139a1ecd0f8982c4c1b6a4c42ae21c7d2416d20cd0a621c7acc2f3a090b04b98798c191978438fbe9de0cca0a0b7d04e687b3416260a833ac15fe0e10021f7d0bfa87fd4159977838b5a87df43d66650504e687b343e260b1306e282a0ceb06177d20ce834b415e64ba905e55d60e100208db066d82b6c15161e8b06c58322c163617cb05249005417820c8caf41c7b341626401505b15da0e3efa1eb33e4185a4c3d2609fd04398819cc8061fe305be8993416757c83840087df4cbfa0899064c85a64195e1eaf0f7e82ff488060e2305518328c1a26091305a7924949fca71f906bd823ec16f60cfb07238231c2e4e0a971ef2935f42d9e560306f19540c5a760b7d1a2590672aa071f490b5a8336c3db632670f4587e2c2eaa08eb04dd8246c3cea0ca5045299854691e0b28ab01c7acc1366640305be8236c15160aeb059d87f8c17e60a0b0bf985dcc1aca0bd504e782cd41be96403a77e87aca88071eb30f669c00c1816166d3b7e5c00e13660b7d046d82b6c15160d8b059d836ac3cf20b4f38fc835ec11f60b7b067d85c9c152e0d8d0ff19dbe417e609cf0bb987c54166a088b3ab0597f63efa650504e687b34a3fa08c30b3696bf2a3fb1f7d0f59827343d9a08c32d7e93bf6181676fd8ff182cec15160dcb046d90672b5fb08010fbe82df487724a71046d8300c3d420a8b04468c0b299fb0c9b054d8362c17160adb0fe59e9f2b1fb3ded056d5a3f6180247391d1d89b1c1c8e094706a382dec3ef60cfb06bd82fec2f0e09673ebe82d0413a216b90b988c6ec7a72090512f85f5f619b26648aebec5e043e1a0acca6bec23242daa08d906fa87de4116a09453e0e87aa292fb327f28be5c5f69f920b3ca8bec5fb4c2fb0aa33f4e505f63e760cbb055d82a2c1b160b8b041585f2c2db67a7da0ce82df2b4fb0aa3193f99ed294fb08f9201a833e2a4fb0d7b3ed2823ea84fb35471b085f1f63fa231baae3ec201c42764c7d85bd87b9c744d547d9b1687d22c8fb5a15196e511f63e821f90bc3ec7df4157e2061243ec94b41805707d85458362c15b65eb8a03ec7d74ca097fbd9daf82002bf7b1eab0f8d9eed29f7b178b193f5def62d6a0a1916c39fa748492081aaddec2a2c1b160c8b04ed8326ceb3963bd96c39fa74dad2081aaeded3354eb396dbd9d1387b9c13ce0de705f385fb43eba0b7b0fbd833ec13f60e47051385c9c3d2e0dc705938261c3e8e0a970f7d8f794a57a0d9f152985ad42f8a4b5ca95ec3004119216b50fbe826ccb27a17790bcc85b6411b20b410b7787be412420dc51ea48218c2cc60d6304ef8ffb45d1a16e117488300cc67a09750f9a85cd42ee61ea906a9832f41be5633d84d9837d413aa177305e98300417ca0ba10fa28347ce5b228acac9ec30042d6a083904dc82de415720b41068f85d04138a3431231e833d43ea661c4a31ec7df45d1a16e13e1e85b542dde28751bac9a67418057c3d84d9837d43e6a08e50bb98354c3f49643d860085ad411fa505d0bf69eb74107209b906dc82ae41a3e09c538ee92774131e0c19332e8391c128e0b4705bd87dec2df6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94706a382d1c16f61f7b067d85bec2d0e0cc705038321c4076170505a487ba4c8d160aba7e585d3a81570a613f4e838442e9d6f2ba0c587ea4f9160930ab95d772cf6560a6139f95ecae80561e950492990ac2e32552b05f782bbc11e2174924958221c84fa17eeaa95d14ac12fe774aa295c7944dc5608f1062f9dd2a92571eb32ff9927cc46b6177d044982bcc5bf56e2b8600823242e9217070f838221c16f61f7b067d835ec2d0e0bfb0bc38281c96da17310f5487b4416820cd9310e590ae11fa09b306c985e4c1c3e165f0b8c823c47a8e61f8a015d3f2c1b2a5ccb37e5d7fcc654d4fcb8f59925f41916098b2bf182a2c1b1608db0f9d821ec2efa42c5044982bccade55dcbb2a59d72c1b2a55cabae5c3844f7e555cb8b5a9672c142a6cc92c145672e11fa09b323259732c124a60cb06d185e8c183e097f047f85c643ca2081d1b088301c140e1f7b067d85e9c110e0dad05d685c742e915ccb860082324175e1e6f04b7820742e320e2518409f8744d820c0720658281ac19709253ba55032e3ef60cfb0bc38221c96da51d4bba5c3004119220a7388585c6497d2544105a485d24744e1f7106f382d0419f60d0913135352e3efa1683064187a92ca971f490b5a87df43d665ff324f985df416fa08930f8982bccd5e62f3b060582ea410d2558b21625192e3efa08fd0f59826cc1b260b93047782dfc1c3e682d04929fe2c15fe5ff324f985df416fa08930f8982bcc18160bbd0b3691924b21646e8bfc5c23246c22081d04038301c140e7e1d05bd87dec19f61787044382c5c96da0b490ba4822cc3d521f710bba827a496d1558ba37482a2c10f61683064187dac1b161ea504d285dacae15418b8fa487accade60db305798224c11760abb0b5d8996c3d160b8b0fc58352c2db60ccb35ea9dc2af9171f4b04658332c15160b8b0fc585eec2db616bb30e65622e1696174b054587a2c11b61f3b0fdd98732fe1708010518824c41a4216d0bb85d9c2c1001570b8ff283492ce170a31223e838c2f6171eb30f898fb74e5a617f305fb879dc16ca081d22855742e3efa08930f898fb74fa3a40b90ff15142e16ee1fd123985642e15060cccb485c7df480b21eb2b885c5c1c98fa6534b085ce89c6bcd410bbff98224afc1709b30b8285a141bea09f90fb18bb6acc171f7d0f598236c2db60a8b05c58276c2f760abb0449901643e255c0b847e826cc3f46097f047f87a7c3ca236110fe88201c89da0b7b06428271c12ea691cbff9df4743e255ff3846d85b6c15160b8b04ed85eec15763edcbdf9c2984f78608ef29f99cfce1aba4638a9f9c388cd18963f38fbe835e4d2d23e1caef9d99c45e596df3846d8336c15161e8b0fd5859ac2df24c12acf9cffb4764a67a4a4f9c2aec7c5a3b5aa8f9c7af4ece161f38464826cc14aa16550f779e764173d76f3ad0a9d672ade76af3059e82df416b61e8b066d5abcedc92205ca579c348415a172f3b17987acaa5e70a8b1d3c58bce1056092b054587e2c3e760a7b38795d3ced2720892aa79c7acc11b616db054582e2c2f760abb3879dcb4c12e550f384cb837cc2ee540f395e78f734b4295f73840087df417020899064c82a642d3216570f578340411021efd05fe9c14cd7a66d7304929a5cadae716b50bf287c54152a09cf0b678c3dc16aa308eb4b9c5ad43d6609b33599836cc3ee64c130fa79c1cc138a0d13066798d8c14c23a3b109d89b1c7fda0e4706a382dec19f608970f9385dcc7bca7069065a8fcf46376173106fa85ae41a0a25f0b839c5ad4e36609b5070a830542d9e09cf0b6a8236411920c31352993f94d5a63fed066788e443f0a0b510568835a43d520a513e0e827e42e8e1f4705bd833ec100e08fb38fc85cc2e3670c3127f28ffb4f5666363141e82984169a0a2f06e6884ec1ada49b8bd59c244cf1661fe30436912cc145e0dcd3a5982984169a213b2e9c82db2e9670c493a518363416d944b3841688b3af16717e3049782f34ee660a2f040e98ce414c20a4906249d50c191a0accbb99c7d241c7a3b2d0b9682e443e9a4eb8b599c7acc12e60bf32fe985ad4b26609c506e28344c199e1f4f31b193f9414c23fed3019564ced8661f4f351998d8c2e264033053082d341ac60ccf0517837341ada092f3b9192954a4fa35e6b519c5ad43d6617f3050582f8c1aca1e7520e98333ad8674fe51ff69a0cc17c60ccf326989b1c14c27682b419d8d8c14c240330667980cec9a626c6a019c5ad41c6a0844afe9c5ad418ea09b5070a830542d9e09cf3569885f4199d6bd38b5a87acc822660d304b982fcce5a60ccf249299b4c2d6a1eb33b6987d3c1b8a2f410f899504c14160d650f3a9074e139e0d55059a82ae4eb4616cebb69c5ad485a666d3870a830542d9e09cf3569c2cd4157275a2b969c5ad4138a0be30f8950b4e199e4fe51ff69934c4d8e0a6122019728ac9a70e4706a39b4e416f60cfb0bba8225c3e4e4ce2b069c5ad43d660db3260987d3c924a615306189554c138a1fb531a9838f476d61fe3050e9b14ac6a70a2f3a899744c125e6363040e82984c67155538f598224c92720863047985bcc145e0ca5332985b3ac2a716b5063a83854112649390b678218c145e66538b6a82364b4a57a53864682732b4a74ef93529c231c198e0b7b0fbd835ec3dce094738fc9c492d8a71f4906c6821743d9a0ccd05f89d28c1b127f1306465214e9fca3fecb829c7acc1c4641133549825cc9f266b933bc953e4eaa260a2ebbc9c5ad4c6c61f130530827141b8a6fe2b5c9c5ad43d660ae30bf98282c1bc60be304978333c924a3a270f738279c1bce0b7b0fbd833ec2e4e0dc704c382a5c7bca5693063a8bd043e9e3fed267155a4e1aca09cf059a82ae43fa216c4b549c7d242d6a1eb306d99304c3e9e4f13249c8edac1c7a09c50be287ed4a0260d8d0f6683334143a085d05f883624e9467f13859482db41c5a0c68a789c28bc924a3a270b5187b9c1bce0be705bd833ec13f6080707238261c3df67a12ae89c5ad4138a1fe33a89c3634f691) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55051a835f61e2d6a0c1905c798814aa69758786ae90a1c930e458785309fe0cb30f1f1b383e8326a930f518738c3d54d4171d51878b5a82494bd0e74870b9f57a1e1ac62e9b046d8336c15161e8b0b2d82e6c115a172d06c89a58ca50f340105f882172850f081b048d82a2c3f161edb2f5c5d21eee464a55293e8e8b411f235e72b12900d42e3e0d5f270385e7a810f5707053094fccd00a095d358398812ae0f16b52a9a82e3c18321f5d3583c7acc654e22670b5e8819c894608db066d87b6c1b6617e3054587a2c3f166df30b2d836ec1956091b0bac94ea4ac0e1ed2bf03c7e6411495e07bc9283002dc0f67d505be5381e3faa5606bb03c2074469956079ed385ad2cc0f4af304005181e3e927c0717cd5681e488a0866b503d982c1aba45fab903c2494ea4552078f8482c24c239420792a487c4af80f1f7d0bbe927cc1a7a08930f898b7ec2cc63f90bc03c221c169158078fbe87acc1806767133a68276ac00f171935f45001e112649191dde87ceadff70b5d2afd53fee180208fd047c9f89419f147fb84d985dcc12a67fecb5fdc322c1316178b05458362c3f161f3b043d87f6c1126690b0f89557eef3f6660b22fdd24e4b9c579fba0fd8cd74b42a4638a4fdd306c2d1d71fba87d8595ce1f641fba31c968541916098b2bf182a2c1b1608db0f9d981ec10f6177d21628224c18c656f2b17dc23f43e620807050382dec19f608670f738351c744e08f91bed87f0c18460cecb87dd306c10ad50fb871287df499b67b3b2e3d833f492f6677b2ff988372cef71eb3231c968541916168b04c585e2cafc60a8b0f458362c3f1608db0f9d85cec10f61fdb05be8224cfa3a5e48b4bdcea741975497b86c78293c1a9e0e4f0fc7921eca7761f7d04ca971f4f8f65ff324f982df411261f1306de82ef42cda0a83232483332f8f776bb0427571ee3efa7bbb3fdd981ec15160c8b04ed85eec1806707b243dd3f2c151d707bbcdd96854b1b1607b846d87cecd7757fbba75d828fc167e0d8f06ef826543ca253bb25dd5eeeebfe649f335ddd5aec2ef94bbb8bef82074c77553bb8530918e2c7771f7d2e3e87cc43fa20b1f3cdd87c4cad7609e3243e85df2f37708010f9d832ec46c60a8b06c58280419c209db064d89c44c6c54ebbad5d9f96aed7748531b0855aee3d6608930f8982bcc8b355abb8fbe8236c15b616db2ff982a2c1b160b8b06458276c19360abb060187c4c118609e3245d9f8541c9d48bbb05d9f854149d50bbae3e87cc2c1777e1506a787e3c109e1e8f04ca9214ca3f25c7d053087b32f67708010fbe8226419320bcf0b97832bc3d5e0d010f7e82ff4111e0a2f329282d3cb2764925281d564ee14c271f906bd823ec16f60cfb04038231c130e1f471ff6928ec19b60adb0f458362c16360c9b3d29528ee119216b50bbe82df4cfb6092f28fc9d92413f217d10f54826a41baa7c1d2b7982364edb20e150b67540ee97b6177d05be99f6c125e6fdbbb91949f494aa3a27389259f6e3d6649f306de8224c15e646e8a5edc7acc11b60cdb056d85b6c3db65ba9054587a2c1b160b8b0fc5836cc1696082b04b582bac3d36179b042d8596c167617bb04bd8352c1a56166b047582c6c17360e3b0be58326c1576091b2fb987c4c2d7a485328ad87f8a99b708010fbe87acc13124c1b044c832641532169905e785cbc195e1eaf0680822043dfa0bfd05179f06cde361fb92f2d9d7e42e327e5b046d82b6c2db65ba905458362c17160db3059d8392c19360abb06f087c4ca2b61fe306c687b32a2b717e30497971f46c217e5bbdd485df2bcb71f49234d829846a0e0d7b047d82dec19f608c70fa395e6c3d0a09f93e2d9bcac2ef97c5b8fa48236c19b616db2dd482a2c3d160b8b04158352c11960abb354d824c411260da90b488218cf13627ed046c85b3aaf371eb33ccd8236c15b616db2dd482a2c1b160b8b06d982cec193608cb055d87b34e18a1f130f3687f8a8b374e9b23745e66e3e92177d05be9062c1992588b3e4587ea4fe1651e905458bcea9d371eb306d98302cb7520b7ca34dcc37c61ce0add294d5aa6e3e920b290fa89dc2aa537710b0ba4821c4d2720893304d85b3cf1365ba923749126e3d7a0b7cbc4dc7acc15e616f3047985df4c44a1ea4b04dc23648df254790b518f602de3716b505a79bdb414f20a6104da82854102a16cf04e785b54136617190f289586c199e24310bf1824bc6c22080706038381c16f61f7b0b7d85d1c112e0cc70453827e47bca0c8506fa87d8c9ca9561b859a82b74f4f23de506fa9a86e2e4e1f2705bd833ec1af61687328e5f06e2fca1e95053c82d3a98370add2ef55d06e3dfe1e7f0fbf85a7cb8fa171928fc5a06e18020d7b04e382d042d7216c4a00dc231c198e0b7b0fbd87b9c128e3d88abf5c3004119217b10fd8837dc2cee17f704bb85c641c4a51f9275883922bbd70c01046490bac9ed60c41052082aa42d521f370b5b85d5cfdd60a613f4e838441aad7eebb77593f2c1aad6eeb851295bac2e323500ab75c201c140e090705bd833ec13f61ee7044b82c5c744e7be8a175c300411920e4104a085ec43f6208a906548243c3e1e167706ca9fdac1a9240eb27e5831da81d70a2538855fdae14c27e9d0708831da9ed75e6b3435822bc137e1eff0bff8207c3cfe0d953eb582984fd3a0e1105b75f5ae2e320e250f28955ac9f960b6eaab5d71f41562081d0fbf9952cbfda085f0b3285b5411e21f532f4e85d22bcd71fcf0f6f828fc167e0ddf0f77911ac1b2a4a6b27e5831ba94d70a250b8c8794498d6654b0bef971f4103a0ab0a635c2e7c11e2174916a3987ca88d70a613f4e8384418dd686b8600823f4c3560a0d0486834343e7e0def06ca946ac144a0e110b8c87944bb56081d065f97fccca96177d0fcf828f411e249aaaed5c2ac4180e1f7b0bd3836b4135a0863051e8bfac112569aba0d4836b2935717493c1687c72a3574fcb0b37586ae180208fd2b9587a6413320d9907178233c81560d95046485c641c4a1e51305585de41c8e) (ReplayFast.packedGroup 6 0x9b105d883172b8ef677b29db5b1de3e9217bb043d831ec15160d8b05c58372c3d560a6b068d87c6c1ab608db04c5831ac2efa0b3d0564821a4c8fa53b70b318b7b4b2ae16f9242b918e2a76f4c1b24fd85e3c191e09b738fd5b6de10021f490f5982a0412220b110f8882e5c14ae16d705eb824dc2e6e0cb7070085c042d927fd704b985eec3f76087b054587a2c1b160a4b056587aac3ed60d1b0f8d8356c11b61f9b0f2d8316c17b60a1d345b9ed64fd5168b7860085ad43efa17e9060c8286410ea1f970b388365415ba6007311b9d9c4b2ae29ed06a18230c19867b9704168bd043eae1ecd0666830dc16ae0c250530837841a5a1fd1053c825f42f320abd052e827c416927f970b838221c59120b7b067d85a1c138e1ea7050385f3451b208610f76588de3efa0c83178d82a0c2d0616630feb82cf4199a09cd04d282d5c12fa0a61046b838942cda5d17061b5ff5e2d6a1eb304d982fcc181616e306f182f8c186e1f572e6b8276c1bb617db054587a2c17161f1b06ad8236c3cb60a5b04be82df4143a0a3d059e85fa418322f41069687e5c16ae09cd06ca82b7414c20c5d04f882d242e0e1f0705bd87dec112e17731ef282f5412a66056ae6bc7df418062f1b0b3187f5c16ae1fc52fab9fd5c16fa5fad053087f44103a1e510f985fd5e2fd251f8afabc26cc100e0c0705bd87dec112e09970bb982f548ff56b578601832348f2d73578bf987d0cece1635785458362c19165a7caeabc24949aad6d57993f9eed29aaf1fb9290287a545d196557a511820028aaf40153f0a5e55e14c24e14acabc7df418060c8d046183332a2af1eb30bbe82df419e65e578ff9825cadcaf4cfd32fe98d8aecaf0da32e055595e3fc60b12b32bc7acc1b660c0b12c85695e10021f490f58826c410921eb6b12bc5de41c8e094705bd87decddce0cc706ea9f072c8af09db0fed82a2c3f16178b2fde5215e10020cc10fa082012c0af09b3064b943caff2f0867063382dec3ef617070f438c39c16914797856183332f72f1ee305c685db2d72f1fd1040e94a9cc3cd539784499001c11760b910f458352adb2f08f10fa9907348d395597847885b543ea66b1cbccbc798c1c7a6918b4cbc2d8ca1da46e9071d85b8c840d41978fa487acc10aa0c550bbb94a5aed2f1f7d0712830942dde0d1f10169aa5e18061663062c8f522a52f1ec90be487ecc14e6643d04375b25ec92e2ceca64bc5ad41b8a0bc505d75925e10560a2b049582a2c1b161f8b0f9d82f6c14f641e6a04bc2b743ea641cd3e8b5bc5e2d6a0e370ffb8818411b60adb0f6d82a2c1b161f8b064587bac1236497d2adc5f45ea13a1748ae8bd49f43ca263a51b0882074100e0c0705038381cfc3a0b7b0fbd833ec2df617470fe385f9c112e0cc707138221c114e3de52a3c8300411fa09b30b6a837d4fc160dd905ec82d0412060a4d3ff395f9c1ae217250432839241aa60d33071985e842ee60b0b05115ff9e11921ea92b73822d43ec66b90abf3c26cc1baa0df5059a87cd413f217730fb1898b2a7cf17ed06ae93f2a87cf0c01047e835043d320b9905db85f3c185e1f2f04d7836bcd5ce0add0b5a97b9c191d61e7840e8cd3283cf0bed3ab38e9aabdcf0c192be35bb9e1192168719f25db9e64fe0978ab73c232413661687044b9a7a43d516ae78b5a9b39c18320a7516768323c9ece17ed14765b39e2d6a57c7064785c641b2a6f673873828543d9e1f5328735c39efece4f66a873c23c42e922d4706325fd9e2fda335d24be5bd9e14c2517ca7b3c233c2fda421cabb3c23243ca251f9040388ae416f6172912f85cd9e13b60bdb05458362c11b60a2b043d9aa9a9acf61c70f595d59ed2160892aab3d099cbcce5b85201387ee4124a09953a82967ccca0a41678fa49819c3d655e678b5a9f49c804e17e5070a83054124a55053a828297c11be1f53104e9c894818942678b5a9319cf69a0c753e935319eb74e64c72be399e9c124a09952cf99db1c3e921eb32afd9819e2f2a1f95042a831543d9217c90fd9829cc5d1967a7ab93879bc1ade4ac6add3c5ad43d8a09c505e2831d49b4e1e6f0437835bcad8e4326a6d3c2654ea0a59f32b63881847aca58a73b7c96764c6c66ca3057190c9c16be089f055c87f444af576a78b5a8bcb41a2a7b230fed8b73444b96aa78fa487accac0a43b8a953d681c19d962a7b5b187c6c59de4cfcae53d629cb3b26ca305f89dae416fa0a8b05ce96672b14f1f492d0a8322c131657e305458362c11b60a2b043d96314858a0b28ab93c5ad418ea0d150537821bc3ede0b4f06b785fb4804e6ffaa193d631478d57d278fa487df43d661ffd0b4987a4c2ce61e7306bf85fb4ec2a5c273b13968541916098b05458362c11b60a2b3c135d89e1002301d06249a28c16fa419d05ce820ac14560a8b06c587c6c13165d7cae13c7d241b9617cb05458362c10560adb3c13d601416515827869187c8c5ad67027a6ac9d9c453d6449aa013c5fb41546086f0fb782d3c1ade407cabe3c5fb413c27bc2a3e3c5fb4f6997bc7840087d243d6616810714824a4116e09570bf6827847d3a0b7d0bbe87af4db8a0af30449832ec1b1617cb064d93852a38f099539035871ecc167b5905be85df43e761ebd1a4d5db1e40c256c7846d82b6c15160d8b06458276ca98d4ac78f599bfec14e62d872e188206c14360a8b06c58322ca98f0c9b3b795931e14c2750537b6835bc169e086f37fd5c31e2daa5e9ca863c2a8c19460a6f04ca9f61c970e458721239ad1c13de0a2538c3830c4e68d6b47a0439d61c117d734784f78e8ec4276485322a385df416fa32a72c6287af477ba299aa2a3c236c19b60a8b0f4585e6c2cb60d4b05cd9591c2e7e299b101d85af416a20b6cab23da91c2e5a1f2d04899c91cc9456a47b4b1824f4a50d7247846485a4465da0b90a123c23242d6a1ec504e2837142f8a0d130b8f827bc8e723a3b13639214c1c8e68fd05bd82e3c138e44a3045f87f44f8fa286b0f5485ae4116a28d905099b4e2970f095d0fae82e3caa6a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8b0bdd823ac2f960e1b0b6d9455cb4ae0b7d06ca87fcc12e6699f0f3a82a9415ba0d77047887d4c520e682d0ba48f17c14c25271043b5e77e95be5edf0f9d82aec5fd60a8b05c59db64ebb22a2caf6fc7df411261f133dac87d0cc6be329d0b318258cb00e0b7ca56fc5ad43efa1eb30ff48b3b474d60a2b049585fcc3e860d8b0fc58996c17b60a7b1c2e8224a91bf1f7d0f598276c2f76097b2aaf5fd7eee464a55293e9842a9ebf63a51d139d952aebf0c01047e83834121a1f3f06f787c7c197e1fc535cb58d7ed6da6ffb29db5f57e1c225c7caeafc7df42cb609db1f4882972aabf0c0304b985b8c3d7a16b505be82ed41215715f8fbe87acc3e360c9b05458362c13b617bb065d8300c8a3a0972a32fc20043e921eb321c7836cc3ee64cef0b5887ac413620db105d8820a42f2e0bb70fbb85bdc101e0e0f0587824043e020ac9240f9e07c11261f3b045d832ec15760a8b0f458362c17160aeb0b2d8276c18760d4b0475820ec13760e4b0be5836ac2db66e1f06819a67c18ba0abd30cf5a67e2d6a1eb3043a87bcc2ef9619f8fbe87accb63e0a3d0679859f4154a5a5706bb8365415ba08f10fa99927c139a0b0d06c185a741af208e7043b82dec78be168718735927e14c246f9278f9794414ba30e706a68f17c812e0b83043b82ddc10f21764a78fc23f4544e09030be98370cb9726d96ad8fc5ad43efa177d132385fa418320bb5042987a0c3d6e0b6506bb827341b2a0add05bb823c478be0a61204b5c47e1c7a170d04be85cb4199a0c6d05e65b87e2d6a1f7d06019a07c1c7a177d060c8286410ea26470b2982294883e3a8106f0821e4fc0e09c305c883534171a4006a20fdfce43ef9781f86318798cd03f7fef04fb5207e3e360c9b05458362c19765aeebff7c7df43d665def23f785df415e645cf044951fbe11b60cdb0b6d82a2c3d160b8b04ed82c6c15767defacab87c4abbdf16b50f5985fa4183208750f5b8365493de606f197387cea93df65cf38f7c7acc11261f1304798258c14ee0e252d7782a2c1a3652ef06468298413995aef8b2d8276c167617bb2e8554bbe3ed60d1b0552832341aee53770666533be100216b50f599873c2fd21fe9040c8306414320bb5043a905bc59da49391d358996c10560c2b0515824ac11260a8b0f458362c3f160af306318346c3e3608db04e58796c2e76098b062d82f6c14f6595704be8287414025d0b138897f541211416f840087d243d660911068885c443e220b97052b85b5c17ae09370b9b832dc1c0217010fcb8365415ba79970feb94abcf75e706f064d8362c15b60cbb38e4825f2e0df1eb332e7981be11261f130579825f411b60cdb054587a2c13b60b1b2cab5eebe3efa1eb306318224c11760cbb055d87a2c1b160b8b0b65859ac11d60e4b06d58326c2db616710502825f416ae0cf3071299abc139a0d8304d2835e411ae3c5f04ab59abe14c20de13ba59ae3c11ae08f10fa995cbaa55f1f7d055e859f48e5e0c630449822ec197626470f458362c3f2608530f418260c2cd60c9b046b9304c139a3c5f047882d5c14c2572f8ba49025ce18d472f8fbe988bc3e36089b064d85a6c15161e8b06c587e2c10b6165b04ed82cec2f760b1b065d85eac143a0c032e858fb7466da0c8d0f8989964198609f1061b82d5c3eae51c707129fd5c12ae0a0704bc833ec14c27806b117c2324cb9e08930f898258c15c60b5707129df3c15160d1b064683334139a166d0530830dcc7aa172906ea82dc43e7a235ebbe7c7df410b6165b04ed82cec2f760a1d06019742c7dba7d1d0461827c4186e1f570f669fd5c14c2275cb2e7c7df48b9f1f3b045d82a2c3d1609db058d9473e971e0c02b0e7dfb3ccc162aecbf67d9b3cdff676d935b694edc653a177cb367c20043e920911068885c44172e0a570b6b82f5c126e1737065b838042d921fd733a782df411b60cdb056d85b6c15161e8b06c582e2c13b60b1b064d82aec11261f1306319655ace9f1f7d32a78236c19b60adb0b6d82a2c3d160d8b05c58276c16360c9b055d92e3cda3a0892b2a7c5ad43efa1eb30bbe82bcc19e61ef3044987cec11760cbb055d82a2c3d160d8b05c58276c2d96166b047582c6c2f960c9b070d828143cea0b57071292e3cc89e0c02ba27c360c1bc209ccb227cca9c186e081d20279ef1c132a77231d139e55cc671404f8fcb859c41b2a0add0b8c9471c12ae527105309745c11ae6b8f8b2c82692971f1f7d067e832343f1a0ccca1c7c7d243d664d0f0f9d822ec15760a8b0f4582e2c1056165b04ed85eec12f60b9b05ad85b6c12e66c8f39479ea3c16fa177d059e85b24ebb17a8f8b5a82064167a1ebd04be5ca3e3e921eb3056482cf412fa488f0bbe5b23e10021f4925879c23c13620bb126b3831743d66488f86059f43ae11f730f040087d243efa0d110f888861c115a170d060185b8c9ace16b505da859f412154b0fb48590c3ae61f2ced17f59d76416f9430fa6b39f43e2d6a0bb53687c7af412154d0f840087d242d6a1eb3044987c4c10c60ae336db915dc2fd20819060c82ed410ea440f364b8bc6c13620bb13e078376c17b61e8b06c58796c10f60973060583172f81f1f7d34858300c3f7608c30f458796c14b9440f8fbe87acc86ee6bf71676820ac1856320714769cbcc15161e8b34cb8356c11b6173b067e82cf4c3521fe2b5fbc20043e921f7d0b5887ac413620db10bcb82edc3eee16f704078383c161e090104fb87adc1b2a0add297b833f42cc64cf7053b8236cbfe654f33c668389415160a61057582cec2f767b0b0ff154bded32e336d0bdd82a2c1a361f1b2cab533de3efa1eb305418598c14ee0e2527bb82a2c2f7609731f6e9f47417e60bf70f3b97d5ca3f14f778fb587c6c1ab64d4b04e683334167a0d770530825f4a6ef5d170b3682fda86ef1eb304ed82f6c15160d8b06ad8236c10f671a8a2bbded64fcee09db05ed82a2c1b16081b046d821ecf1d17e77840087d243d666c7704b98fb7466da0a0b060585b8cf9d20d8b06d58256cb8ee) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8f06cab748615ba5ccace90f3485e1029e20d690d629d8581cd2186008232418820a4104488324415221f370b5b820dc2eae0a3704caba203324316b10bcb821dd53829e20c490c20043e920d11058887c45a182b7011953836342d7a08db1bae82db33c43b3c106caad884176e16f70b8cac1036c4387c10600823f42e32f2214e1087a6413320d9904578233c1c5e0acf069787f44aecdf22184d9826fc177e0c7f0f9f87c7c197e575f3b038284c89d20806ce10f508417de081f060f8387c2fdeb421bfaf833bba84308fd04d9aa2050842765764106108611fa09b306c982e4c16fe0aff056e9fe2b90434fe52e3eb808414fe089f4810c7f45e281e021b0f3880ec193e09d1347e8e89c2d461ee704f38e6247e720b7b0fbd82ccc59123d390b9382c1c15723d78c3e0c7df4654e16bd046d90ee415160c030f4d85e6c1b9a4d1cd9e0c7df43d6e0e4f052785e3c1a9e1e8f0b478323c3f1e09953faf87944b8fa4853042785cc4654e0d8d0b5e82d4411b643b905458300c3d36179b0f718fcb3538308010fa482625858258a706b087ac413620bb70b7b8203c1c1e0b0f06e49695c3cee0a77235c8eb3c132a0dcb2429838f4b8fa0a8b04fb947e416961e9b0bcd82fdc19a20dcd3dcb72b063efa08db056d82a2c1b1609db064d8ea041805c2c184c4b2304b4ae46b90fe587e3417160a9b0f66733061c22084f0fc78393c149e178f06a787a3c2d1e0c8f38fc826541af648532fb67a306654e0d8d2c7e72306ad8e59d905be96314abb1d0c1871e8798c7a7a177cd060c20043e9208fd5d40a36057882a2416220b91058c82db810f888295c17ae09370b9b832dc3eae0b570fcb826549fca48535320830dc3fa2f14105309c7e42fc20d7b047d87bec16f60cfb04fd8391c122e0a9705f38f794744e702706a187e347e7209030f6687de416a61f1b041c82ae43e660a8b066b8334c15d608090fb27c50611925c7d3e3e85cc43d520851045abb9041c8e6d3905bd8284cd035ee41860089b1c744e16a30f5182f9ce02609fb0b5c9d9e34c830d8d11337190610021f490f59826c417625a570f5b91ae41b961f8d05458596c2f765d5f2f2b82173448316d70fbb8363ddd021eb2de20c365558820a5705dbb6e035883fb816220b91041c22f84105eb85bddb701e44184ab821ddb701c441848885e5db701f841860085c656082db81049b85cdc196e1f57402082d5b60830c0104078383c161e1e77053ba0106d1fa30df2e3e8e89c2d461ea30f7382f9c16f609fb06fd82e1c1c8e16670f7d9f5f45bba7012fdc0c5b5c3eeedb818fbe87acd7b020b7d21dc8236c18060a8b0fc68216c2cb617bb050e825cc15a61f9cdec0c7acc4f361ebd049e825cc8f86177cc6c0c300411920e4104a085ac42f621fb105cb8243c3e1e167704bb831dc132ade81070885c641c921707064382dec2df61ee705a38e89c745a0ad91c7d77a063d6609b77740e5a04b42a098b2bf18362c9ab2087b14b665a063efa6363372b9356411864ad904156ea07c602b2810f9d82aec15160b8b0b6d9237be5030e1104db6ca063efa1eb368409d9c412e646e90bdd82c4c151608c3068d87c6c199a73d50f66632063f9e1edf051f82cfc2fbe0ddf0f77831bc163e0995040e879443fa250baf440c2074c5f5a8818bff8207ce8360b6ef840c2654afd609b6e840e0204151608db051d9995c16f980818fbe8276c12f60c030b719b43bde037d5f28fc6bc06100217810646831341999b701848882e5c14ae16d705eb824dc2e6e0cb70fab82d5c12ae1fd7061b826543fa27f5f24299d925260334e138fc78c063d664c7f668082c4c16c646e9071d87fcc3d160cdb05be734063d661f3b055d82a2c171617bb0b6d825cc3fe60b7cc280c20043e921f7d0f599197c19a66aff0540824441a220b110b8887c44172e0a570b6b82f5c126e1737065b838042e0216c96c00971fc2d6a1f7d0f59836ccf32ef401044987c4c15e609630fa18300c13b60ddb054587a2c14961f1b046d981ec1ad6173b05dd825f418320a1905da87b4c1b3a16bd0f6699bfc3fc5f4018fbe87cec11760cbb054587a2c1b1609db058d8326cd6add8018b5a87df43d660cfd3d7f87f5cb7fe0db306318224c15760b8b0b6d9a67cc39e17e9060c82864176a1f9706ca82b74a55e7baeadffc5ad43efa1eb3373f8224c3e260a830bf9825cc2f761fbb054587a2c14961f1b046d835ac2e760bbb0666827343da60d9d06c682df43fc60c19050c82ed4cdff1f85061c83782f5ff0a630b8692462d5ff08010fa485ad4f3be16b10f58826c41b620bb10bcb82edc3eee16f704078383c161e09010f8082b241b92653f0bf48306414320bb5043a87adc1b2a487f213f905fc5e360a630b8687cec11760cbb054587a2c1b16082b0475820ec13760e4b064d827341bc22bef29cb9f81c18b20a5305c1505fedcfe0893220787c4adcff1eb30f9d822ec15760a8b0f4582e2c2f760b5b0b6d825cc3fe60b3d04be509fe3efa1eb32e3fd31fca8fe1f12a63fc7df4e6ae1eb2aa3fc7cec151609db0bdd8300c15a60972a43fc7df43d660db3240f9ecfc3e7608bb065d82aec15161e8b06c582e2c15d61e9b04ed836ec1a96166b047582c6c17360e4b06d585b6c957e0e3d0f318991ce23e1f93056e9801c18062907056185b0c3d9a096505308378416ee174905a487ee4e14a3f4d05b89481a957f1f7d0bc891cfc19fa0c630f698259415ba773f053b83894d17e0a61070897cfc10ed68bfbba5821dcbe7e08791543835dc3ea63e26af9fc7df4139a0d8306bc5dcfe3efa0e05062c9d13a8e7f6b570fbe5ecfe3efa1eb3044987c4c3cc60af3063187d0c13ee0c0304ed82a2c11b671ef04be594fe3efa1eb3321f8224c3e267b590bf987d0c9c7e0c6304b18300c48b2607aa71fc7acc12e6087b06c582f6cd8ed7a3f8fbe87accb87e09733b3885eec15060a8b0f8d82732b87f1eb305799207c18c647ef0bbe590fe2d6a1eb30f9d822ec19760abb054587a2c1b16) (ReplayFast.packedGroup 6 0xc1d1b4b198d7b03a31f490f598215418aa0c3f049f87b242f921fb3053985bbc10de0a252ece79b462d6a1f7d044987c4c5e360c630541ba34585a2635f0b6e8303c3e5ec8d1058a95f1dc5a30815050a9bc5b85a316b5047b85f3c3fbe0c3f049f8277c2ddec8d12be3925f4142a098f06458367c2e320a8b07129745c3e3608db370382f7bd1a31ed7069b98d7b91a31f490f59bdd44c6be0855062a830fc127e1ec90be4829cc10de09252ece8322d5ea30a8b06ad8236cfd51f7518b7f837fc40c20d6f046d82a2c1916e450c3a8c7d242d6a1f7d0f59828cdf0a216dd0f6e827741bba0bdd071b834dc3fee0c0f0f97820fc3d7e16ff06ff827243f9217b30639825f411b60cdb056d85b6c15161e8b06c582e2c19160b4b041585e6c2cb609db059d838ec2f960c9b055dbb1443d8a09c506e282f142f8a1675054f888041ade0995242993f95a4a20cfd5d28829852042177f06c694ba4e946085cdd28c20043efa1ecd04e682a0c111a0b130bc085e343fc5d2518fbe8300c9a3a177f4810829841c221ecd06278230cbd05ec518fbe9b3243e260d6f04cab91443d9a78cd12f07914614c25a153a9a8313b08a30add3ba57e1463e9216b50f59a7f84172a17950fca8215418aa0ad70f6b85ddc11ee17cf056f87f7c187e093f0f6485f243f660a736d48837e41b8a9a9104c7a764410deb3910f3a8306c1c36091b0f4582e2c3f160b5b055d87b6c5e827ea8d9c8c5ad42fd20a192eab78e463efa166304498f52419760d8306c593b133b231f7d31deb3844ef7a17e93b4baea4413be9991354b87df558221f1304618330da4221eccccc8c7df414c20ae105b08c9fc42da168b043c831643d1621791aa68300c2dd60d1f0f8987d0c1aca3ef9057187b8c3cbe0bdf059a8d844100e0b7b0ba38271c3df20ac4dd48d6a645e81da91fe4885bbb352316b5060c879d410360a1b05458362c191617cb064d968541492655706247f2462d6a1f7d047e87a75b222098f060c95f1d58c256c7580885df416fa086f05ef82af4144a099524299059c14c271f90bf0835ec2ef608fb0f7d82dec3ef60cfb04fd8201c1c8e091705538319c1c2e0da7054b82f9c7bca3a274288827141a3e51f90fe88277c2f9aed1151888300c1a86090307268fce416a61eed0fbc87ccc14262fa2d188c276c3fb60a8b0fc58372c3e36178b22ab7b4463efa0cfd0b868298c139a1f1b064d82a2c1b160b3b065d9595b0a2316b5256397f243ce9d9118b5a82625b02217e9050c859d4baae086f4a08a70459c22be117f089c06413bdfe11ad4c8bc6b7c231f7d7e088300cb532b6110f89738463fb664570fc593ef36c231f7d0fc68330da4221ecd066682b8464fe0c8b347482a2c159608ab0f5d859c4447e0c530552748463e36169b054587e2c191617ab3b737f04616c68c1156088224b38230a3b31ab824eb58231f3b36b4905a318231f7d0601943b4a5e609daca08c7dac11d60a8b0f458322c1356089b36ab760462d6ab011071285c649aae086f05e298ef3602316b50be2879d410360a1b05458362c191609db064d976f33fc316b50fbea14043d8a09c506e282f142f8a167506da87ed5d7420cfd76f085b5c13ae1f77067b87f3c3dbe0a3f059f87bbc18de0b1f04ca9729d09c2dce106c78377c2fbe171977807b787b3c20957043b859bc1aae0b6f063b85d3cb94e84e10547b73841b2af7216e9076787aec2098906caaa3843d3a0e110b8ca0785f5c216b105cba1385b9c257eac0f0c300411fa0a0d048682f5c2dee0def0f8fa1385b9c21f3f065fbc884103a76070f2887d8cd355fae1840087d256ec282e1048887c44126e1737065b87d5c16ae8921186fa990520420c36c170e1385b9c2cd214e1077386100232a706c685af5d1829561046d82234151623990f4d85e6c1a422610c270c5c3414c63deb4ab0bfd850ac2177cd470c300411fa1e9904cc836643cae1fb704578233c159e0e11312b7fd8611b60cdb1c8d82a2c3d16093d0f4d82e6c179a172cdbb0c5e5d6081d761f5b0b6d85f6c25ca70bc7826dd16c1fb6185cb82f5d16c1db618b5885bdd16c1eb61852b82edcb94e0c8ec5b0ea9842e1a0a637cb087e5c1c9e0a4f06a787a3c2d1e1eb7042b8265490a64fe54ab08213d20420a612cc3827332ac332a706c682b6c68b20cccc2b0c38f46e35f961840087d2558c288614730824441a221f11049b85cdc3eae0b57061b822b4132a485327f287f441736f1410f4582984113609ccc730c20043e925ca70f58826c415925a571d678e46c2f960e3d06c58dc6c19762f6ad530c265560c288615630adc04b94e179704078383c3cee0a7704fb82fdc90a651f94980a168358c308010fa48ca9c1b1a16bd046d82b6c15160d8b064585e6c13b617cb064d9695cede60b110f8882db310c30cb705879729b60c308c907278293c1a9e1e8f0b478215c3f1e485327f2b3e8414c2e8c1666073e86b8fa203b7bd0f5e8417a26468ebd0c3004119209d105e887aa5b7420cd91fdcbb903b743401b69d09f073d7431eb35060836cc3ee6e9a14490b7683a7430b4506a285de41a8e6d39067d87c2c3e4e7068eed0eb68585421f7743e06b687cb42f5a10637b0a83eb430e11615087ddd5a420d8ef2d0f0a8413ae0cf746406168773420c1f5a106e68611fa09b33b2b971f3d34308010fa487df41c7a3b6b0f3185df411b60cdb056d82a2c3d160d8b064582dac15d609db06a5832ac11d60b9b04dd879ec19360c0310c3827cc11861ee30fa18330c3d9a0ccd1d9687c342ca60b9105648801c2f020d25059087d93854308010fa487df43d3a89217f90838f476d61e630bbe8236c19b60adb656082a2c3d160d8b06458216c13b60d4b064d8300c3f1a1ee30fa183334765a1f0d05c882b24143a178105909757bfe438b210530ba3058582f7217940b33041c220856fb90c59bc1aae0c770ba7879bc151e4c970bd7825bccdf21e510b8c87f44103a791d06bd62c87324287c15690a74842cde0d5705b7831dc2e9e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8130fd687de41a62382d061187ef42dd9dc498464826cc3ca251f93b2485f443d521f3d06ea825a41bea63e9058e8342c3e65f8498b5a83054edf1d84984aea61277fe20e23069187c8c579e09db06ed82f6c15161e8b06c582b2c1b960a6b068d87c6c1ab608db0f2d82eec1456087b73846de272f1217ed474465e261c4617ed069187c8c579e09db06ed82f6c15161e8b06c582b2c1b960a6b068d87c6c1ab608db0f2d82eec1456087b06aeb9c23bb130e4706a382dec19f60d7b0b438281dcb11b589847e8240c3fb24384f2c4cffb4bc0da5898fa487acc172a17950fca8215418aa1ed70bbb8373c2f9e0cdf061f838fc127e1ec90be487ecc14e6be88ff44c5d75f111be89d244824942fda09957b448388d1d130d5d5ff87da262d6aa6890bf483064baae098ed344c5ad41ababff115e78276c1516081b0f3abbc24a40a71f9060a838541af608fb0f2f8367c16f60cfb051385c9c122e0987054b8ffb47bca8c898fa99e2543e660af10f6a94db41be9a4898b5a828643fdab888fc44c328d7fe1b88986aeaffc4579e0d2304ed8376c3fb60a8b0f4587e2c3e960d5b046d87cec2e76178b0bbe8ca9c99aa7d84f784c5ad4832e41670f2f85fa42e321e75060a8263bce131f490b5aa54243fd20819060ca1425aa12fd09059485ac42f2e0bb70fbb8203c1c1e0b0f0f5b826541c225534fe84c2444172e0a570b6b824dc2e6e0cb7166387e5ce7f25534ea84e94243e9195098bbeb642416f9a50985eb85bdc165185098fa48255c10ee0b28ec84c20043e9216b50f599609da4120a810488834442e220b97052b85b5c17ae09370b9b832dc1c0216c904ab87f5c191a0b3d04ca82494d33e0af3050282d5c654e0c37040e98ce414c273f9056682e743f120c49070a879c3a4131f49510482b24d54da209840087d243d660b3d06d99aa9c2d621eb104d882ec42f2e0bb70fbb85bdc101e0e0f0587821dc132ae8092a9a82b7414c250c4f404c5ad43d6e5a57060a87e243da60b4d052e640261aae08570b8c824941c2256eb1a806ffc610021f490b5aa1d442fca0c75053a826d42f6ad371048883444162217110714824a4172e0a570b6b82f5c126e1737065b838042e0216c90f599359c3faea6f10530ba305ebe2f4f165608224c3e26177d0579a41c3ebe31f7d0f59833f4f19ae39105be82d5c3d7a89f1044982a0c18c609cd04b99f0c43e3589f18b5a87cec15160aab04b5838953de209575b809cfe43f0a0c15045c67bc62d6a0d15040a828543f2e0cd7046b99be415ba17192acb69bc62d6ab4f104ab83454142a1f97046ba33c5f9e20893045d82aec3d160b8b0b3585b6c140a32a7567882d5bf9e31f7d0b3182a0c16ae95615678c30dc2e32d670c678ea3c5e9e3e4f10fbe6d3c63efaa0f15478b93c63e7608bb065d82a2c3d160d8b04ed82c6c193651ced478c224c3e261eb3613882bcc2efa0adb1a2c91fbb41e31f7d47b88224c2cc60a8305aba5584144a5c7d3b5d830db1ee308bb055d87a2c1716166b05ad85b6c2efa32a7059e830dc18c60925050292954a4fa63a505ab8e89c9ff5d371840087d242d6ac0710b5887ac413620bb10614828a42f2e0bb70fbb85bdc101e0e0f05878240542e21eb7068a830541c2a087705bb835dd22e20a6104929359c13ee4f5f37e582fdb22e3847134bd87e2342e316b5713887ee4102a0a1505bb835dc3d3a96714238829842e3208f1204b759c61c4a5d16cb38c32ec15760d8b05c58326c2db6177d051e82b743ea608f12f288c39c812e0a6104e682c34c4d9e271843b8384504e1c271a1bb94bdb04e316b52a9a82b74744e20a70f738379c16f60cfb0b838261c61ce3c5f366a835dc3fca0b76c238c7df43d6608930f899ed6560e29071067e9e3347e367a3ed838c7acc1b665c3ec838c7df4819a715f22ec701c63e921eb36a18a9ec413ba0ddd10309e1f411b616db054582e2c2cb60abb30ce87c4b4f631f490fbe87acd76620a61415882e5410aa0c550f6b823dc2f9e0adf0fef830fc127e1ec90be487ecc14e6c1b104c7be6c492fa1ee1064585e2df5620a8b0fc587cec3fb60893060187e34603df9b18fbe821bd85624cd5064585e2c15161f8b0f9d87f6c11260c030fc68c07ddd61c1b18b5a83454182a57270f2f824954561eeb184c7beac499aa1f61064585e2c15161f8b068d87c6c3e761fdb3ef77eac78562086f24be82b8418f20c8b05458252c14d60a3b0f9d85e446e220892d158db6f4832dc2b18b8c9755b05631f7d0f59a974451da335d194e933542efa0b7d2303a22c411261f133dac82bcc18164d5904619c57c12e60ccd0bdd82a2c1a3673d4c458c7d243efa1f3b045d832ec15161e8b06c582d2c3f56096b04ed9a58c2cd60b1b064d8300ce7aaaf01066687b0c90ae08c30b7c8391419d26606dd98dfa757462f33131af9982c2efa7fd905be7ccc63e921eb305ca831543dae08f70be782b7c3fbe0c3f049f87b243f6616ef043782895806208930f89b48c5f2620a8b0f8d8236c6f7df931840085ad43efa0c8b042d8596c13b60c0310288230c3e8609e305ef87b341a3ecac1044d85df43d160d2d05968212c19560a1d220f9214c9fca902129028385417121ff106ac8bd7374631f490f59918e418aa1ec90fd9b00c43e262f416918c7df578620a8b0f8d87b341186559d06016f0c63efa09db06018230c3d9a089b656087a2d4062177cea18c7df419faffd13c66881842efa0b7d0fa487df43d667fd90f6487ecd80620893178d82a0c139a717d044d680c616b60b3ce018c7cecb77a0cbaffe8c7acc14c2e7d105ca820fd2fa2635f3dac9982c7bd63f1b114d65f462cc674f2f3e8c7d243d66d5d10b318224c3e760abb054582e2c191616db24be881856ba26939042a831543dae08f70be787f7c187e093f0f6485f243f660a73043782494bb39b5d1856f9a4e3aba3c5d1056f87afd4ba36a0731af71747cda21f3b055d82a2c17160c8b0b6d925f440c2177d05beb07443dae08f70be787f7d03a1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16750fcb85e3c111e098f06278323d74d1bb19d30c83575fa32e319730c82a3c14de0b4f043b8255c10dedba8f18cc7c6414ae17cf0617a9fa3fa3316b505e2ad4643e320a5705db85f3c185eee4906476d46610021f7d7f34b046417ea17f50ffa82034181a080306eb85f5c15ee1ef7066f85afc3f7e0b01064085bf41bfad5a8e08cc20043efafe6969d48226419320a99062b8595c1b6e17b706e7820bc2e5e84a8f30cc7ee57431a619859782afcc80aa66906276e8663e9216b50f59bf9a4124a0d5d620c85e5415ae1ed70bbb823dc1b9e0cdf056f87f7c127e098f5f24a96257fe21e8504ca8371418ea40f30b77b67a490a63d64e20cc20042d6afe695bf485a043d02091105cb82f5c126e0cb75ff8b16a4132a0e2304e2837143f6a0c750fab82d5c9fca485347f482985b3d18fe9ff3491ce5e551b7e9ff34af2a54fd20bf555f469fa62d6abff162d48348c3e460c754ad491ae43d6dabe98beb82bdc3dee16bf0fdfb96a3a7d317ed7af4b67a43e320a5705db85f3c185e1f2f04d785d3d2b520e110fae8323bebd30b950b6b87ddc179e16df041f834fc18de95a907088c2ebb3d3b1690bf0830441c22d6e968f4821fc17fedae8e8f4f7ba417ea0bd70b7b820bc15be1ebf717485e3bbdd3dae90b6e824dc101e172f0fef85afdc5d20a4eeb74c24442f2e16570f6b85f5c1a6e0ab771748215bb5d3ed69517485ac4172e17b7047b87bdc181e170f04dbb8ba63eba95a8d174c300416820d7b047d87bec16f60cfb04fd8201c1c8e08c70b938261c152e0be71ff6a95a412bac5690fbe87acd11d217fd0b4987a4c116ed968c474c7d243d66fe69051982654744e3de57db4821541b9e0cdf0fd98347c2ddebff126be8af3c3e460d9f04ed82a2c11561f6b0f5d8314cff79fb698400a8da42d021e815ff88af3c1a461f2304ed82a2c11b60b7d4490947cb46d308017f34af2a5cb520d812d2b97d157fe1ed698649832dc161e1eaf049f87efc1bfe0d4f0faea6ea34ad3fe693a82715a6165e0abf04ff990157fe1d96986878253c133e0a1f3e938819ca3f20cfed8b4c29bc169e087704ab835bc3ede086f4b347f9a62e6e0e0f0657830fc1b7e16ff0fff85fb42d6a94690b3aa59a61aba95a8f334dc42c45f5a6698faeaffc38cd30d5d0bf6a4ea574d308010b5a87df43fd208194a3485fd43fea080d060685f5c15ee1ef70b6f85afc1b7e1fbf0580832042dfa0dfd1a0082a2c3e36d6a906ae8333328d3a4697234c3575a751a4698519ade2388d316b505fa85bdd2f5217e9053a8b3b410560a2b049582a2c1b161f8b0f5587cec17b60a7b5fd4835758b51bfa9e0a48bcb4d92e1f1304499042c7dba0ae331f982984aebd97a986aeb1ea3cf530aa335fd925f38f53bff170a4b16a3f753174f055190f9bb753407d5ff866ea7975263630689affc397530d4f04db8393c149ee5a8e9d4c2a8d7fe193a9840085ad43efae5a94ad485fd43fea080d060682c04190216fd06fe829bc178ad5a9f0d487acb2b5365055ff8796a63f7296a942d4716a78c929848c2d4c28cc10021f7d0f59ade242fea1ff504068303416020c810b7e837f5c353d6a935b187c6c19360a8b06c585eec15b60cbb05be85df411261f1306058d773ad530e23286365aa62d6a1ec504e28371418ea09954954bf2a413de171f5554d3f9490a68aa9ae3ebcaa72042d3c97bd08232325530a617e5498814c6c60d1331537f2a6ca0a8750de54c20043efa0b810f8c8226419320a990b2b836dc2f6e0bcf041785cbc195e84a98f578340411021efd05fe83575ae920b4f6be4829842d6a09957e9487b14138a0dc5063a8333c3e9e75f938fc9214c9fca0d7b0bbd823ec15f61efb05bd87dec19f616fb04fd8391c118e1727059382a5c184e0be71ef28e89c9afa0b253b7c96764139e09f1059a96563fa531f490b5a82494e3724287349cab8a53c52088f31b1b132441ba914905be97ae4b85a58c50f5e82a2c11260b2923248346cde8a0c2b064687a2c159a174b06b585cec97860ad10ff1826d43f099e299a8382b74414dae2984d487d24ebf217e106089c7e5f0926363308e835ec2ef608fb04e782b8c12320b7b0fbd833ec2e6a08070b938365c152e3de506fa825556852177d106ea45243f52092f0517820142fa276490fa76d0a63d6609b3046d8336c15b60a8b0f458362c1696082b04b582bac3d36179b042d8596c167617bb04bd8352c1a5608eb058d82e6c1c7617cb064d97dcc157a0c0b04b987dcdfc921772ebe4c26558f92ddc93a9a8223b8f9308c90b5a87b14138a0dc5066787d3cb8fa4fe52429a4085ef42d3c98709831f419621731101d82144183a3fbb7720777263d6671b921439a4e4186209256164aeb2411b60cdb056d82a2c3d160d8b05a5820ac12d60aeb0f4d85e6c10b6165b059d85eec12f60d4b0695823ac16360b9b071d85f2c19365f730f5e85af412e6092f05e697ce43e9e5c7d27f29214ced7672476860828bb75931f49195385df52292092f043487ea4145e0805040e98e943e9e3a27319c70b263d66c4c9195382df42efa91492e16824bc4f361ef305178224c180a081d071198ce43e9dc4c98fa48236c19b60adb054587a2c1b160b4b0415825ac15d61e9b0bcd8216c2cb60b3b0bdd825ec1a960d2b047582c6c17360e3b0be58326c165209bd2fb975d262d6a0bc50bf685ad4af8e088f68a485f942f6a0815050a8273c2d9e0aa328be9adb56c920a610b8c9c6e4d27208937aa4953cc199e0c25056e9e9e4d4363de542a47d5263e920b7d0bbe970b57b0256bb0fd4820130a931eb304d98236ca9e60a8b066785eec166a097306fa82fcca629d1498551a852322930b5d219378526e6ce2f2cd0a4dadb414f1c1498515977cc51d9fe4985e985c2b7c9316b57324827141a3dee49bb53957eb5c931ec90be487ecc14e6c2b0db24d24e54c9209631ea47992615bea588d324dc7ec3e9dc6498bf6bfa230c9308fd04d98384c3ea60953048e82d4c1a3a177304818338c3fb2) (ReplayFast.packedGroup 6 0xded10336cbe7fcd20d95056e9dcd3c5f316b57f3487b14138a0dc505e2859d43f6a0c7504cf8287c3edee79904caaaaa3a9f3a4f90bf6bdc65f971a4f984c4afde42d620b970bdb823dc3dee0c0f0f87a1de42fdaba6906cab03e541f21fb97acc683e7eef20c76e07cc29841c227bc3063b6fde614660d955bbc87abc127e1fbf06ffb1de3eef3867962d46dde776f216dd0b9787f7c2d7ec779dcdca1de62d6a16756cac6ede62d6afe6972bc85fb5a6f21ec50b3ab65659af20d6ee9bcff9a586f20b4f3afc9d4d386f38d7956bc821dc12ae086f06b7ae9a5ad31ad79ff34a3f639af30e114228635e7fcd20dd7057b8337c157ec668f2bcc5ad43efa0bc5673c829d41546897904018375c19be0abf51ac625e610021f7d6f3ca79e411320c99062b836dc1b9e0a793ab48b3b3bcf30b2f4f3cc5fb41aba8750d73cc2075f4f1ce798b5ab36641c6e0b2f055fab0e42fda09b50bdab8b430cf3095d44cc7e9e62d6afe690416b66e42fca0a7504da85ed568f20e370ffb82cbc157e09ff06ff85fb440c25b85046db4dc41516095d0645925f4a38e0d6eda3cfa1e415ae0dcf066f838fdf97209890b8cb28e42fda0d5d608c7a1e610021f7d7f34a3ee42fea1ff504068303410060dd7057b85efc3f7e0b01064085bf41bfa17ed06aeb56a31f73080163dc85a04116e0a337e5c82625ac71c7b9fddcbe8e57371fbb98fbe87acdfcd20c930b498264d677209890b8cb04e3677316b57f348253c1a2a0c15070a87dbc11be0a5f04929dc8c744e765538fc835ec11f60b7b067d82e1c130e3fed0fa99e2542ca29d98dcdcc28cd7971d9b9d41c828cd327282b9057a85bd47fda168704c382dec19f60e47047d8379dbd7208b77e5c77ae62d6a1f7d0f59bf9a42fdafcb93da685ff41926169304c98343c129e0e2320139c7e4a0ba4fe5253e9fd7c11f208df050f8297c133e08390fea83594689a5606c15cf72e5f97317ed5d8c6f2e7db32b788ee5cc7df43d66fe690bfe8324c2d261e9304c9859cc3ce608b7068782ecc129e47c70bf687d74804e0e2304ca82494ee467a3505309c7e42fc20c113462835ec2ef608fb057d82dec3ef60cfb0b7d8201c1a0e0b8705238391c2e4e0ba704738305c122e0b0706238319c130e0a970fb38f794119216b504d9bf9a5b89208dd43248287c1c3a1f333b0abe4e413521f550f5485f448aca08df05e99e2542ee6b5890f7885cf4151a0a9cfc9cc7d241652af510415664e63efa1eb37f34826242e320d954f1c8324c2d260993045bb04e68f8e0e23055187dbcbff24634cf1cc20043e92a6390b4087a041c5209296b1cc5fb51b32d8495f6c698e75872cd995d1cbe8e62fdaa998dd1cff9a59472b789057b87efd8cd1ca398fa487acdfcd217950fca8215418aa1777066f824fc3d9217c90fd9829ccbaae086ed61cc7d243d661edd04ee87fdc165e0abf06ff85fb41afa64053664affc41ade095d0708a2663507316b57f3485fa43fd20819060c82ed410eaf7d9059782afc13fe0dff0627836542fdae46906b7a3f661c227534fbecc7d243d66b3d9042a8315415ae177706e78337c1c7e093f0fd9829cc131efe6959c8bb66410ddb3d98fbe87acdfcd2a1d904aea47642ffa1ffd064982a4c132608b706878df0410560a2b05458362c3ed6098b146385fb4b4fa1f6f2ffc82494ee463a27293eb762419f24a7d0bcc8329414bd91d9856e85fb5ee31a1d9f36c828cd1db2a4d95f6cff9a4196e095704929dc8c744ec0d8c76cc20052db216810f40bb6632db30aa35fac79b663efa1eb30bfe87ff419260a9304c9822dc1a1e094f1be0820ac14560a8b06c587aac3ed61f1b04c5836542fdaecd9055183574daadecd9ff3487dbcbff209253b919c42c744e17493ebc9b58349b308010fa487df546b20899064c836dc111e0b2906ca820ac1516094b0f55829ad76b20aa3053c70367fcd20cb7300387e5b7eb3080177ac8260546b1ef598fa487df41652082b05458252c3d560a6b63ac8200d46b1c759f9ac8931d6f12bb59ff3487abccb720b4f3afc87d3c124a6fdaf9acc20043efaa359044c8326414f1a3598bf6ae9a386b316b505fa82f5c2dee082f056f87afc10fef5590b3aab663eab3d9590bf6a5ea3aab31f19052b8795c2f9e0c2f0457beea43f72a468ecacc5ad43d8a09c506e282f142f8a0db50fda831d5fcb2174f0bf6aec643d2aa8e0ff2cc300574b209410b5882e5c2f6e08f70f7b87c3c18ee17ed5d8ca56a413121e95070882575e131ba598fa487acdfcd2d459042a8315415ae1ed70bbb8373c19be0adf0fef824fc3d9217c90fd9829cc10de16ef0bf68265490a6bb1904c49755ba8b3e4590bf6afc63c8b3845906eb85fb54131845986008232540b20a41048885aa42f2e16b77f3485fb5763295a904c4825752011a059cbcc82f5c126e0cb704ab87d5c16ae09957f3485fb5cc324fe524298384515519799d3ccb9e6614c2d3e8d3ccf6e64132a24c7043b85fb5c131db99f5cc82c3dad31eb99e5cc85bddad31cb99d9cc8203dfb320b6ed9ccff9a5ad320877053b9214d608217ed730c7f6673d32095d0bf6a56a33b331f3d2a8e7b6662fdae468d6ccc5fb588d1cd998bf6a36661abab518faccc5ad42d620b970bdb823dc3dee0c7705e285fb4a2fab5190466b9ea4a7cda999862b8373d79518999846487ee53d3216b1045482e5c2f6e08f7060785fb5c1320925784c67a672d320b950b6b87ddc179e16df041fb5a662fda9668cb4ce8a641c4617ed5d4c82cbc157e8e88dd4cc7d243d66fe690618aec641312f4990400afc65c5321e81474478a6741328e88d14cc30c5fcd217ed5d8c82625d93216dd3b9a7b2663e921eb37f34ae265e93317950fca8215418aa0ad70bbb8373c19be1fdf57246e2677e32e89906ebbfc63d1338899049b8203d2cd18899ff349dcd3e13308c97f34832a5ccd20c76f04cf8ba541330bf5061785b7dfe330d5d6f8c6fc6618aebca8ef8cff9a42fae0af70f7b85afc3f7e93a8fb8cc5ad41832))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17d7069b82add8ef19405e1ac87df43d66d4f90bfe87ff4192616930f49859cc3ce608b7068785c3c17fee2f9061885ad537f20c19053a8b3b4129e082b051582a2c1b16098b53fc8298515f25ff90bf683574bf79a7f986ca85fb41abafe692d3e9d4d43edd9bf9f97c833fd5cf20d7f05f69ed341c46a1f951fcacbe4129da3f9a01385ad411fa09b37f3482494132a1f5d3e93830541c2a08df052f9559ca0ba4b9d0fa98ffb41c8e094706a39eb1416f61f7b067d82f4c3fa609330f738225c1c4e1f272cae687e715f216b57f34b2be43ede092504ca9c7e43eba0d7b047d82dec19f67d27051385c9c122e0987054b830541c2a3fed1ef28237d19120a5ee57cc7ee4804d8af9855197fe3e5f3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfa050b3ab5a63f40bbc0505ca85b5c3eee0bcf0b6f820fc1a7ed6995e0282e542dae0bcf0fe787b7c107e0d3f51ac6f017580a1f2f04d7a1de5aab1ac05ca028595c3dae) (ReplayFast.packedGroup 0 0x2d6abc0505ca85b5c3eee0bcf0b6f820fc1a7e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 36 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 36 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 63, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 36 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 124)) (b36 : f 36 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [73, 84, 87, 97, 106, 113, 128, 145, 193, 200, 213, 249] := by
    by_contra hno
    have : (neg 36 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 73 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h73, h84, h87, h97, h106, h113, h128, h145, h193, h200, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b36 b42 b43 b48 b53 b56 b64 b72 b96 b100 b106 b124
