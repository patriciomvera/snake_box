import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (leaf 2348900355))) (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 9866109059) (leaf 13087334531))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 81923079708803)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))))) (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)) (.fork (leaf 83022725570691) (leaf 109411004637315))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030)) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))))) (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42333143965709) (leaf 80999653353768227677749252)) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 112709673787525) (.fork (leaf 112710479126669) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 25840603750407)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))))) (.fork (.fork (.fork (.fork (leaf 81605370723245044590043146) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))))) (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 100615582834823) (leaf 122713866609000723063652486))) (.fork (.fork (leaf 122713866717087114120544390) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 154)))))) (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (.fork (leaf 6107144219) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 1351717)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414894044026257412) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 56628003266567) (leaf 56628540137479)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (.fork (leaf 127004935774343) (leaf 127550160291364786691915910)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 128759233702948603344208010) (leaf 61026049777679))) (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565646)) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751733905)))))) (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 33538661834773) (leaf 29140480991253))) (.fork (.fork (leaf 64324987412517) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 134702859460773) (leaf 134702322458773)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680279) (leaf 65424633258007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 94300641405253634983526424) (leaf 106115288719541)) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138589) (leaf 139101174472885)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 4362592317))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921)))))) (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (leaf 4362477601))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 55530505150469))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 136617030286623793684693124)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127007083520135) (.fork (leaf 1646665) (leaf 57729259970569)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 1679437))))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59929625468997) (leaf 59929625468941))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708))) (.fork (.fork (leaf 1695823) (leaf 61029271330891)) (.fork (leaf 61028197556239) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 122609439695047)))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 131406606491851) (.fork (leaf 139639713815582235803828366) (leaf 1712209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 114912724066449) (.fork (leaf 1744981) (leaf 51132995624981))))) (.fork (.fork (.fork (leaf 46734814781461) (leaf 51132995510293)) (.fork (leaf 64327672045589) (leaf 64327135043605))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510599237781)) (.fork (leaf 1761367) (leaf 52232641470535))) (.fork (.fork (leaf 65427317907539) (leaf 52232641470487)) (.fork (leaf 65426781003847) (.fork (leaf 65427317907527) (leaf 52232641372183))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 136903762026697) (leaf 136903761928345)) (.fork (leaf 142661511833270045606740120) (.fork (leaf 142662397308512430458568856) (leaf 1794139)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))) (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))))) (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))) (.fork (.fork (leaf 1843297) (leaf 53332690051153)) (.fork (leaf 53332690051105) (.fork (leaf 53332555735073) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (leaf 7718330435))) (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 16309330147) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 16309313731)) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))))) (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (leaf 64328209031205))) (.fork (.fork (leaf 55531981545509) (leaf 134705544192165)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 128108608643239) (leaf 135805190037703))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 1908841)) (.fork (leaf 66528037642343) (leaf 62129454243913))) (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 1941613)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 68727060930637) (leaf 110016824868412175078228012)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 62129856913489) (leaf 62129856913457))) (.fork (.fork (leaf 62129722695761) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025714356761367576756)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (.fork (leaf 66528440279127) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (leaf 8523833403)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16980599027)) (.fork (leaf 17114816755) (leaf 16846315739))) (.fork (.fork (leaf 16846315707) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (.fork (leaf 140204578889919) (leaf 154147487882384119948886206)) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4309257) (leaf 4227341))) (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4210959) (.fork (leaf 4292879) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4227349) (leaf 4243733))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4210991) (leaf 4260143))) (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (leaf 4276537))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4292927)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227413)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4211031)) (.fork (leaf 4260183) (leaf 4227425))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499))) (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (leaf 4260207))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (leaf 4325757))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4530727))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4440469))) (.fork (.fork (leaf 4407703) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4424101)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (leaf 4424105))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4407727)) (.fork (leaf 4456879) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4424129) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4440517)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4440557) (leaf 4407791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4456951)) (.fork (leaf 4424185) (leaf 4473337))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4407807)) (.fork (leaf 4456959) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (leaf 11274616843))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13825064971)) (.fork (leaf 745483) (leaf 1794059))) (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))))) (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 9664159760) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 136349106503696) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 11274616851)) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (.fork (leaf 11543928876) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 548883) (leaf 1597459))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))))) (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (leaf 745491))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (leaf 15771828248))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11543085091)))))) (.fork (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 12080021539) (leaf 12214255651))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13690830883)) (.fork (leaf 13825064995) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1925155)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (leaf 11275034664))) (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))))) (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 113261241024556) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 98967723868206) (.fork (leaf 11677491246) (leaf 109962840309806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 12080341044)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 12214558774)) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (leaf 13825065019))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13825065027) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 942147) (leaf 1990723))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 13422518344)) (.fork (leaf 14698479688) (leaf 15772221512))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 13690953804)))))) (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (leaf 13825171534))) (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1925339) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7b403c801cd80f6c0f772400923d50a180553238031d418aa8077503fd11a2c3f4d210d167e05a002d0816880b46488a246e1239891d048e543ba123883c541da490f61d52908e1d6291c2848003af2134e46bd237491ae84d324330e9ea439874d839681d0c0e56874163500740a44d8e62d10de48bd244eb22d5149c48cb43b601d551f6ec6a00fb948c743af24e8087221d8a91800e9e61c88e0f891428532029a1ebaa451122858723219a0eec07de03aca1ff50f14c8a2052f90e443d652275915a876c03c2a1d551f6e87dc452fc639a3201229d13dc489c61c881d7a43352285274048a2075b92230757422ba43241d410f5487a943b146a083be47a19c304300864f122200eaa0eb703a703a790eb20eae64479223113dc052e870d0a4e053790e35053c3dd868b61d420ec00f378f7907642432321ec90fcc880635021f781fef21f20fec07dc90f907f107db90b7243c41f500fa6c6a00fa548694437921b490e6487190cd0edf635a0771a437921a83d4d1ad090d41eaa0ee8078a43d6214ba1a350c210ee848610f15078863500f0f83f503f3d8d401fa20cb2c2dc218421eb10a5c42ab11e88ab387056a3cd067b81a140d3006ae0358836f8866e887f023110cc0574484ba424602e787ae0135f771f0b7f03ba81fcd8d403f7e83684554078f9208d9066874203b981dd40fba07fa03f4a41f50f12c2dc0362b02dc3d5d20c5097108d69008482e43e6c81da11aa3b3c1f5c078343e830b700f4aa6714297019e00d60563e9038c0c84437920690f9a07dd2120078583ac01d5211ace62d193c480424099202d0eb0c25181910f7603a401cad1cbc8e7e60642f9e808841cce90108fae21550754a402b0c1d0ef31c4e84803a7a0ed207752120075e8200a257d094a47c6424001214090c04bd039681d800ed2076c03ba83bd88e0047ed03a7213500b46438e81850f76026c11f59167e05a102d101dc11dbc84561cc5a14e00b7a04ac437aa37bd0df08dce037581bb41c6e0726038a01c9552bd022c8f8e077c429c11f308f9c0ede6158be8d82de90aa61c8421bc08ac0455076f290703b14327a12b51dac7316886f23dea14300a1a055302a89061e3a843c7e3db416800b4205a303cd21e658d683a7e8f528e7703e681f740fbc47aa42d0016840b4607dc47dbb1ad03aad022e0f9d1e6c0ff807d803fe83bdc0e9647a12045bf9582d0016840b460fee43f931ad03ae51e1d08f04501022b011546ee0349e1a500d1cc731407a86320018208f108b3f02d0016840fd0c6391f9f408b546b478563b68758a3bca16880b462bf049cc071390ea8074d039581d648c8037d2871b476e03aa01d340e56075923200dd8181160af6045790e34b0dc1352064413500b4703220cb48c9e029c11d510cc6074803bc83cf81f5c07e303fd11c008eae847823ac216800b4207f6635a07f1a045bfcb875ba13500b46ff2e8e064750078f91c323a7414340eb11c028e8e473f43ac213500b4640c84437c25183aab1b9909a805a320642111010de42c10fb50f762390216840b4405a315f821d500e9a072b02de90b05242a93980e2721ba50dd8a193037501bb40ea48e4f038f014ac2212104821c32f994239e8753434a29a15dec51c5d0970072b426a1032110de42c1215e0fa3473f51c4c0ea8471223758750826a4705a04590ae58582886f206401d35f58c2dfc0e8607de03acb1c0009a805a32060a21be155411e009b007ba8dff055385dd43fa237083db90b4446f642a990bb91e6c07dd8dd30f1f237311bb80ec2073303d281eac81170af68dd246eb425c3e8d87bb01ece01dc19650b8005c18a070f76073b81da80f9a07dd8d430bb747bb027b80a1846b24268813480a9c055002a9075308d9e85e5073b81f340fba408242d1408b820022edd8d6e46c4426d026d80e600ebe03ca013e532a4473e8d84c6b51cfd46b9459f816800b4205a203e803f3d0fd0c4cd893d4081582287d0879b01fa50b44c1160b2805a48d41451d07bb03c7c8a9ac6ac61584082a15a81ecc8564076e235122cfc0b4005a103f4319987e7c3dd9f6f502587a742c3c8c728a4e02a911a290e840f3603ee81fe40ff4464003fe31a3d87f407e942d1076c5844d15500f1287e9429710b703d5c1ecc0f6a0400633da102c1d1e0748232001d2d8a924554072f239f90a5c42dc0e670f77078f83dd88c8046664252814b868d8c67107ffc0a982ee219698cd2c55f462f0317c1ebc861027f50f7622e4900ec3d0d19258cba465e5a3622bd887f4c41143080f5ea2aa3fe98294014ac85788eff42ee2196909b0045621fd216f418be063008d721f2d094438005bfda15581b9c070d0a4b0f761cc5a3bdc1ffe078e4437902a508ac23e70fdd0c9e052f0297c7316c63a457b34738e273fe9a28b917887316886f22fca22b808ac4621231681e241cbc07858c4106596311a17000b82074203b983cd80fba07f91dc787ab83da81cd631041e522b241001176e86596305217900c56062c03bc03ff90f5c878c4329218200db28db7436e219e00cf8067e0677834fc0d2284c28c1046041dff0400420683bdd707cb20e8bf80f5f478f0e0f8690e199c467b24745c1ac3c7c855642fc0f7b413e03da917cd08aa0f7722aa0f6e87bb8d280693c0f1f1bb8117ac1ebeb4730f51191411f38e449444ec2fc0787213608a6c452e70030c9e22a7915690e6a45dc43de455f85dba19658b9a85e302f2018a80c56062c031681978197c077803c630b707b461eba0f6a0f1f22ba915d90bb8865a462f0317c0c600bce05e7819840cc40f5e45378287c0c2008ae15cb88f4c2138b4151fe30ce18244205b206efa1bc10a0089ff432aa37380dd00aae02ac01bd00e0207090386838bc1c6c0e3f037981c000e180e2e038d038f80802895f461f817501eec0502030b11634082ac57e4212811980a4a85934251a25d82e5c100512be8c3f02ea03dd8103e0474021b013c009cc8c3e028e22cf9125c89760ba70401420aa47e509ec84251603814250b38160685b81e8613dc065962b7217000b8207731dc78789a2b3915900f7842c1443783bfd0ec70d1a0a6c053322b1af8943c1cf798579a91c85e5a0eff82ad026bc09ac42c14228ab8687bb915500fd20f0e43e801e622a9c168a0dad09010b4407da215e346c829c03ddc8a8a84b8025c81d2087f40e7e42d11067e246514748a8487bc87f54527478f914e11d9e07cd0259812d40fa09d4c02d12330a15e30ac03ed41ac10d628678067b833bc1b1e0d3e08e443cf8361a1b150cf00cf706778363c1a7d0f3e1e3e0f7603d99148168d8876a03f1c09683d423d380ec30af61e6c07dd03fd10fe80fd285a28275065942680134409a404d302a8114010b8005c1079b01f740ff207fa03c4b1405193c053821fd01fa50b443f524eaf8bafa27fc13e83d9c4fe822b398b85dba19651eec449e626b2178c0bc8062a0315818b00c5c0e8f03bc01e3120e88692434a219e019ee0d4f036c833d80ca40ffe4b37016f40fd885a211ed01eb93aa20a1f122605a0447a63415028028f5409ba05160f8d04006217a3278899a840b020606f041cfc85a2825344c142de9102d08008bb74ea61130909b409b6075f0ac4027ccd1ae045d06d10efa075d03c281e340b4404ba5ff4a3c390d2486946209819e019ee069d067b01b24895442c1429b014cc0f02bbd80f050f76043787961089809f644fba1b99139c433c06e701e0128d30f0e88f8442f464f1124c8368877d072f0168888fa3fe96209c403829c112288918447d2201a1804883710360e9043fa880f04006240a102c0818074821fd075301cfc85a27ea5447d2201a1804883675320ac9114a176e865942f1817900c54062b0316018b81d1e077803c6241d10d248694433c033dc0d3a0d4f06b781b6419ec446207ff2e62d0ca286083aa30c9e029c10fe80fd885a2222da7531691c3dd80f5c9d51050f891304f9a168104af272f0c4843c7c176e8f762045a1688175c0f6e62190ffa50eba078503c69104c13dc04ba61ca21a490d28886f0226019e019ee33e0434501a741afe06c902fb027dd0bcc85f304dfb85f822b014e00f790b067316886f22102115808aa349e1a50012e90d248678034e89194811685a21a6587ee83be839780f1c875d03c2b7d282ee219690a70045621fd2161118bc0c5f8747075d03c2a672a12307a3c7fd29c3a85831d4c220383c7c811685a203ed346c82002102c0818346d1cfd040061fca10340ef2075d6045a14e00b44076e422b42c1820022edd1eec04ba434921a510cf00cf7034e833d80d9243e342f281f8c080c040903c2b02588116853808072168a04150f60848c0f1f2045a16887fd29c4e1a3630b051ebc86103875040045dba27b887a484da04db04f9a045a168887823dba1eec086f0225073c113ec89f743732273886780dce07bfa4ff01bbe0a1e875f0f7621d6215e40f7843944437811583cb089f644fba1b99139c433c06e701e011bbe0a1e04770981947d0854a22f105dc432d30e7918bc0c5f03c6a11580a700580438a2ce190dd60ab70392065687bb10e513cb086e64376237380dda0712038f0412057fc3dd87b1e85597b51060885f90456029c42af8437c2b49c3010c01865a438642d18f5cc8480fe961eec0756075b81d387b1e886f21a4a16f4242a86e943762864c7de686ea037681d490b4005a1072781c782212104808962f9943ea6064003a9a89190d3a8d3e469fa19e019ee067c067781a180d240699035481b040dba06e4035881b140d204355453b81238171caf0a1eec04ba42a102e78093c1a3602aa2af513cacabda42ec2140cf3043a79847e85a121558e0ad19ee0685034a01a600d5c06b10362836fa19c41001176e84e80274b9089567027dd8668c32e866104ba449b02e78721eab8209123c3a24253c4208010538029b014cc860e0756075b81d380ea68e9e43a9308fd0b424308443790aac0800ab56112321a751a7c8d3f433c033dc0cf80cef035481ac40d202b855e30012680aa8894e424501448103c84ea0a410f767db30f7602d181ed88182c240043781e3608d41d71731685a30437c0c182002e0ad707c38541c08833dc095484a944fb227dd1b7c041d02170e0c840f414300a1a055103c801d900f660f1f07bb10b790abc0e77039e81f780fc60f4e604a4239839b01cd616dc3dda0ed50b6110de41870ea30f761cc5a327885988a6f029c082a41ebc0f4f211e216887db21ea20f7807b607bb10b0d0ee807ac5f3d03db90b44fe0285820763857d0f76057b0f9e9ee443db90b45091e8574c2b20fa3346b20cf839fc1cfc076e7f2542b21cfd398b464f42aa82d13f05876f2168a0cfc2bd80ec80f7603dd3dc89e5a11c887bb42938200a257d1eec09ee212ba12f0097a072d03b001da40ed8077502088104873168c9e2149109008488850a050f81d39824f03060bb88f76059f816800b4205a202d181dc90ee08ede43a7282b4143e4278438921c510e2a8dce037581bb41c6e0726039201c182212211842af05dc432d23dd80b06903702bc017ad1c6e871c438ea37380dd006ea06ff81c0c0e44070203850383c1c9e09ff428021408221204e6432c232bd0c780665433a0192c0ce611da09ed07b484ab3f807f2b0f761cc5a32787cf5093a0e840f3603eec0d887b721688833807b3078f904e51cef07ce7f00d1a214de05381dfd095f47bb012f481ea1d8a094b08f27200855e0797c1f3a11d01ed211b41ed20dac15781e5e0f9e83e70790020023dd88418840c022c011640e5a073c03a181d200806080e072f239f98444850c028681ccd83b41cae1eec421a0399b08707316b7307cf5086f0457420f84f7014b8842c2c580e970f76064f0fb6510de123202ed308385db50320395c17180b9c81da0800c1ee44f7014300f6c41f320faa12080908075d42970b4310d1c8d1f433c033dc0d820d8f036901b740d8a06d608e42a959fc823279fd743dd80e7a076a03b601f7a050c3dd883ca855e039e81da80ed807de03f18fa6c7a743dd883ae850d1fc021d350900072e03b581de40ec2876e44570e62d193cf9ea0f6c41b7439b010011eec41b860e2a12000902048203ba01de40ebab3744527029bc7082b83e1def3f825fc4a32780f740f7620dd106f07d18b1541d6f074e6072c0c8823c01d91fe8c1d85fa5c39fc0edcfdca15ed06b209a60553072f01e180efa078303c481dfa045d0670833e41a320ce83d381e3c0761039981e95f7a413640e6207960797c19483da83c7df82c27ba0cd43cd80fbb04ea0f66073507bb03c7c8328855e831b3f525f46a180c0c0c05511fc02707c3aec1cf40ed4076c03ef01f8c7d07025a82568af602d1105ec82e884d9039883afc0f2c0f2f03ce03cfdfc0414e40e74076803ca83e780faa0faf7f014138422a9058082dc87e407fb4159a0b3a15780e78076b079701f381f7cfd8682b28b7f03a181dd01e6e07d403ef3f5f822c01cb80e640e76039e81d100e92fe02828a4150424001cb40ec0076903b601dd40ef4fd7e827a0f7703d981cd408008f76078f8fa6d081c2d0c4f173f52831501d200ef20f3e07d701f8c0ff4fd7a0ff2d2921e6c07dd03fc87589fa94758dfa943dd81e9e0f4e078f03d780ec2073303d581cd00f5c076203d601e95f7ac1e85115c3dba7ea486097d1b4102208d212000ee841202079a110e07f427b80884044403aea1db90a70f722820689ee02210111024c08cef433ea19e00cfc06b003659042d0ed2077a08e430b887bb84720820e87d47db530b843e82563d149cf72281f303ce0ed6076d03e701f91ff0503e50900096e03ba01de201f484150cfa867e0365c0f493e6954b908ac0c7a076903a50ef407e403f62f9e83d7412000ed6076e5f3d0761a07321db40f9cff820ec9037653c4125c4677a33d90cf00cf7036181a5093541ecc7e968a6f1dbe81faa01dc1dcc0eea0fbe07f781fe8096804b6083ea1b0d0cf00cef03490841424c010715dbe87ab83dcc0c68bf63f52a061a12e01d1eb82e1eee0f1f03d981d8c815040b543c8102d87f2a85381cd51025c77f433dd340429bdfcac1cd80bb8865a605001ed00f2007b603dd1025c7e648eef204c0762a01d8f5f82af01cf40ed80f2f07cf01f780fc007e37def05e902f50198c0cc80ef6204ca1295fe5ce6a83c6c1d9201dc6eb5216502508116fbde167e05a002d0816880b4607dc47dba1f697cc81d5609a004d102690134c09a8054e02a8015480f6b0206808e1f6a808a89ee03dd01ed080d0874a03bc83bd80f1a91cf434921a510cf00cf7034e81b5019ec06c908e40b0840c52a6894437864c880a8e62e80a411cf434921a510cf00cf7034e81b5019ec06c908e40b0840c52a6894437864c80e6c398b43b203bfd4e1c85bd1edd0480039703bb80eba874d60250e62d08acd24a0a704046457b01159ed2cfc143b7500e90900072e03b401dd01ddc077903b0a1d7514dc345b68d911cf434921a4d0d2c8678033d019f80da806e506df81ed08044874503bb01fe01fee078a43aca1eb108aa398b464f0f9e87d1a1faa7d1a3fe94e27100740e6ce62e0802895f464f014e0801a40054242812181dde076243a723b7909588610050f816f5095c1d281ebc87ed4308016f43874aa2c5894ac218200a257d7ff4845c022e83a3808200977073fa1cd10b7afefa7fdc8b0f1610ac4a40c02346c42de8ffbd0f5a875a551307f49da2bdc887bb0ffad0b7ad1aa4e1cbe7a68d90e5f03af01e340f160efe4787279fc75b68a6f73173f95464f0feb913dc0a6f1f4683ed90c203fd15cd50fe0960c61c9f585c2e685fe041ed87f8e3f5143dd0ff2c1eecfa6e0bb8865a462f0317df98c1295f64c1c890e468dce037501b980df2cdea375a3f976405072c450f81360169c08f753e68377d0de086f1480ca25791b9c06e8037501bcc0e46894a68e4bd711f4681cd01ebc0f4f03d681d880f58fb7a7db491c846c7a1b2538808678067b852e90d060d0f036181a501b7c1fe758fd2c9b18da2a609fc9ade003eccfe25fc843b781f6cfd5258b0074c07ff81df00ffc07fd07e73ef59fc08de001ffe077c03ff01ff41f9cfa6e0f0cfd466f001d320a14050c028681534153e055103c80fd340f6c073603da0fd2d7de83f717ea30ede7ea90400492c84a4d7b8c06c34362283390cf0067a0349034bc09748b8e02448131530be5f3e1e9ebef427733f4b5fa8a98450c463f5209d00fd51115c075903ad03addf7bc1fac0fdafd1215ecc2360f1a075e03c581e29f4dc12947de8fd1e1ebc07ad03b101eb1f7ac71380e6c07b47e8707ea7def07ba1cc5a14e00f7807b60200a257d7e648485024303bbc0ec4874e476f213600b7a27cd09590f767def3efc464f014e07e063d7407af2fa340fda85bd0308032b942a807224392a37380dda06e6037c81be070bc210607c721f2d68e49b0d0949a1b0d0d8886c6433c019e80cf80cef03490363c0dc80d2f03448fc1c54589c3a5051b4889cd08c69d90142bd80c12c23610de3ef8520e0889d0fda860102de9d459cc4a3ffd58b089ee1f469c6e9f4d81ed47de68af66ed73ee04286014340aa237d943d42ca881ebebed94437811583d1ea6114cde849643338a0ce034b249bccc84fb79193cb1627d60bed11f6c8f5d03d44f5cd4da4f721149c055902ad015540a6c05380299be6084378fac40f50b47243008fad1094a39aa0d86866f424b212934dd68ca780d8686c4433c019e80d0c0692034c81ae80d7c06c10369034bc0d6a06d00370bdc4877f26f0c0a707f127ae2889e73128f5f43f7221bc444e91c85c80a363d0d9286cb4e20211580cf00cf7033f01d711a1e06c3034a019f447da2eda13dc3e831f460e6250f6a3e8d1b5b0d29966e888ae045782938414eb7d40f1d0af668d10c9e05378fa1115ec33745f3d222bc76b81e160f6ad1b20a16050d02a88f9b1193c3e791f3d01ed47cdc3dba15ecedf610de3e704eb321d55094a261144570188c55261f6a7cda8af60ebab0458ce213989cc4af99c6544075c4457376d9bbaa22b83aac55d8896422b8417e398b4537b5e19f1801e241dfc87814b3701e090f06075d03c2839780a183e511f290641c74f49c3d5e6c16800b460e9e55e6a1810181c11c843120363d0d9086c9433c019e819ee06c3037001a681adc06c2034a0f8e9171c34387c6b05d842e7063a50a7806380cd70b8e02e3012e931d28c8e3af506595f128f8790b8005c103a101dcc0fba07f903d5a1431dc7c1ce41d9e07cd03eb01e950a183d572b1f040045dbaf83d157c0abf02b0839dc0ed40406020481f090f90b3f143472f2c868f4f7c90a1a05a31efc0f81d0ef007ae4221242e8200219654c7c848102410101009620761568625f3d0884068e4c73219e05552f5fe0e66ac4a439c211080d10849c245d07a1428602edd0cb2bde84315818b00c5a0e8f03bc3da39ef301cd5ee9410010cb2848102410120c09080765568623b390d1c8d1e433c019e80d8206dd0354056200cc085ce064705ba9c8028f44479a3cb415670168423902bad03a92af3c3a9c1ee47b4a1e86173c09367b630400550cacc600b0c39ac59502c5f50b9a1b4302e3024d82a6cb9a94a32a122c153c054b040f2de3cc7341b0d0d8aa0ce433c033dc0d320681068f8d545c20cce1847a620c5448f050c07bbbd8f91e68f665173c16d04360a1b090cf0067a0347019e51be441d109120b8e02d7235fd0d808678033d033bc1a3ce3fa7ad80f1f1ec0a134c0f662bd5039a81ed47b06876308e7a9a19610c3bfd0ec69c3a0f6607637aed075d422107c111a3c8d1f433d033dc0d080688544b073503da8e401eb6ce451723a4722556247220cb28cb602a316929387b0b8859f816800b4205a3039a81965795c3d51429d029d81d9e079403e681f490ea887d35dc601e0d09a6052e02aa21ac10d628678067b8363c2390e0ae1e3e075143dc23dbd77180763077fa134c0a5c3cef1e882f46d0a803d4203ee3d409e9b03edc559c23d11e5a0472070568cf711e68357c1b7c06e279f705dc432ca1ec1143c08ee10628ce18798607b5084e2e43947063cb406efa30b80c3c061d08e403738189c85eb511a2e0ad0bd80cb6067b81b4430ac1ed4559c23d11e5a08f342390382b467b81ab80d620dbe7a050755156708f44796811c81c15a33dc0d2806ae06af81ac41b7c06e21e7d81551787404ba55d122e7809182a7445d90bb7432ca152c786e854202a1812e90cc0848915b98b878412227da176e865943da8ab38796811c81c15a33dc0d0a0694034c0357c1b7c06e21e6aa152c0a8805451c88040190cc08489170f013150bcc995308c523cd1e5a0472070568cf70342834380d3006a1035201ab80d620dbe1e42014040aa8bbe9429ebc3c82ee247f109ac06f9437d237dd1b9c06e803758377c0e140708023ea1408578e45e20d96aa98677b0678033d01b0048e8ef960c02060e0824238dd0e38871d438f237380dd006ea03768377c0dea0720039101ca81bec0e4f0376044241e3e3be303da81ecc0ec60eff4269814b878beb82b467b81a140d280698035081a900d5c0d5f035881b141b7c3c654200219650a023c7202aa215100a8a04ba4330212200b9239074262a1a4108c4867c043f8106d5abc19650a780a770330212e928e285d102640ab3809182ae05c20aac509374f1840aa88a7715672bce9e1ba15095c2cf06070568cf70342834380d280698035081a900d5c0d5f035881b140dac0dbe15670f0c80800bc4103a9af0fd0a96391002a1012e909122b730262a27dd0836118a0a3c3c3702aa2f0e80a7c84ba45cf2a74832ca13100a7ae0fe0cb2b91002ec219c4099a2a3a080085011e0f81d4d7848854b02a20e440097484890262a118910fe041b13ef065a42aa2efcd77d2854959152a8342a08273c77d2aa744282a1331563c47f070568cf7068701a500d3006a1035201ab80d6206d606df01ee11ede8501152c083150f6085561dfe0155177e63be943d92a9d10a7a09cf09ee900684afa152c72200544025d225f8091204be5df204c5832ca19690aa8bbe94333019a454e886654627217315f7419650cc0853e425834558360aa6e823b23d88252816f42d7c385e025722579420c04980c7f81ed477881d460a9c055005d70473d0d248693434a219e00cf40cf7034001a741a9e06b406bf81aa819ec06c911232e4adc91ca9280f66103c450f01d8c77463bb2433c01aa40f6487b042a08273c0a4493cd43200199818fe195a0d3a06b006cf81b500f6287b243d821504139e0554427ca14f0137c11d8030a8c4e82a702eb8239e86924349a1a510cf0067a067b81a740d680d7f0355033d8772287b243d82273dc91c1f05559e1efa72e685d848de91c88200a16f409b039045c81a893854a22c3d446701c49095c8490023e2373808645a0213dc0a6f030801ee8768a8b0f03dc8ed5476e6850a76853b6942d3052ec6740073503d98e85476d40f7776bd050b0f613b63425c03a3c0e5684d40286ae0a9ce881ecc1eee0f1f03dab3749cdf23c7c08008bb759ba22afc0ed404061cdf9293859f816800b463b471da70ed310a14cece0e56b5e10e8307b31da4ad785ce6c1e680fb8d16e1d6cb5e10feb3b40428501ee40f660f77736906595d44a2cfc75683ae9109583ddc760a84d31d91217040b86074203b983cd80fba0fdf5cf7041f50d868678067781af873e0075842d281fcd30989b430309a36a82002ead508b2045a045b812e00e80865957d78ec380bb4927a02e701d050cc085a5036ea1cad0cf00d0f589506c34363219e00cf81735034481d05589405a50e573adb5a38812b909303afa43dc8ebec0f660f1f03dab14b825c39b4832caeba90b8205c2079b01f741fbe907d5cf501b0d0fe686780c26246f10d820613734507b373690bb7432ca16f475ba862b0316018b41d1e077803f821e3109a6ea7675b684d375b10e5e03c481e0dcdf4eb55097004b973690400432caead50b8005c102e181dcc1e6c07dd07efa41f5741606c3436221b190fe68678033d019f00b4a0cef036081af00d120758492e05ad445c2881e59ab854d9126e6d520f66e74e0a16050d02a981534153e0551168401d4523f805a51d5401ee5d4c42edd0cb2862b0316018b41d1e077803faa1fc17434078c487ea7698419006c34c06107483d981cd41e3e3a8a15ea884ac1dfe840142572444013fe843403d8213c49cec1295d2641ecc73fe07b91d0a83ddc749e3a5c1ce88e9c074a8ba57420022edd309886141d3b0cdd1157e05602d4f0400422d022dc0e56ac4a4cb5973585dba1965177e05e203cd21e654126984c4361a1b150d8c8614033c033dc0cf806dd0367036b80cc0860a44bd0478091603bfd1e3e3a5274550fb703a003b7d945c1f700e82cdd20a9a0a9f02a8ba4d82d0016847ef4e8d41ede840042e2843f50d8686c44362a19e00cf40cf7034901a640d7406bc03408347c5a1807b51bd208339161c39d81ced088f82002103008b2045a045b81d010e8293f142e2817340ae8656608008bb75ce9a102c08180459022d022dc0e80874142d081714500285cd09f8a17e0cacc16f468e2212b025721734c594134009a604d402a98e72c741a878c49160eb69cdf248b1ce6c16f4175e87894361a1b1109a60678033d01af80d781b430a0da36a832cae76d0b8005c102e101d080ee604b4025b03f7d0b4239ea03c4a134c586217660a1a125c33550529029601f2545ec1f16080285bd1a38861bc4256075842572257909a804980c58a19002258152b085a850087bbb9c48417015a82c6c24dc6f1e97cf45cf0122592ec100173a02ede0a1a1d461e3e39c8455fb45b83aa83a7da2dc6f040e56922a1cbd0400478f8d16d080ce70e7362e6d268b68fb742d0843f52d36e6f20f0a077d68b7040045dbad16d157c056103b50102454da91ea0f6a0735078fb45b8285814345a100751525387b0950cac5c18bec14358aa41734653c12934361a19e00d8231780daa153682e282ed9500286c3436221b1966620678033d019f00d0c06ba035e01a244cda337105870cd5c2a6cb4dd4258011814d5c1ee9cc4cd1cc3f5419656fae392d42e0017040b840cbf03a101dcc1e6c07dd03fc812d0096c07ab43fe2d2910a180608052f02bd872e084d31c15a46d82ec4e520582a10b05681a17610db286da42d0015400cf0067a034601a940d6c06c1034581aa00d8039574322816e90b70893e1c0c213ac57741001176e85111ca6219100bccb92e431a8c1040804091f0b5d040042dd216e110bc24fe1b1e86c8433c019e80d1406b406bf81b0c0db2068d06b701b086e088b0f0876010010ca6865445d7a16800c880c6e031a8e4b90804056c384b093f3c8707b31c7f87bd820022edd13de04290275822390bcc882f620f2aba427ca616c0a2805131c2e85b086c7a1b250d968678067b819f81a1e0694033e99739113aa89093041fb93228aad2583219660b8c1762143c08ee152e2ae5c1bbe850244d720920bcd04004262aaf0c2554a90c0b06903767ef078e554e2a1987bbb8fb89370e0a866fc12aa08008bb75c3821578157c0abf02b0817941cee076a03b601f800fc604060204817841e9c850c03040297871b607da42d1098551ade86b8433c033dc0d2406dd03628473cc94c2bd871900fb742d086c707194349c432ca134409a411cf49faa40114cb606781a44a1b6505f4dad52ae0473e717c84d102690473d20088696433c019f80db20dbf6f0938b94319817180ca8a80f0b59095f432cae1d00cc086dd436f236fd0cf0067a033f01a000d3a0d7f036181b640d8406960329a19510c800631063701f0925268b3f02d00168c0fb88755432281f210a62388742ea851ad0b5a897e0487012240f0a888e026c027dd13ec84dd04e70b0291b9c06f90e0a206282ec216e5171c0498025d2a9b40f0a888e026c0e09813ec89ce029321c350e1c8dce037401bf40df48ed20c8405ce0e03a702c329c1001176eb860426d026d81e3c850c0304029785860869d469fa19e00cf806dd06dbb784839ab85c84df2bec829a9c5c99bc8bb782002e10109020482024201d850c100a5e70930bb7436b233dc1a7c0db604fba27d90ca8865342f9817f4c6741965381e2c2003302de110b8c06330c4706da826984a89be93829905205d883472347d0d228678067b819f81b1e06dd036b382c8677a19e00da80cef433ea19e00cfc06d90365b450836e3450867b2331843b11fd9c05a16846d60b40e0aac0aae0812a377d0de086f246e701ba00dd606f906ff01c980dfc071057d70400436ca36dd0cf0067c0677834fc8a5c1a751a7e8678033e0363c0dbad1d2654485a002d10168c0f42850c0304029786b4e35ae1a43b7f78c6d211d808e8117813b318e386ef81bd4204a8559095d040056100de110db28db7433c019f019de0686034c81a700d8206d20372034fc6fb485ce032101761171c04ba42a3019c944c01a36061b02079685a09de30b737d50cb3050c0286875084f701d91be7cd830330414340b4698fa0aa405531a4391cf9baf214280a1a0553054f815446f4c8b3f02d0016840b44062503db01d450f660f6e43dea1cd41e3e0f7707bb01ef00f72076303da83dbd0f70a0bd1a072914414dc07b1477fa123018dc33ea0882a19510950b3c3451fb40c87bb8de283dec558d0d8686c44362a19e00cf40cf7067781a480d320d2f068f890e1080085cd1bc7820790916082e164589044254410010850084f025421338ccdc1ed46f0c8f361b80107d83d983c7d951419650ca6865443212c959681a4209275c8d8f4364a71010cf00cf7036181a501b7c75a20f9a07e643ed28d686ed498560f2807d85a3987d083d001fb93aeac2361ade86b8435ca19e019ee067c036901b741b6e2d220ca70e9f1a398eae9a6b22bd81eee04005a9eadc346e1e37331b9a8dced081804b803a40100c101c3731459f816800b4205a303a0a1d010e56a0bd050f8d03948a20a4e0b38a39bd09a633ea1a3e8223c091812aa080087b31b75a10380ef2371668b70730075f36eb839e01dadb75c1cd5b8d4397909a60a5f1953ad69c68fa060203028420946e206c94395a223c19ee0a1f1947a36f854c0048c09f8a1d0548a239be0f6636eb43bc8cdd1149c0a6e029a01d750eca84d319f52d0c83a303bb9b75c19650b8005c1079b01f741f7c0fef03fd0dc081fbe85a16e0336fc05d7a1b0d0cf00d8f08412d03859f816800b4607f343ac2287c417a24511a0721f1514dc07894269817610d8a8cf706373381820022edd0f6636b742690134c09a8055208e7a1a490d288696433c033dc0cfc06830345035dc1afe06d40364836fc6d988bae1b5fa2af80ac2040602d6216b518dc247e6d7c36c843da83c7d33e4dafd0abc07e003f181f710f0a875547dba1695af1c3c7da43cdaf01e3eb09608008bb7455f01580080c93326d1adaba6d64da3a293c36b1112f34889400a1ed4210491bd663d3690487ea17140d8686c4433c019e81b1e0684035e01b006d3e8a5f078f81ed5ad3cda701e3e10825003040045dba2af80ac005610203016b10b5a858d4637025fc585e11860f6a0f1f18ad2ce2820021005176e85dc459f816800b4205a31b2ca1578157c056103f001f8c0eaa8fb743ee282f4143e338612288913047a634151a0721f09296c8a4e02ad029b82138878546efa1bc51b9c06ea06ef01c6447fa8aef02c0a2b780adc0c6e0246010550bd68b5e423a013d010dcb5b30d810f761af00d7a46c72363c4527014a80a5a07b61a1fa3add0f1a87f143fb21f2d1f1ca3d3026c042711bbe86f04378a37380dd006ea06ef01be40ddc0dee675135a71ad70d21db1ac1564143e0756075bb43f832cad859196c362c4311042090d90867a0372b5589313a1b650db48678033d01a180d3206c1036901b900d5a3555025d249900a8c055451300d85d0c860672461b342d9a16053e832cad8300cc086dd46df219e019ee06d903648cf5d216c1001176e85c6031981761236a84b0029e815516bd80654436ca1b690cf0067a0677835781b1e06cc069781ad40d8006e10335ab8780c4205e64d43a1910091a081e42bb15668312042093014cdd61e5c0f3e03bea3a7d0f32879a505e829b8143ed03a0800840145dba1771094a0a5f1ad82136809b80f2e079f03a7d0f32879a505e8287c681cb38612288d054489823d302ad01e49296c909c46efa1bc51b9c06ea038c88ff515de0581456f015b818dc048c020aa17ad145e8474027a01aa14c98867a024c034782544d1f46b4ed6ae0d6086b15ad206b29aa68d5986b16b5996b3b06c34362a1b190cf00cf7033e0363c0dba0db606d73450832cad0dd6af48cde677f065942a30133409920660436ea36f90cf00cf7034701b0c670284a842d505d8967881965686c8bb7432cad5e06af48678036c819510ca686350337019040bb085e645c7126d83490d55425d42edd0ba23567433c01a641b1e06e41130017990c6a065459d921b716aa2067e0348824d825441b65a66418880c0406050841263a51b1e86c84364a19e00cf40cf7036181b940d283555025d21519aa9c2e380b9c17620ba233d70ce50400424581298545e223e0b8c063319c0a33dc0d280698036281b880bb0b54243123378832a21b690cf406b5036034358200a17710f4007e603ec03bdc0ff8074b07e701ff81ffe345b4527015640ab40a6e029a014c80f1c8f8f43e62134c09183508459f816800b4205a307f721fc90eb8a0fe122608f4c670c1025505f852d90de086f1437401ba80e00071911fea2bbc0b028ade02b7010550bd684f4027304fe9861a6c3462b233161a7d217180a78063805db25f3d0aa886c4451f019e8c48c2edd0cb2b4e70a9b217b4189eb4e8433c01a480d32069c035481b740cc0854302e7019b4186ca7d60d1ccfc6176e8bee1a71a19e0a5d419650dba06e40330217380a8670a20cb28692036e81b9024c804ba592f066087bb8d278694034a403d98d33c0f40d29a699a8c0f1edd34bf1edd33d70ca7055208e7a1a490d288696433c033dc0cfc06d4036c81b241b7ed2a20b440f1f020022edd0cb2b473455f02afc080c0409130aaa9981ade86b8433c033dc0dba06c5036b02ed90bb4862943342ca683cc01f69a2841fb90b44d23a1e6c07dd03f4ad1cc3fe41001081ad24a0800840b692b34961a4b818a151d885c82869348d0cb326544c2f040c073f2d1cc3a5c1001081c076e5a398ef783f334699a44a337c0cda11b90bb5144d0cb3243b2fcd0692434a21a590cf00cf7033f01b500db206c906dfb450834021a050d048678067b819f01b1e06dd036b036dda284168985bca86585c45af939b88df6487f168182d134689a35216887b74d1a07b741fb9611a86010bf62363d0d9086c9433c019e819ee0d770351835f80d28c2da15ec3374459f816800b4205a3687f0400461b051c54c54842c11bd0bb7432ca90b5210406545a22819810c82066d02f3217c062742edd0cb286320667017990bf4313a676890ab519601c750dd40df61a0b8751824f04ba832cab080330417180c6605d845cf012e90a7a0489170f1a87824f316085dba196518dc2c1516100cf5c0ca88660436ca1b690b9c0678033d017610d2406a506c781b900d500b8e0288b3de850f847f160241c0d0e088dce037501b980df206f16355040159cb85dc8200231b867d4065259c0a12a1095486d9436d233dc0850049a033c019e80d2833f0425d21a940d500418053bb26082ee215e00af205eb59f0046c071bc1230be0c1001103c8cef433c01a000d1c5f120d1c8691433c019f81b1e06dd036e04208459cad1d0ca7040159e085dc99e8a12e9123c05460517a898009c0179a0cb2864203220198131d2860558410400432ca19490db28678067781a480d3206c1036e820790974866042a31a36836ca824036d42b780adc43f20cf006d945a10d8f4364a1b2d0cf00cf7033f01a380d28067d3339152d19d2875191672ce050db286dc467b819e00cfc0694067781a44cce48419461823130959040142ee222b80f70b3971edf1bb948fe21be51bec8dce037501c0c0dd2071d2e0f244c11e9883f8672089ff456f015b8899410050bb8a44c11e9883f80a00b38602c0a15e00af24e8a0e26a0aa4375026bc0de2a9660d920db6084122ce8200233bc0d242ab2103d06f154bb05f40ad9337545cf014f425d418cc8eccc31c62963370655115072a5306595400acb80663233310d8681714176c86c34363219e00cf80cef034301a300d2406be03608363c0dba06e40344842080cc0a66d66ab0bb742f6b31f85dbabe84666e8613031004e640bcca581592f06d510a8604ba424c08c0c3fc0139512470b42066788eff42de85af80f808fee5253075c877fa5af8095cb287109587c085dba8144189e96bf0cbf22f79809c2edd0cb28cb605c78185028b40bb6502885afc0d8686c4433c019e80d740d8f035e02c380bcc8bde0b1910824302818080d929007584904a502e284eb808008bb74d868171421fa92590361a1b1153d60678033d01a480d820d8f036e81b900d080d2f035e01b000dc232f442458c5e02a6c8bee05f7817e04c22939252c4020b84b02933e09750400432ca207965ce066042e702edd126e1b5402f3217b417bc16a860270bb7430a081440bccae1e45ef014f4bb241001176e8481024101210653032c859530171421fab29e0be7a1b110d8c85ae4296019e80cf805ee06d7836b82a6c863a430a2051832ca1d75655232b2077ba73bc39b805c503b2a2ed9653c06c35536216b90cf00569031c01b040dba1536433021738daa442090c0a060206c7a19e00d860bb642ed22e3d337416f5951c1d8d945c297d63c4297c0c0a0602383f0ef75681a6eb4841449e90b9ac9a21afe86c0433c019e80dba06c43815086f0b252253d0d1c8d1f433c033dc0dba06c538150a5f02552b1e12b4e1a3a5b12b1b54252822bd94041bd51bde8dce037581b981c6e07052e0f325c42e68c9a50b8c05d94361a1b110d8c8678033d019f00d740d8f0370836b80b0c10820e77214f00c7014650335a18809ba44a4d176e86c34b54219e00c4005ed035d016189ba41461533214660a8c70a230e812ea0cb2ae5a0da58420839dcb2020a9684a4d0d8686c4433c019e819de0686034901a640d4a06c1036901b740dc80d2f035401ad40d8006d003708c854646e8b9e02e7012e90cc08a7702470c6a40c706a1e176eb222429e018e028ca153645f7817e0645804ba42471a8782002a480346c1b54440f21278123c051102d8220f828c41001176e8659433026efd0bda31a918bc2313d0974891e0336819c1476c2edd0cb28b8e02e3012e924c80660533686efd0a8c1c281684017b42d7c0c4f4dbe8711d62c0a7cd219b040045dba1965638031c64361a1b110d8a86c646c7219e00cf40cf7033e019f819de0686034901a700d4a06a9036081b900d080d2f035401ab40d6a06c0036801b840d56068903598c7240974a9dc163f0a66d36640469026582079505c31cc091c217180cc09bbf4e14017b417be05ee1537a9a7820021064083823da171c31a90da99bbf82ed22ed933200b8e02e305070a5741b751b7e8678033f01a0c1a1e06c3034b01769176c8b8e58fd31a31dff06c3436221b190cf0067a033e033bc0d240d2f0344b1a788fe2a5d85c7012398bc4c54d295092b605c7164f820022edd361a125918aa0c56825269bad0361a1b110cf0067a034301a480d3206c10369034bc0d6a06c0036801b8462fa8b9e049b0c5c136a8153642f685aa10b8c146558bc22a780a96048b106724700267412e9171c048918ba86efd176e8bde02f705b0832ca14f45c3c258950461536820022edd173c09360daa054d90bda0bde11fcac5810a88266d42672171808da22f724710659430e219c00cda04ce4d1b08df8da59082835821acd0cf0067e06c7128094f592938361a1b190cf0067c034901a240974846c295104d002688134809a604d402a7015400aa41395186dac3f8097486924349a1a510d2a8696433c019e819ee067c033f0353c0d860d9f036a01aa81afc06a60364835d81b7e108218910eff832ca60050c40061409f321981173e70a2623685c505d7a51ad0b9a06141028942d82c306e8c622a0eaf43f926dece25473a92a5a0bb7553201d714f9a095e425722438093031061028854d917be06390a330bb74310017b40c2a93e64ac422fbc0bf2b6a208008481024201d750e9a8a1f187a83b7d3746a99261d290824302818081b1e867806bf81b0c0b8a05ae45d7a18cd337410051dee9bbb13e6861bc222004ae43b8a602d13fe8613021a054d90bec448e0ec604ba561081a490d288696433c033dc0cfc06d4036c81b241b7e0629495503bfd4d7e1b7d0e23a71283a8c18040c2030c0168181e391dee04d3543304a5168183bdc617084d4161081d71417e1fca5002a7de181ec236375a84d102690134c09a8054e1847ac2446158076309750400422c0116408b408b6045b81cb40e62073a03a181d180e90234e4395a59c43a9c0a1f184b01d05612a074042e2987082e6a62b96fd883f81cdc9e5113ff073c03b584ba839981d8425d4c1150aa20552039a8100160e4848102410121012dc096f15550c1e460e8062845dba6eb40bcc85fa174c2d7d983a018a50c24281f4c5a2829836a2b1146d74196560c2306442e08170820faa36a4361a1b190cf0067c0360836b8459a18a20f66c18a0f9c6ca654b6b62660ac86d446d7219e00cf806c6083e82ed90bb487b31303ad898314a18a128a6305103d9ad89832ca17000b8205c2083ea1b0d0d888678033d01b041b1e06c0459f065956818b4040f66c0fe137c06390a2d0bb757aa214280a16050c02868154c0a9a2ff842ee81ed05834afff4252873b00f200751422a81ed80ec80763039a8c064604c07365fa50400493d215c00b9a2fb5580221b0d0ad00678087921ae80d7c084f213705660309850656008300d18000bb68949a17140d8686c4433c019e9803c1b0d0d889449433c019e80b9006ba035e02c382c6449e90ae006c5487b857c85c79452877fa1cd40ec62a7b1548017690b9cbece0cb2afac465b01ed0176e873517f3a2e3c176c86c34362a19e019ee0d8f035c017990ae44ff65fc6886f17df8bedd60d4bf745fbc2c1a439b01d917eccaa417dfc12000e5c076157e083bfd39d8076317e581d450f6c079007b7a1ef50f740f7603de01ee15bf61ec2176e927a42e681b0d3880067802f321ae80d7c058644c72fbf43b1aa9082528becd5a189c1f4348215c80cf806b90afd0751422a8eff893d215c12024a9ec336885da493299d985c78185027762eda5f368763039a82edd5f4205da4e2001b150bcc8cf702b913fe832ca51ad0b9c05c80330290745db4bd9c5f2886d446d7219e00cf806c65c13040045dba19655ee218e94330265780dba8dbe46dfa18990cf00cf7033f02fd80d00068e06b781b0c19ec0696039a815f10afc8bb642ed21064171c2f75168608f6c77fc1001094a04464407946b97b6219e00d860d9f168785da85dba363c0dc805e64617ad26832caba805eba0626430aa65790da0866e033d01b102ed419650da88dae433c019f00dba06c60330219b82ed41001176e8659573f219005d46840a022c0116408b408b6045b81cb40e62073a039e01d0c0e8c07480201820380964074b57788ba89176e8659465b0199859000740578d818a50c50866802fd017991b1e86c8433c019e80d000d6f03618a7a50d4606d3036c02ebd09a604d402a70192116dc05cd02bf2bb2430e42edd0cb486d4436b236b90cf00cf7033e01a880d7c0d8f035c01b180bcc85fa02fe017f4590a057e450701d0510de0e6e42e30b82c175e8bb64395a173009a005a4050f0323c204a873846efa2a3c1b9c07260884819950c3c655a176e85dd1772a18480c5286d546d7219e80cf806e103630b4b170f42edd0cb2aec70314a18a10be2066d033021b750dbc8678033d01a001ade06c3035181b4c0db0057c457f2192116dc057002ed2187109a604d402a701415139e111a176e8659436a21b550dac8dae433c019e819ee067c034e01a880dba068b036001a041a7c06b80363019810cdc147102ed2134c09a80ace02be22bf90b6c0c8e02232277809f285f304df0247c5af41d8d74bcba805d3c18a2176ead250cb306d4433c0363c0dba05e643230660833c281f97468ba390da88dae4a1a219e00cf819ac0cf291b18cc4ad8985dba196509a211cf49faa1a510d2c866d02fd033dc0cfc14760364836fc24ce18a6176e8b4e16c40b8750bba05ec056701cd458442de51711a21bc5cb40629430901d900f68073603dd01d450f202d8948e7a1a490d289570132d819e019ee07b60361833d847b42df803dc23dd972c41b515be26c36080086594314a18a10c2206120949aa08109a011cf434921a4d0d28a65b033c019e819ee0d6f0369833d80af8861c42150337c0b64081e45d7a10580b880f6f4200a17500b4823d3084e2896c082a8ddf437821bc508e80dce037401ba81bfc0e0e038481c441c5c0719056f816f95c081ec233340afe46b7a19e00d24b7da0b8c6d1208008bb756f80b5605c1885c513bf84ff50aca2c2245d7a1164116e2a3442c6a2fd8548e1af20e6ab7d609a82c4758950bb7432ca363c0dba06e45add095f42c9a1641119c0502025f21528315a859e0a13244c107f08f4d3c04287c143c1e8a239e4a4e58fa18af0314a6034949c60308e7c1965196c05c616d3a1cd428681b1c0314a18a10f2007645bc904d45929040045dbab62509a8054e08e7a1a490d268694434b219e00cf40cf7033f034d81a9e0d6f036181aa819ec06a6036488f681b7e108b45d7a17992554226511ba821bc0b6a05b302fb02fdc0af885220567816a00a22081e4ac0821380e6c07b603da01ee81eec07bd43de01ee10f6287b243d0a1ec11ede8751429b0afc82a5ab3d20a4414465b16ada116d181cd48e7c1a490cf0b5fe0800873509faa473d286806924349a1a510d2c8678033d033dc0cfc0d6f036101b4c19ec06c906df8422d502a882f27b92801039a8a8654fbc10010902048202420b5345af285c616bfa19e16bec35fc2fcea07e176e86c106c7842945bb42edd0cb2ad68436a236b90cf0067c06c781b740dc806c602f321981185e05ce02ed21538339419650c50ad600c74a19810dbc867a03612d2985dba196519be0c2f02f321b210cf406c20b750bb7432ca35bd0d708678067b8363c0dba06d602f32898433042b385a64065956a1018a128a6281f433c01b040dba28180cc10659436a21b551b5c8678033d019f00d8206dd037201b000d8c066042d6aa0605a50702a0b8c0c6f0309016b90c5290cf0d81065942a8019a85db470205dbc15380bac19ca0b9c19ca0cda05fa31d31932426d06c5036b02ed90bb494965a330bb7432ca18d00c6c913a176e86594337019810cd02cac032ca32d80cd0061c0c4d0659465b0337c858c1001090204820254075d837ca37d91b9c06ea11f887b0832cab3e90b8005c103a101dcc096804b616188baf967aa154c0e6a07b303b1ac8883d9acf284ef883f827e41d8d671c2edd0cb286c34362a19e019ee0d8f036e81b901b6c06544319818d44888b2360e6a0bb7432cab2ac361a2ccc55d7243f50a9a05510361a1b1548880678067b871000dba06e406db019810ca8a260031a85e6966121b0d0d8886c5513b219e00cf40cf702a88363d65b42ed90bb48b8e1653249911b7c8678067b8367c0db206c91659a713836e81b401b6cb24e176e8551032a290b50c6a05e6430a817e8313418cc0b8c277045db21545644c19650cc0866e066f818a10aa20653522201b65176c867854cf06dd46dfa19e00cfc06c3034b2a63831986608286a7fb832ca90b50ca88633031a898983304179944c019820b9013160ccc199632341b1609a204d202a92c3e830c015c42ccc21bc115c1f040ec3061405c7997594f084ba830aa88ad32bc86d04617aa4785dba196558c20bb642ed2646458ce8678036a01b640c5286284329a1951199c05fa02f82148832ca363c0dba066046678472cd94419650d8686c65045819e00cf80d8f036e836b903f4b1510c1014b843d59bad962686eb450022c41452f01ccc0ec29c5220fa87ab452f2c1582002116408b411e61a1e8689433c019f00dba06c638151082160a8b080e054644825d4100512bc9289437aa37bd15bc0dce037581b980e28041542bc85838acd06c3852f20a582e282ed90d88867a034581af00d80058d42d6a118048fc420950dc2ed94670176a5002ac13239f06dd46df219e019ee06d9036490b0828607a182e302e380cc08546097506c3518086c5834921a510d2c8678067b819f80da806c906dfaad186ef81c2c40f0427215bc11e142ce85818200a257d417a10ab47ef238dd0e3a871e46e701ba80dda0ddf06fb01bb011fc88ff423a011d888941005220017720b4405a31d5d064b06170675848f85b084afa196957c204be42488233814fc11ba42aea17290824196908ec04a102a40267d0aba85d241c70659424f02e780a449c260bb105bd1dff0554453b814f009749264099d2ba5570b048c5745055902aa814d80a66053815d68eff8284a15e40c3a18930b03082e08c50400432ca1a750d3c8d3e433c019e819ee06dd0342034bc0d8006b10262a155108c4841c02a1816c10c7019820b42a0065432aa85059f816800b420f7615acaae8c3dc412300960ae8a57203dba0974a3bc11e1824d8173c04a842ec21a390b8c067811e72ae087072383d1b9c06ea06ef81ba42f6a40960a048e0e4707a37380dd40ddf037481ed82f6a10251edf044c44bb04ba4244029dc56e62b64426f026f822de09f648a321a750d3c8543033c019e8254406840697a22c832ca49b910fe0cef467b219e019ee0683069701ac01b7c04620262a15510b92a99613ee869e469f234fd0cf40cf7033e01aa00d62069010350515958a8ad387b7434fc4fbc1a490d288678067b81a7419ec155e49372245959aa21bc0898045103db0100544ba841546e7a1ba00e04070a03d921ec50f708476159c01ec1139e2a8344fb214f111f498190a12861d09eb07b243db0aca812be8f6f43dc28f34204a84ba46efa263c8a941ec51ede87bc03dc229dc204aaa8306efa1ec11b9c08ee11e882e380e1205d84284a1738185c061d030f088d11bdc25f9589c4fc8677c1ee1560489ce561f19ae0d3b2ace04fb249b919de8cf6433c033dc0d1c0694025d21ec90f62849a46f10f6f44670ab3855d208ff46efa37380f6487b1438481270091823cd1559812a1097487b043472347d173c054204e7819e019ee2a7433710bb74437827d913ee87b243d8a13ac137c2aa70bcd0400432ca27d913ee84a94347219e019de0699036e819810a8c0554426725a64c3ac168455504fd6139eab160d3a8d3f433c019f019de06920348237c84fb2a968282c1a490d268694433c019e819ee069d0355033d80d4c05100200227d930b605204c99010a1523416893ae423b903bc243c25d4363d0d928678067b81b0c0d280dbe552f2a810cb305ce28ad27cf0c53040046c7a1b2d0cf0067e034701a740cfa11fd0255263904fbc47210a5c24484365a45a0937419653ad671020bb485ce502b261546b7a60312054831919de8cf65311a19e019ee06c3034a036f824ca1fe7097505a20222a41c84e7815048a349dfc331285da45db21b510b9c515e0d8686c5433c033dc19de0d8f035c265e832ca1ac40d8a0554433505d883368c4f880222e79534416b50b58890e03189663849b05b985c71264826a146282a1866082d3122a85db21769171c4726176c85da42e316ba9057840182d211478d949989932e04008467146c850f114882ee284e822120583481b8657c657c1bd51bde8dce037581b981c6e0714448f22504c7ca9c78cb3c433c31441001103c90ef111d095f438921c4d0e28929d46e701ba80dd6128c037c81bc41bde047c491384be9517283085dba19650bcc98e9509e0d8f842784ce84378889ce27417710bd20ef6075ba1e350fec8a1f4cfd046411ed0cef467b219f50cf00cf7033f01b501b7c06cb0314a9f3c3144a8594efe1b1c4c2f280013ff09fe01eec07b615078a7d83d0c54b40e6c07ba03da01ef00ec80f6f43c801ef50ea28f6e505f829bc115c29ec03dc28f4c489820fe0949a8f5c2e0e07b153a407b094ed0eff892ca65d8527029bc0a68053202aa21f311f1e8a770a9f04ba938e92798361a6031324c1b0c0da80bb6432ca18a50c50866853c104b040d104cc5337195e432ca32d819be62c20974846b533729b65166221bc52281b0d0314a18a14e2629af113ea9d70252686c3538e819e01b1e06dd113281d900f2007b6039b03dd80f7407b403de03dbd0f4287bd43dc21d450f6085a40a968a6b04cbe6ee60ec8073653631b0d0314aa6bc31441ed00f74a6ba4ff6a6460f6c0790533104d80ea30400423ca23d9109e11c60974a99b4d99011a409dc299e02aa2148846cc14fa153c299a54cc8518941904008288159485278511940322bd8361a0629431429c4c52b0a95f05db21b0d0d8886c54363236394e3a0678033d033dc0cf8067e067781a480d32069c035281aa40d6c06c106c781b741a5e0d37035681ad40d8006e1069f01aac0d1206b30da0810010cb2a83c43302337c0cda06700d858a14d45d8048d04bf81551103c88f642152894832ca1718171c263f0cc8219810ce0a14e1eec291405dba19650c528628548b02ed90d8686c446c729c740cf0067a033f033bc0d240699035281aa41abc06c106c781b480dba0d2f035681ad40d8006b311328a475196c06120667019a40c388bf705fb017e852561a87148f012e9524015520800a91e02aa2a48009748a8e424681238103c8510049f05218266813245bbc153146d4196550788660433806c2c45d828da0aa905c605c72912829c029b938b498fc176e86594330266410c340cdf0336830bc0ce006c3436223639315e8678033d019f80be405f0067781a480d3206a5035b01b040d5006ad0359812e951d00554429f2a3bc145e9b2b0a230400448f068d840f41b511b5c8678033e198d832ca18a50c509990466f819b40d8686c5433c033dc0d240699036081a0543241001176e86595443217184ee00bb64a1a01b0d0d8886c5538e818a50c508678033d033dc0c240cce067781a480d32069c035281aa40d6c06c106c781b741a5e0d37035401ad40d8006e1069f01aac0bcca26505fb82fd80bf428a40d43816c10974856c441f02e7808320b774d41a12780a2214620800a89445cf08ad90974886f041781238103c8510042708be050b484d808d70464d3474100116eea88a025d268d8093c081e4288820bc123c6ae20800848d024704f70d50c10010cb292934361a1b110d8a86c6513b019e00cf40cf7033e033bc0d24069903608363c0dba06c00340836b80cc086294314217380cda2864141e26c2c35d6882f040f210a808502dde171c22eb425d221bc346c044944f7014ac0a50285603ae23adc0ea6a19e0ea504d803de09d547b7c2edd0cb286c3436329c74315e8678033e0177419de0692034c81ad80d8212640344836b8097486284d99019b416ee9a3615dd0bb745db250d0328c86c44314a17c40be0067a036005b0823ca8dc823d421bc444e79fe0800881e446fa20bc083423da176e86294314266410d8898af433d017c40be086120ec6a01a0cb28d7f036a0a0390c5285c6066705ae832ca337c0cda16ea176e8629431424aa844ca1c090c3911020d810bb746bf8367c0da80629430aa17c00be22d7a4fec27ff077fa49644fee3dba4efe43f614be9a0e09a63bfe24b22056092e1a208d7aa4a4d30e6841624b220c635eb04a513e5a134009a8055208e7a4fd50d248694434b219e019ee067e06b781b500db206c906df818a5248a12aa113281ef50a7027cf1387254b44fa207bc07bb01ec10f708f6f43a8a4271418a16813769086f0845939885dba65e032cc1bd546ee84ae4f40886f111386bd40fd61c4e43f681ea114dc1575437621bb40e3c2774432ca5a04394207c44949a6eb4365206c3436221b194efe06294314219e00cf4067c067781a480d3206c1036e834bc0d6a06c0034488bac3682066043381b0b87bb01ef01edca75e53b4029b81ede92934361a1b194e3a199a433c019f00f708cef06c781b741b5c21050314a18a12a5a0751513e0899409b010ed106288f4c0f7a87b04b40970785dba19650d8686c6433c019f01b1e06dd06d7018a532f018a20fdca77042e30171517142ed9286806c34314a18a10cf00d8f036ea27c82e2850d0cc4c100512be88ff48228377d082a8dce024816cf83d0a3db947f48cef467b2988d0cf00cf703619b4582d303dd84e2c8538112701e854e7014bb4e77828780f6287b04949a1b0d0d8886c6532a219e00cf4067c031c017180a780d8f036e81b841b5c066b513286288824284e91c6e871d438f237380dd406ed037a837d80dd821060e2e012b9207892934d9481ec90f6298ff050f018a10f60861902a08273ccebc12808bb41b0d0d8c8678033e0363c0dba0dae255507bd534207a187afa6eb425269b290d9422768dd691c88268013500a9c055002a90473d0d248693434a21a590cf0067a067b819f80d00069d06a781ad01afe0d9f036a01b640d540cf60364836fc4d7c86010314218a5255422651375a21bc4d121e861ede8bb7536783adc0eb407505344a64c81d5c924503ae214e020908e37438ea1c791b9c06ea037681bd41bec06ec1083012b938b80753424c09b0c3a949b2c0f42a6894c990f6e87bb049140f7807b843dea1ec120908a1e418b269602f3217e817ee148a4d7419664d7692aa48e407a1935c07a18c91a333832a447200c508629513289a2510de193207bb01001176e8659492289a3c1d6e075c429c072f00ea4a69602f3218550bf40bf702e30333830b6088e42b6010a00b608522048701d4d313e257a08008bb742f8017c8309a0519448f081e87b721ec10f7087bd450f014e1083c2edd13ee994c240b06944c7391c8852f089bd45ce99ac275b0cf60364a66f853701361083c1a490d288696433c033dc0cfc06d40364836fc21044aaa24da472219de0d8f08e4265d82e718e985dba19650d8686c6433c019f01b1e06dd0cdc236b80cc085f9061b07a8c2f349130b40c831917cc49b9113c213c46f419650d248696433c019f80da80dbf4c9b06594361a1b190cf0067c036e836b84c521982080286e606ef184e8361a1b150d8c8678067b819f019de0d1f0344849712c34705836ec1965485c925c4677a33d90cf00cf7035801b0c0d280dbe05db217694c5a066042e8881a025d419650b9265aa0ae016620a8a141a0a160c360c5106420ca70659465b019b4858c196519de8cf6433c033dc0d8606d406df02ed90bb48626433420a485db265d82ed41001176e8abe055f857c92c0229380aa2054c054f014b814be052c029489800949c2e3c9ffc373d0dd286e8037501c281c1e8bea176e86c3436221b150d8c8678033d033dc0cf80692035101b041b1e06d2036e81b900d080d2f035a81b000d7006ce0344836b80c508c4f4300817b44bc285e11207060a820022edd0ba82596426c826d8136e073203b001e541e5c0f3703ce83cf8080a05e2078f21e810f2687924283018290f228af605478277c0a1c25b3074fa794911ec846802d902d384b6805be0f1f87738463284ba4a95a11b0173c064003391dd0917e871892d1a74a90dcc86e946e701ba80e060e1e06fb0393c09fa91fc08848157514fc0a3641f1065a518ca8c8c0e06870448fe037380dd4070d03930387c221220e546550bb74eba8179917de05f8032ca96040cc093920334033384b1004ba42449a87849b02e785bbc10013c8e1e52447b2790825d41738e1448f9448542446122f83db94af084d9079799c49291218040c50862642850142c0a18050d1292295510e64076003ca83cb81e6e079d079f091950f22a0bf1196042ad0c200799471ba1c750f408dce03750194d1bbe0df608fe045200f3486424877253f0ce2215780e7a076c07cf01f780fc007e307a723df9417e232c0855a3edd1c6e871d4ab1837380dd424540fb9040045dba1b0d0d8a8678067b81a180d7c0d1f0254a92403388855e055f815800e7a076c07cf01f780fc007e307a723df9465805990855a91603ee494601d3e67124a0e25180ce221001080a0e9f42868835c40d023650975040045dba1794080c040903aaa143441ae0c4f5234a1b0d0d8a86c6433c033dc0cf820282009040045dba9291193c24ca42af02af8157e0560039e81db01f3c07de03f001f8c499c0f4e450f822b848fa07dc527202ed90bb49cf20cda224d848d205ce03e421899189e938b02990933d1ac41b0d0d8886c5433c019e819ee0692035e0347c095484a9526b873c83e4414c8126c04ba42608122012fe07c242c68840c7dbc14300c1018a20b8a04610b1b24af05db2176924f419c443cd21cc80ec00795079703cdc0f3a0f3e1232a22b8336884ca1258073c848d205ce03c9a1899189e938b1252a358829924128361a1b150cf00cf703490347c0954a413095311fc0dda114892080799820022edd492689ee124a21794080c040905df01784252686c5467b81b380c1424720c4d0f1f33892465124183d38ce2410010856903e08008bb743142313d0bda1536430a04ced0bf2042b0cdc240f82002143048908c4f4203010252394173424f49957165f06c34362219e00cf41004436002e38091216b6336889361234a1b0d0d8a8678067b840111a3e491a3848a162433c01a3895241001176e84da04db03c790a1813e20d3a8d3e469fa19e019ee067c03492406871ba1c751b9c06ea06ef837d823f8452247a620fe122623d782f32190433041c79418a86ed03761d2a9216290dce2041b653018900e0cb286c34362a19e019ee06dd06db019810cdc194e0cb29563430a2151906712798286090b124640d8f4364a19e019ee068e034a1cf58286a35b88410653828604721113c907d0d2486780347035bc0d8604aa45db21769483605a90afb2419520d11b58c5a06c3828623e685b799b48cde924682ed263990d8a8cf7068f812a90912904639e41e4e126c12ea143e840e099011ba08008bb7455f02afc2bec1ae10d728cf7033e01b140d208f7223b61b161b6c86dc467b819f80d8a069147b905d405bf215b51d7c64c91f3c313d286886d446d7219e00cf8069203632109838181ba40e3a10ab2e0f165149300133011ec84c309750a1e447905a20304a227836a21b591b5c8678067b819f00d240d1f0363073d42ed48318e7ac1824326484e208bc11f2417e053404ffa842c28041b9941861ba60d86a0ce433c033bc937410010d24869451c5219e019ee048b0347033d824dc47fa0d5886ad433c019e819de0692068f23b5835821ac50cf00cf7067781a481a3e126e24fd095f44c782e78097ca2690bb1040144afa17710ab405550299042711bbe86f04378a37380dd006ea037301bd00df20dfe038081bb81c5c071302c0a15e40af004154252017ad08cc04e50213213f90b620496027b21645097c88ee32c30692434a219e019ee068e067b049b825541b510dac8678067b833bc0d240d1f0937199c862721b5146681b5a091812a21b9c0e372d0304004270a61a8c8f420b823241001176e840c022c811680bcc996c08f30bb743ee841f5237a179a0a2228be0d24867803418343c0d8608f642ed22ed908c88b8f28d71fcb41c507e6460787da82860154c153e0551031281d8c1e3e07b507bb81cd51a6439f9181e1d2e0f7a86050301042091b1e86ca433c019f01a6c0d4f03618353820fa051103d8a8ce50c6818e942e71c408c2f040085c78172031d285d109750678067b833bc24dc84ce2b1ea2274358261c8c99442ad21f45b3a0cb4a05d431e019950a92055d428d05248200a17710df28df646e701ba80e0606e9038e881f4280417710a0089ff490e2139009e643ee0802895f425081288097c84154467921f8200a257d092604ab024881055097c84f20477a2358200210a049fc19e019ee0d8f06db10b086e7038380e1205020a1119fe0801093e0a47048b103d21930b670487140f407034a95a37380c96064d111da1578260053e832ca698d0cd006700cc106595137a32d836509940286922762527065942e0017040b84107d4361a1b110d8c8678033d019f00d820d8f0360036b80c50a2cf0c530a5f0ca722b9176f0a5f0ca919f8176f0bb7432ca8ae10b8005c102e1041f50d8686c44363219e00cf4067c03608363c0d800dae0314218a533f867e635ea2288420022edd0cb285cd0d9486eb4252685ce05cf018a10c5286c3436221b1942521904033c019e80cf80cff034301a480d8206d2036e84a881a5e06b5036001a24097486605132868c90a7a1b1c0309033383682061c4238016d40b661a8745fb810c0c4941769388006c34363219e00cf806dd06d7018a10c52a27c0dbe0f6e832ca6ca0363086604309830bd0a441b0d0d8c8678033e036b80c509b180c5306594cf22648d4116651e1b9c07090a1305c40467029f80922263a176e92690cb3061802b88b2f861786288617819043394186831441005203a257e080286f946fb237380dd40ddf0374823f908e8105642ae8a37125f095f512118ab86efa1bc51b9c06ea0373038dc0e261048296d09f744fb226f809bc45be2090a13a438ea1248b41c1a750cf066e211dc11fa0bb8865a471b81c980bd68c7e0ccb057910dd05dc432d238dc0e4c05eb4332a17b00ccc657a08c41316176e861542f3243d46cfc1001176ea21e426d026d80f280f36027d285410d7c1965440e220d42528885044228cb7032e81f6114bc864620fa87fc452f1232910421530153c0a5e42b1217210fe8882114bc052e0f1d214342f30c9e10af08801149c053810b9087f50bcc1d9043e6a1f843070659465b819740f06852e432304a502de886c120fa999a0fd321e850f823efd0ed4100543da841443b521ea10e6a3e7d0ed417710bd2876a42e421dd10ef88784439a8fae10ed878d83cb0876c3bf414e443b61e120fa8078a4297217982528875916fe07d442d121d347d701fe90b4487410f2c079c42d121ca429c81f550b4487290f9c0fbe42df21834252886c10e880fef083ea1b0d0d8a86c64919219e019ee067c0295814a01b1e0d3e035c036b80f8a87c94314286780fd28afe50d2857e83d9a168832ca1a751a7c8678067b81b140dac0bb642ed27928314c1001176e90a445fb0217c0bcc85f409f52193090a873bd20908e37438ea37380dd406f506fb05af908341bb12d547286176e958f435821ac50d648678067b819f01b1e18bf069f036b8329c179a0d802d7a42e4216f43c1a14b82b1e86b04358a19e019ee0cef4267123205db217690cb299ac103b284f093241e2520fa852e2465065950b4214b824640bb642ed266b109f46ca40c52a162491921530153c85620cb28bb642ed219a0a35c12cc0968214342a602a780a5c052b35d70e37039304120889c15702d7c93f70cad19470d87069d469f219e019ee06dd036281b583fce18a2176e997e02f3218a12292363e0cb2923205db217690b9219e5503b219e019be42322090845621970d3e035c027dd13ec993608010400468f834f8095484a944fba27d9083a613e0dea90f842490cef467b219e019ee06c3245305dc437aa37bd0df0966246e701bac0dda0726038281c942212050044ffa6644657c33bd19ec8678067b81b0c0d280bb642ed22e38173c41d2080291340bb905da45cf12b782d2922a8c6884018cc5040082a4866582ee2831441fc11b24cc609ff8381a1c111b9c06ea037c81bc4a354257d0cb486e64374a1bb11b9c06ea0376838780e440df6072781c78097c91fc088485a040a90065542aea192c14fe199641ae04ba434921a510cf00cf7068781a3819ec08f64f5a9e5290680176931cc86c64264019f00d12794a099404cc3d3906c34362a19e019ee0cef034919c785cf024d8c58c443c200438dd0e3a8dce03750377c1bec51aa0b4c82f60cda194e08028a1f0457042ad1c6e871d438f237380dd406ed06ef837d80dd811fc047fa417d055c1d890c201df208cc10564136257e0ffa8a6f0f5907504537875c830404f982e7066085dba1965196c054305cf85aa1385005ed2a6d07124389a37380dd406f90378812f923f865d22ad21e66137e207a09d6179a0cf0067a035281aa0ff443339028c19650d8686c54363219e019ee067c06c7836d81b5c10820329a19b431446ca0330427fd09e604f2274507224e0987248557851d850f0508832ca19810dba8dbe433c033dc0da806c908e4065440c5298ef31d3094e451f05549014a2a7840aa85ce02ed23c7d0244257d0df2070d025f2152029341c0d0e0a8dce037581c980e4811090cab204824050bb75020a17800bc4813a176e8c4f45f70629832ca8120176c9dcc42e48806892e41b0d0d8c8678033e033bc0d12125c3c8f0bb7432ca80c4365212024361a1b110cf0067a06c781b74254406e10330251941e3e179a176e865942f2018b00c5a12024361a8038ed243c7d0124347c0d1204aa44bf88f6832ca7fc8402020190fe522ed90bb4925c42e481738249633da176e86594315818b00bbc05e0032e0803108847f2e0d869fdb433c033bc92e47fcc3fee060a100384970fe5c33bd0cf28678033d0343c0d6006d40369818a124f40bb6430e2130c09880479428205548fe52194924b898720db304433f9506cd4367236790cf00cf7033e033bc0d100690092e1fe382888a2e832ca2ed90bb485c9249108f64ff0025fc4a74100111ec9e52445f010ac40f410010d8686c54363219e019ee067c06778347c0d1208f64f29222f812fe081e4215894e8f2802ed9254884c3068fa23d919ee1a223eec85b20fcba168c3d4e86e646e7a1ba522589ca106e701ba00dd40712039101c841c9e1109032c255d80c621eb70fd507c090e6688ae0e570bb745c7012240954868e468f2347d0cf0067a067b81b741a5e06b5036001b840d6206c50f93a2f782d8410013f14845a0399a22b82d9c872b4e50879491cde86884246014b0ce347c0924b204890901279240d8a9ea7467b81ba522589ca1068f81ba8129e9f0d4727812700a5811090abb07c1820022edd3d1e85a30dd6859303e049eaf4d9482e380d8686c44363219e00cf4067c067781a480d8206dd036001b400d121e52447b24ad8117c046004bf82079378e1b75021586efd17bc48e2181c11c846c7a1b250d968678067b819f80d1c0d2e035801ad01afe06c30370036f80cfa1f4042d19bad8f87079610dcc8dcf4374a4edc22589ca106e701ba00dd40712039101c841c9e1109032c255d80c6218ff0dd6a7c9c3e048e5e422b072b85c7010010cb28b3f02d0818903e2a05b042b2015b115fe8416020e05290098a864e429e819b033041965098204c00335815510cc086710bb1052e025527c1d0e5697b5424607284737c10013e04890f23fd075d429718de820027b390d8686c54363219e019ee067c067781a480d3206b603608363c1a3e0689025d247203daa85a30f29223d9256c04cc0264011a4103c841a0f7007b8c129e3bfa242a912c43201d77845785b390dd2912c4375019001c9e11090abb0253c3af41e0a2c361e7f4f53a24d8394204a942961ea98f3f07abd3d6204ba4349219e00d1c1eae0f53a1ba522589ca103750393c221215760f5d222b80f469eb80f49075243a9a14b0e78c14a40a581f06080084a94255210acccec794d3d5a7a823d1e85a32527052c0f5287a9d394207a3445707528b6705ed43a84168c3d44176a0bda313e099812853ca51e990b6705ed43d001d423ca484a9491686888374a44b10dd406400727844242aec1e8e0f47a168ca37c586cf3fc7a00173c093602ed212a50b40068e433c01a640d6c06c10ebd01e91115c1d4e0b46499627303bfa23908d8f436421b250d968678033d033dc0cfc068e035801b940d280dbe033e812e93ca69bad42d1818880baa1e624295814b83cb09ca103a9211583c0c19653caa865942a5819a80cc086724cce01900225812150bda8e9e846f935e82aa215189afc2e782ec4168c23d42738282c1b0d0d8c8678033e033bc0d12791e0cd0499209601226023d223d9344a84c32f9d0aee0b7304c80234866744a7c1001181e06030f1ba102c0818045907479d648200276c03b621e2d4206810380902048204a7a705cbf6410013b8c1dce0f0b21e502fd88d8f4365a19e00cfc0d0f0347035bc0d86067d047b21769176c9d7e04a7a24dc16de110d103d04004eaf213640f2a079d020283c790f409293453781b0d0d8886c54363219e00cf40cf7033e01a480d5206ba036081b480dc80684035e0347c0d1204ba4bb3811e911ec8b9e02360132008d604cb03c9a6399161c094f43c8a14b00a1c0a8f04ef81e4939421dd04eeea19000b74867245a7816a00c40058c08c904014a95813f5084004154218814990e1a870e46e701ba00e440e4e224d061c09c90464825983c7ceaf41769176c85ce0261823d928e8343e08008bb7455f02afc0bca07cd0203010240afa8d6f435c219e019ee06880362811e911ec85da45db21330098640121e6c758a176e865942f1817900c56062c031681978197c07783b4b0b8e2de31d934361a1b150d8c8678067b819f019de069203608347c0d12047a447b2689420e88936026605ba820021769176c920205cf041d1244c0692434a223d90cf00cf70347035bc1afe0cf60ebf02d79129e841c049b881e8200216a4091618a00afb0b9e02a1068d816ee9b5415dd06594bf62363d0d929c40433c033dc0d86069406df02ed9173c05ce253f06594901124e83c2a11543aac65b4bf646eb4bf641f740fd2907d48de97ec898625fb11b1e86c9433c033dc1a1e06c3034a023d93aa484cc0bb512bb0975078c43d72115475b4397908aa1cae181c0604030481fb01cfc079803b719668e9481fb50c120c0f0bf623d791ffe8d8f4364a1b2d195c8678067b819f80e448d0f034701a500cfa0dce0373055d40f1a9c404e9503add3a144c322f86100615ec1d260e90878d8e37248550c1006e64ac60fff8e8403d79115c16ce475ba1b991b9c0722065703ffd21049c4046c7a1b250d968678067b819f81a1e068e034a019f408f488f64d1299088304047211ffe8d8f4364a1b2d195c8678067b819f80e448d0f034a019f41b9c06e60bda83add32e66d2e095292a4026504ba824e19b4824e04a98bf504018e6385dc877fa73a90a700a6e1ebf07900e148727c3958073603de071b00f741ccd43da03dd80f7a9cdc0e5e07b182ee21570156c16be437ca37d91b9c06ea038181c880e3a050044ffa32bd332219620bb887a6039a03d7d0f5a07a34e5e215702d7c86f946fb21bf11b9c06ea037681c880e3a713e38d211090e2b071800bb886f50391071710cb08df6437e218f80c7806ea037681c74c3b471b838e01c720e3a03dd81edc88af090aa1e981ebe87a34374a459ce2b43ed90fca0f4f44578100512be85dc42b10158c0e7c076d07cf83ed91f7e07e107e72104c0bd00f4f43e1a6f240b048712438a21c551b9c06eb037681be40e02072606f781c900e0c16be0884812b912bc86584248828dc097c84a1238d07ea445787ac873fa22bc39a41d89115e3b7a1ebc88af0fdb095f425e012f4e1941c991c9e872846e701ba80dda06f5037481bf0e2e437380df20e370e260100512be84ae44af2124c092249760bb886e64376237380dda0722038f0679c32c44e602c361ea20df086ed33d30a1f0c37852ec7ef43d7d0eb887fe03f923fb9143e10c221390d8f4364a19e019ee06c3034a145483a503bd80fe28f5e475ba1fb51ffe8a1f29770eef03b321df12a9686f5437c237380dda0e3733d31c031edd0bb745f713408647135f848f85ad82ed22e780bb48bb642e712a2820022edd081a040e0240812080bcc84a849f90d8f833c01b0c949c128425f437380dd606e60382921c82e7019080ca685ba4b4d06d98dd3065982fd02fd85bb41001176e8abf02b085b8820022edd379a8abe055f815840bca0e7703b5010180812078542de81f9937c212934268813480aa411cf480221a4d0d2c8678033d019f81afe06d90361036fc37a405b84329218cca35c19650d8686c4433c019e80d8206dd036006f480b708b9e02e704a880cc086330b59065943210327c0cc085c60b590f1f0dd186eb421046df61f9c85bd0f0d065942e68173836ea19821dfc85bd1ebf0e5e42de874b85dba17990c2a0bee189f075d42de8ef78dda023f911fe84750239917886efa1bc51b9c06ea0373038dc0e085c1e0cb28d8f4364a19e019ee06c306df01769176c85ce26bf040042a90154c0e6a1b894240812080908040403aea16f41dee908243028363d0d908678033d01ad01afe06c202b602d790b5a8c9f02eb05ba88e7a1a490d288696433c033dc0cfc06d4036c81b241b7e1245077fa16f43dec19650b9a1b4305d7a4f990b8c5582176e8659465b01718176c86c3436221b190cf0067a033e033bc0d240699036081b481a5e06b5036001b840d121b53025d22e7836641b5402f3217b428ca8c4f42a58187108d6133a24682ede176e8659429e851940bcc9b2f45f703338627c363d0d928678067b81b0c29748dbe3321061228f1061802ba0b2f85dba19650a1a06284314a19a40c240cce02f3217e817ec1b2f025d22e7816ee84c80264861a023d41001350e897f024691c28d1b01278d06c6bf4a1a42edd0cb286294314219a00c240cce05db217990d8a85fa067b9b0e832ca32d80c28145a0c530bb7432ca1b74332086604362a62bd0cda0cf702f8036d832841b51250636ba08008bb7432ca17380cda0c2f02f3217c40be005b0448f01238103c9a36097506d446d7219e00cf806c602ed21738173c4a8a34180bb64a1a01b0d0d8a8628433c033dc1b1e06b833ff0bb7432ca698c176c94340361a1b110d8a999a0314a18a10cf0067a067b833bc0d240699034e01a940d5206b603608363c0dba0d2f069b81ad40d8006e1069f01aac0d7005100955068c9357085ce05cf016d40b680660425d251940c280cce02f326a1d17ee048d0291841e829842edd350604ba4d5086ac00bcc8bf602fd0b77820022edd0cb2946502f8817c80be0066042d8219b4091a0b77440f2217c09f4565208008bb7432ca6a440cc08c2f02f3217c40be405f002d821234103c842e049f013e8298410010cb29465030a03338350e848d040f241e8127c14c2080085b04262a10702b641001176e86594d380198128ca0cce02f322fdc17ec05fa05bba68d8093c081e4298213e930d8041d0b610bb7432ca19b4185e0c360d1b0179915dc05f205bba12780a6089de09f5040045dba19650b8c0b8e02e28683028d605da4361a1b110d8c8678033d019f0315e8cef034901a640d6c06c106c781b7419fc06840344836b80bba04ba4955019810c5286284336817c40be41a36040f22bb80b708b7745a781320107e847a08c70400424e81339085a2dde08008bb7432ca422c33f805e64617819810c280cce02d6216b9083c15b2080088be04bf820790856253e080092934361a1b110d8a86c6433c019e819ee067c034901a101a3e0689025d223d908f484c80d00046485770b778cfb017690d8686c54363219e019ee067c06c781ae01b5c19ff0c51041a129f11dc214910b20c50057e85dba17c40be016b20bcc8bf602fd05b885dba19650b9c0b9e0c82051d80afc8afe4314a18a117ec05f10334197e82ee259890c78063e30ed06dd32630bb74c95219e00da806d90314a18a10ca8865342f8017e8cbf4641016de15fa176e86594361a1b110d8c8678033d019f01b1e13cd4370836b80bcc8cb60ca0014f0a32c347ccce433dc1a3e12aa080099b4492c824dc103c848b025521a391a3e8678067b81b14940419650dba13cd42a286608254a63990d1c8d1f45cf01738c81419e00d2412ea0cb28cb6328104004361a1b150d8c8678067b819f019de0d1f0344812a923fa08f6420d081e891e9247824484ba8361a1b150d8c8678067b819f01b1e06b806d7108d82fa953b832ca2ed92492176a0d8c49f209c804f30bd7087e25fd0bb7432ca18a50c509453030a065f9185e0bf60330262d0c29c2edd0cb285e64c74a363d19be4f3a0c260614239b05c828d716790c53047611fd04004a4c0594511ec96b5023011bf847b2363d0cf0343e0974866a026685548cb0196285dba1f6820e2926c0bcd053831570b37133f05382d7b0bff0bd706594330218550dba86781b3f059842eca44e435f419690e4c07292a5d158330b718ea0d250bb7434e81b5013ec8bf70c510bb748e7a4fd50d248bf731fb18b40cc10bb64a1a01b110c52867a03680615832ca19a00cd4062946d7251d90cf806b20363062cc2aa42bf90afc885f041f081e8c388400832ca198124c88cdf033881310221818a20dba065945db21769323206604c8e92a285dba367c0da806d90a3b8629841f0afe82668333c318891b70ca90659466f819b80c5091ca0ca70609030407ee834921a510d2c8678067b819f80da806d90364836fc922c133025d44a4d0d8698fb24650d6f435c219e019ee12a230db052b029407c1833c01a744fb419e019de4982080296bd0c55a41211c6e871e46e701bb40dea06ec2cf90bb742f90184813ee98bf433c069d85dba475032cc33dc364c12a52f9a176a083a207a0b4c045604af223fd2c9a37ba080084810241025383aec1005208a08fe46efa1bc51b9c06ea037c837b8095c915002510415820022edd0da886d6433c033dc1b1e0d3e02f3213684fbc19650d6206d602aa219a4314c2edd0cb28d8f036e819812b1e971c4358a17c819ee0d3e13ef06780dbb04cd0bb504980b7605da82ed21b1130b01b1a094008ef133f040144afa17712d6c187f04af212b909280492020aa1280c46c15cc40f417710dea86f846e701bb41c6e0726039284424195e9175032685eb82b705eb8246881e83540a2e8487028b83e3419e8bf6c12f90df28df6437e237380dd406ed039101c740e501109032c218f418ee61da0bb886f5437c259891b9c06ed031e831dc1c6e16b90bd7042c103d13ac0d2506c3433c0cef821e155f82b2858d82d28184091641b145db41001107c138a0800841809c304004361a1b190cf0067c034c81a24099c84794214126b828b228b9083a1386080089f6420c04f9833d019f00da00dae030a862986b781b0c0af8858a176d042e103d086e082b11b4080117e642688134809a8055003d98100130648730075f03cd80f3c040508e7a1a490cf0068306bb81b0c0da80c4f42308186827160b1e42ca8baf82002608d1cee076a03ee81f88080c04090802219e01aee06d40ac9a313d0c344e2e30428e8f30170bb7432ca602d0c56062c031681de020e886924349a1a510cf0067a067b835dc1afe06c2067b010010b8a594a27d4473e0cf01a4a0f6660221b1e86780dc117f545dba19650b8005c102e185e9c5d7c12e90d248694434b255c90cf00cf7033f01b500dc006c906df93d785dba17142fd685cd05d7a1b112bb497d32d5106c00b5d149b176f11bc2fd1089f0225041582e68baf82b285ad820025afd2e3417ca4206810380902048204b7025bc2fa08a9e0be602edd176c86c44aed25aa12378867a02f701b84335c5f3009508bb648db0d1f85c785aa093d45ec9096404b3025a017201e3e5f02111e12aa08a0044b082b049c095117af05dba55a52cf415da4b54246f117bc05ee0607014f4ae9c100508a2044c082b17ae43e681f742e4249ea176e86594bd0a17000b860f36083ea46f10d8895da433d02f780d78163208008bb7432ca5d5909b409b6039801e50080a040805df817882ad286c3436221b150d8c8d8e4b54219e00cf40cf7033e019f8196c0b8f034901a640d0806bc037081a041a3e0d3e036701a241b5c06b309c9212e90c5285d00bb185dac0f408a5f0607818cc0cd6854b049b012a5099c846c111f0c9e030525d982cea59fe0a525caa08860af702308b1f8297013e108840461058fa2c790b2c175a42a594728335a15510b5604c9095107b305dba19652e72167a0ab4a1b0d0d8895da48de25aa10cf0067a02ee82f780bdc0c0e065b02e3c0d240699035e0574d272484ba42c62152c25c8059628e50400422c822dc2e5e49ea0cb286be036e819810c340b9f0b350bb74aed25aa10bba0b8f278b040045dba26d809b80794079b012e90a84049a0a4106c44b54219e8171e06bc2b27158f48e4113085dba19650bc605e40315818b00c5a065e065f03a3c0ef005de02f0019702d96169f0b6ba12c00b905c02080285dc42870140113fe84f1027813a282e6849e9286806c34362a18a50cf00cf7036081b380b74860a424e014b82dd41f2a0912120242d721b110cf41b020d86969a0b75051e093d250d00d8686c546c72313d0cf00cf7033f030dc19de0d5e068f81acc151c126e02aa21300255449e90d868678034901b0420e885d0049b05ba837c84be8200a1150113c105614be0652436ca36d90cf00cf7034901b140bb48bb642e80172025d41714b48c49344afc48550dd896aa2d6d14730cb3065a439281ca0a53c5ad02ee422fc47b41b990dd8957f4896237380dda0676032481c880e3c524a0dda071e209116980cb3065942e6849e90d868678035f01b742ac02cbe0b9a0570093d216e10d8686780d8304de0a7d06c34363219e00cf806dd06d715c0829f05548b3b25a2d2b2686bc433d01b105db43c7c1eee159705dba18a528a613bc430190f68375037d825f440d42ee41b9820ac1594176c93ba163f0415424a095e8b3c166f8b058b1e8303046f0ab4c3c7cb39c12c02b0011862b3096192cd90e5e453707338aed156983c6214e07ff42edd0cb2964e42f1818ac0c58062d074781de0b2e425790dea86f846e701bb40e4c0725222715a6020024cfd0d8686c4433c019e819de06c1036005940aef4498023d4562c2004123893dc592099fc1ba8378c3979115e1cce0eba88af0ec30bb7432ca1b0d0d8886c54363236390cf0067a067b819f00cfc06dd034201af00d8006e1034081a241b5c06b30ac30564c189e958f0aed21868181c0bde02f701631163e858502cb0198128ca853d0b0e8100108c29507423d2203c22441001083416c2115e04560ea1040045dba2a782bfc84030202010182c14160c42b5830380bdc07b32ba715da267f11c30dab040045dba19650c56062d02b5017340bb286c4433d01af00d80562a0f6615fb4ad3159385dba19652bd484b90747856191aee86bc435ea568d0cf0067a033e017b80dba06d5037195c18aeda1001176e86594316018b40ef0133f4361a19e019de06c1040f217340aea16e2275c56fe176e86c34363219e00cf80d8f06d7159c8ae6816310d78867a0362041f4aac419650b0a13db4aaea19e00d8886c6436e819e80cf806e106d7019ac2ac0313e176e865945db21b0d0d8886c6433c019e80cf80d8f036e81b000dc20dae08e40313d0c3406180a9b22f780bdc146502d621708330443d484141af10cf406c4267f0bb746bba1af10cf0067a06c781b540bcc8618189f0678034910068314a36b90cf806c6267f05230a61040045dba2af80ac016320cb2853a053b055489cf0cae82b502c7d08342d7e0c70053c145d0400422c822dc58f413ac09d22a3a0a78145608d811ea0cb486e64374a37380dd40722072781995221254b20c9a459608028452022684158349255a00cb28692434b219e00cfc06d406df956182e69546833c01850880c17f909d804ed151d05da45cf93e98314218683304110440f449b84fbc4dc02ab091c84a61218689f4c2edd2a62861a030c018802a8a8659484121b2519ee0dbe033022e3c9d74100512be84850243012b43af417142ecc54d917bc05ee0a63a19e01aee05c526a1040042a1014a4a9d418002f5c12680a4484ce421604ee85dba17990c148d8f433c06cd82e2817650ba052f20cea1996143e1d4618ee19620e06947f0e0b040045dba1b0d0d8886c649c9219e00cf4067c05cf833bc0d2406be06c781b740dc80d2f0344836b8189e85ed099da179926e8846a023604ad817de0588040f212e911ec86724417933e820022edd0cb2861a030c0188029c686c3436221b190cf0067a033e033bc0d24069906c781b740d7806e10344836b80bcc8660497ea2e3c117e12b6023005195103c847a425d24b900a960428099d0bb7432ca533c0bcc8bde02f70531d0cf00d0f06bb81b5029208b8f02e404e2d0cc0846c023ca4b08117e4bd21b1e86c9433c033dc0d280dbe0a500521ca45419650dba134e033022e3c9aec363d0d928678067b81b501b7c4d8e0b9a4e220b4c48b20d8614ae176d108208e40f5f8200a1771206e058442c1a17ad15bc057a082b0bb7432ca367c0da80c4f42f69499899984798332a44240c9232be080285dc42bd02ffc896c11b0256612ea1b5c867c0363147b83030180c2f3419a030ac472122d24982173e05da45db21740951419610c7a17ae176e93db0627a16310c300bde0bcd065942eca2e3c9b04343c1aee06c3023ca118025aa8618031012e486e701bac0e4c0724224d05da45cf81740a3b431bc335c433830ac1b512868867825450b9f0cc10936099d0c3602a28a0f82ed248080b8c51ae0b4c23fe251c196623f8427227f885bd03c0223b83c442edd0c2413cf0c5304d102690134c200886780340035bc088c15f60cb286d44a1a219e0171e06dd0cc111cf0bb5061327ed065942858154c0bb48cdf030e219810da6867a0dbd040045dba1b0d0d8886c5433c019e819ee06ba06c781a100d7806b80587017990c26060602b30163915fc882e08c306d446d7219e00cf8069203630473c5db42edd1aee06c305db2154c239e8694434aa33dc0cf806c906bb01799161c061302c622f78314c19e09324184c0ad21632282805da45db21720171e5032176e86c34363219e00cf80d8f06d7050042f342edd0cb29264433c01b50280205e64364a33dc0d280dbe24c306060309862682e41264835c015942be41fa111dc3dfe0ab811fc432aa4e7837cc1818314c154c239e93ea0c5106780d1d0400445b81d011cbc85c5026984f145db4452434941769176c85d027170bb742a98473d189e8628434a217b419ee06c90bcd04cc0a0b0428103d06c3036a017650b2a313e176e86594627a18680c30066049c5817990bdc19ae0cf04f1a0cb286a0035101b740a020660461b0506836185da85dba1b0d0d888678033d0363c0d7805e643098b1e83618bb6858f2470c36243ed9115c1d5a0dcc86e94376237380dd406ed03910393c0e3c4eae21048d8f489c8bb682ee21969225891090326019280cb085eb463b0665820aa13942f5c1d39115c3b7a1b9c1c8a0f7407b4077fa1ef09c9c14383d844e541e1c84551d5d08af04570e9e826c1123832ca1b0d0d8c8678033e01b741b5c4b2a0cb28b8f02e4127285dba17650b9004ba434921a4d0d288678033d033dc0d9a06d406bf01b24189e908202f6816200c1485f8165f0bb7435f0363c25702cbe176e86030303017991b1e86c9433c033dc0d8606d406df04d8d0c344d5e0cb28c4f430a04cf03304171833041278267417650ba00595058f235dd0cf04aea176e86594303017990d928cf706df133d82eca16542c6419650d2406dd033022e3c0bb285d002ca812e90b1884c2035ea19ad0cf81b8e17de19ca0b9a17660a96131623a01982173e176a176e865942f6818500bcc866042fc02e7c59b41001176e86594361a1b110d8a86c6433c019e819ee067c067781a480d7406be06c781b740dc206ce0344836b80b0c1082023d24ae5105c0618030d01880103c860a4330210a80bdc059842e8012e9254404c20cd7040045dba180c0c0c05e646c7a1b2d0cf0067e0687819f408f2847a4417010e840f42edd0cb28618030d018800bcc866045ef02e3c58fc10010cb286800687835dc08f48448421504b900bb28b8f02c4819810b3086de433d0d7e85dba19650ba00595025d21a510d2c8cf7033f01b241b7e05e6433022f78171e16320cb292c845cf8174009748692434b219e00cfc06d406df8313d0c2819820bb2858b02c48313d0b34929e0da906dd46df219e019ee0d0f067b0497023d4130c5db44a885db44ab85dbc17e02f342e3825d4100108d4046c242f0659430d02cb80cc085c90bb305994627a17e00bda179a176e86594314218a50c30061a24cf0bb6426084aa832ca1a480dba11ff097506780d7d040144afa1c490e288dce037581b980df20def08628415832ca2ed90bb48b8e02e302e780b9c49ca08028ade02108161112bc871443758def8687a1a250cf0067c03630480824fa2eda247a12ea0b8c12640bb50a77098b05cd0bb50659490102ed90bb485c602e802e7c09748660434b219f86dfc44f0200412e9200e1b26105c207a24ca12ea0c320c3602f32184833042e782ed419650d2406dd090004ba8200210e4087c207a218810560800843d021c081e832ca33bd19ec8678067b81b0c0d280dbe090102ed90bb49201097504d504d704be867b836f83304171819be198209748489095506594841018a50c5086544329a33380cda1982080084aa4254a122c0932207a176e85b042f7017990bf00bef16ef06c3433c0363c2390484609528cf71a3f05bd026c041688efc1a50240412ea133c12ba1a1e8689433c019f00d2448120ada05bc0b090ade027181254213410050a0089ff4271813c820ac12e9117c207a080284530227041585c704c585dba1b150d8c8cf7033e034f81b5c09f644fba18a50c508bf702f905e6825d21b18171c2eda0b8c05d10cc105c90cc1081e449b84a984afa1358135e12fa0802895f48f48409509ac09af08bc012f90df28df646e701ba80e2c06e902c922b7820ac10051bbe86f046e701ba00dcc0e2e020aa2b7808cc164a080290450837841582b9857e887b857e8477050982e3066b85dba19650c320c3602f3219810d928cf71b7d0b8f176d04d1026904ba82f3230bc33041951236e1b5a0ba012ea176e860422a3050044ff2143827b419e835e411e511ec884f103d04ba4234881e889c8d8f8361a44e0363429f84c741b150ca68cf71b6d0cf70d8b0b9e097504f9421489f7850f8500836305da82c2237383894100512be85dc432d2317818be063007ffa3e390f9691a10257245804af410050dea86f6437c237380dd006ed037301c300e4a0415432b2124c0ab01472231c86f546e7038dc20901ef6080284ae44af24610082a849303e0a3e3d22a091062091095f4374a1bb10dd406ed06fb01c78209007cc47c7a1284092212fa0802901f12bf11252091065a488481961195e8c7603258665820022edd09d604ea02f3220790d96867e0cfb06ea0727910982ee21bb122ba06ed038f05eb825081244092640760cb486e64374a44b11b9c06ea032581c881c9e0665463b0658886304be860705e684afa12b912bc84a1024804be84fb244e827cc19e036a4169411dc23fa080084d302aa21ac10d628678067b833bc1a7c09f6443b021fc40f4106040f419e0361c19e00cf80d8f06d710c382720138c0bd684f4082b06b24314a19f06d7410550dcc86e946e701ba80e440e4f08848caf871ba4324257410050bb8911002de8140121d605eb4272817d4082a86e64374a37380dd4072207278442432c4105508ca12fa0b7a43b610ee0440103d041c0afb0dae42aa219f03594196919dc06760ccb101a0e3b0c6e0517243d032a419e836d41b50314c138c09c843f20dd41c760b8a2eda082a85eb437621bb438f4373871bc33dc35c417990cf0363e0db4867a0d510400440f2111919de86780d0110c821bf06450ca7040144afa38dd0e3a871e46e701ba80dda0ddf037a837d80dd8434e0802895f4381a1c110e0a8dce037501bac0dcc06f90378837bc082a84ae44af21084866419e836ac17c032a412602574124083fc25791c6e8dce0deb07034819a373837cc12b9094012fa210c2ede08028ddf4378a40651b9c06ea0373038dc1bdc07040855812b912bc89ff4211810d020ac42a05dbc185431342edd0ca88653431a819102f341771183e060d0bd70afe42bf215a00ae4179a08008bb7457f215f921340bf6040f215a02f341690812c16182cc42edd19de867d433c019f81ade06d40365815f90c50862945fb017c42f34422c31441b5031442edd15fc857e456702fd82f3418a10c528618030985e685dba18080c0a179a097c899e11ef065942e0017042ecc2edd0bcc8bf7027d227d90a56138a0cb2865e065f04ba83f481f4025d4100520c8095e46f7237bd0dd406eb037881c5011fe84220b09040142108109011fe904a0b09095f447fa23f9119c0472097d04014827812b91bdc8def437501bac0de20714047f210cc2c1c100508640435047f2160d0de286ea0e2705dc43070182c2f5c1b990dd28dce03750377c0dea0df602572257912be88ff447f21318133c12fa0b4c056e0b090c1e030605eb8200a257d0e088705437501bac0de20def025722579086404a0047ba131825f4100512be88fe447fa11d008ec0466046701055097c86e943750df682ee2377d0de28dce0375038dc0e080500427e22ff8183e17ae080087a507a701eac103c84ba467b233dc34a41ecc0f7212ea08008cef0349020790fba12ea

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 14597 18692 == neg 13 ||| pos 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 86 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 13 ||| pos 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 86 ||| neg 96) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 14597 18692 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 13 ||| pos 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 86 ||| neg 96)) (b13 : f 13 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b86 : f 86 = false) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [27, 44, 65, 85, 87, 88, 97, 106, 113, 128, 172, 193] := by
    by_contra hno
    have : (neg 13 ||| pos 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 86 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b13 b22 b32 b42 b43 b44 b48 b53 b56 b64 b86 b96
