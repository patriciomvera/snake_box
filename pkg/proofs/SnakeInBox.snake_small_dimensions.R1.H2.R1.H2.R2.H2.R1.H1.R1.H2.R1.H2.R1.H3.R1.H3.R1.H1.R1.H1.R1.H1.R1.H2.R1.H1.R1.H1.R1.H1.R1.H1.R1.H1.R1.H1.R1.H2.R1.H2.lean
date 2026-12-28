import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 81922811273347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108312969388163)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 110512261111943))) (.fork (leaf 110512261111941) (.fork (leaf 118482109704489460334379140) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 24740957888517)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 119690002524450360552145028) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 43433863667727)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938911367) (leaf 113811198828687))) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 44531361898509))))) (.fork (.fork (.fork (leaf 44531361898505) (leaf 44531361882121)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 117110136348821) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 30238650327047) (.fork (leaf 47832447049751) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390))) (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 31337759301653))))) (.fork (.fork (.fork (leaf 18143619768329) (leaf 18143619751945)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 10671579275) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397525) (.fork (leaf 86322065875085) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454295) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 1368103) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447385737)) (.fork (leaf 128104984289417) (.fork (leaf 128105521160329) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 1417261)) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941))) (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 59927477723149))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 61027123585067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751766697)))))) (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 64324987412501))) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680295) (leaf 65425170161715)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65424633258007) (leaf 34638307581975)) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 139101174472877) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 125907840311429)))))) (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 40136939708425))) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 99135754527527676485877828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 110514274869385)))) (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 100344827939109294114947140))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 121509793849541) (leaf 121509793849485)))))) (.fork (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 52232238784583) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 113813078204559) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))))) (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)) (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843434513)))) (.fork (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 114912858317001))) (.fork (leaf 123709085573325) (.fork (leaf 123709085573321) (leaf 123709085556937))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 51132995624981) (leaf 46734814781461)))) (.fork (.fork (leaf 64327135158293) (leaf 51132995510293)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785941) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 52232641470487) (.fork (leaf 65426781003847) (leaf 47834326425623)))))) (.fork (.fork (.fork (.fork (leaf 65426781003799) (leaf 52232641372183)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804116164759) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 66526426882073))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 1810525) (leaf 68725718556749)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))))) (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664186958))) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025212113) (leaf 123709890961569))) (.fork (leaf 141302345441489) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))))) (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))))) (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 70926084186217)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 70926084186193) (leaf 70926084153425))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533)))))) (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 136905775440087) (.fork (leaf 151729562424653919393988790) (leaf 151729562424653919393857718))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615675)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459))) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980598971)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067180221) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))))) (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4276503))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4325663) (.fork (leaf 4342047) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4309287) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4325687) (leaf 4358455)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))))) (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4309319)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4325719) (.fork (leaf 4342103) (leaf 4227421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4260199)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4292991) (.fork (leaf 4358527) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4424073)) (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4473239) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4473287) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299)))))) (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424153) (leaf 4456927)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4456935))) (.fork (leaf 4473319) (.fork (leaf 4424173) (leaf 4440557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4473333)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 14362001427) (leaf 14362501206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 117657945423896) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 11677425710) (leaf 12550783022)))))) (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 11677884462))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 136351522422836) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 117659958689846)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 117661166649416)))) (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))) (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339)))))) (.fork (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))))) (.fork (.fork (.fork (leaf 16644923512) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 37850546188)))) (.fork (.fork (leaf 37984780302) (.fork (leaf 38119047188) (leaf 38253281302))) (.fork (leaf 38656098346) (.fork (leaf 39193231434) (leaf 39327498320))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39595999320) (leaf 40133034092)) (.fork (leaf 40267268206) (.fork (leaf 4964915) (leaf 5046837)))) (.fork (.fork (leaf 41478251061) (leaf 5128759)) (.fork (leaf 5128809) (.fork (leaf 5145195) (leaf 5210681))))) (.fork (.fork (.fork (leaf 42820592185) (leaf 5227125)) (.fork (leaf 43491762747) (.fork (leaf 43625996859) (leaf 5390985)))) (.fork (.fork (leaf 5407371) (.fork (leaf 5472915) (leaf 5489301))) (.fork (leaf 45639508545) (.fork (leaf 5571231) (leaf 45773742657)))))) (.fork (.fork (.fork (.fork (leaf 5653161) (leaf 5669547)) (.fork (leaf 5735091) (.fork (leaf 5751477) (leaf 5817021)))) (.fork (.fork (leaf 5833407) (.fork (leaf 5898951) (leaf 48458424905))) (.fork (leaf 48592659017) (.fork (leaf 5980881) (leaf 49263829579))))) (.fork (.fork (.fork (leaf 6013653) (leaf 6062811)) (.fork (leaf 6095583) (.fork (leaf 50471936591) (leaf 6103631)))) (.fork (.fork (leaf 6243057) (.fork (leaf 6324987) (leaf 6406917))) (.fork (leaf 53290852951) (.fork (leaf 6513241) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2fc98af8877c42e622a490b844af2615e6165b1ec848f263c4a164318e44b726150617c29ae4ce4043dc61fe89ce4c247478120c5298e4c247412721dcb05e582bcc3de6159b0b2d8786c2f863cc98ec98b3263dba0c5c9a64c247418a61edd05518fd243ea520c98b7182eca7e931e250b2185f0c1272159b15a4c2bcc3b9533498b718f1224693175b0fa94f526123a0c5304c58762c17160af30af987fcc2b36165b048d8236c64113a4984d18317254931db11924c22c42b0122498aac824e2789316a30fa94b12655120c431224c314c11160a8b0f4582bcc2be61ff305ad82e6c3ab63e8895c4c2fc4165209290b844f62618a6098b05c582bcc3fe6159b0b2d8236c7d1317c31744c564c3b260ae31d44c7f4c3ea52a89848e8222c6f22091d0f458a7c43fe61edd0ead8764a61130bf1062983124149209650f1287d4c15463ae09984c5cc43be12309840082d8415c215809a84c247418a60cf304f985fcc15e615f30ff98566c2cb61f5b058d8c8263b260c5d1e04c7b74154617c31204c590c3ea538098bf88294c2d0e1e8705ed87f6c3b760a7b055385d1c74822c01050e821b43f5a17891b9082f4a53e3091d06298222c15161e8b0579857cc3fe6161b05ad82e6c3ab60c5d0be18764c2c8628f1855187d4a61e31d8b1078c57cc12353f7185f88314c13160b5b0b8487d4c165216c50f12857c46ae309650545857cc2b552971868e8ee841a8626909f38c2bcc2be6161b05ad82e6c51412a718400824741a3a1fad0b3a87c0c2b061e7513988288c2eba159b05cd85cf415e615f30fd5879ac12b61635051a8564c182a1ea1052685d5263630d1d0b1e8e0c27d6308010f3085d842b0126b18f94857d413c215f10b1a8f2c62d160bf304b54d2c6143e1d97066f8763c3ade1f5f055b8327c6ca20b4e9398c7ca42bea09e112988288a46631f290afa82784184625318af88ea4417352931862e8c4c613461d929098c347414a62fd1067282ee410b228310bae89b4417a61fad0ac1859d47063093d04594a0c61a3a1743067a855f415712fd1868e87f9447a21743067a855f4197123d186008347414a6175d136882f4c4ca217c50fca8216416820861059c49b4618021f43067a829cc18c208cd04ea4b3463e2215809a68c26b42d4609329c68c7fcc2e1528d18af9820bc2b56082504b24bd461a3a1799053e87a6276a3080104f98232c524215809ea8c26b41a912d518b9885c226aa315f504f088a446122163498a8c25942b2615ab1728c57cc12b536518afa8f1424ca30a530fd685ccc2ce932518b0d8317244a30a0d0f464f146698225c11be0891463c16170b057987fcc2c360b5b0fcd8a2826f230c5d13c8c2bcc2c353b9184b28ae463c4a1f5299c8c5f0c47233be104ad4f6462d461d9296c8c200413e60a8b0ac0821c413e131918f948278445222e919c48877c26d230b75063a49a463cfa0a729d48c57cc15152a9190488256a65230895062e48a463e5209e10afa8274269230bb70ef1859da7123209105454a24617e60cca9848c79ac412315f306854fc4615e6165a9788c596c6e230af3059549c463de61eea9d88c294c198627a09988c78743f5a33e09e88c294c3b76087b05ed824ec140e0b470ad387f943c3a161d0fd68a382742317f105148c3843fca1fad04838787412760cc69c08c28d450230b9b0af9879aa40230c5d06418288a5fc3089905118232c77c315f305cd4af867102178899f0c2bb417a523e18bf88294c2f761e070fa387a9c7ac217890b0e828a43dda1fe50f9982f4a75c3088304994ab8618020d1d0f0a8345410da1e1d1230821d271c31fc105a04a38618e60bd29870c5fc414a61eed051482f4c3fca0aa705ed8281a66c30c3b0fa348d863dda0bd29eb0c7d1c3d4e2c010f0e495861a3a1ec7045385d742f26087d04294b98617e216490f24824ca74c31fe90b1c4a986104a1e8505824898610020bf10408830442da12461989087a1a70c3091b0af987d6a60c317e51600820745f430aa71bd0c2f6c168d27a1869982e0a77430aed06a1833d267430c53052985e0c2c860cf50fa982bb42fa60bd298d0c247418a60cf31950897026d43091d06298262c698232a185798240c1a062b009650c34743fba0a3d04294e2863c4a16389450c8604424130a1848e831742eaa26810f0d4dc863e4a16289390c200468020bf09590c57cc13e5332184008558459013d2199c087e4a5a4315b50b5a4d48610020c810b4b8848252431f690f8c4c4863fb617469090c247418a62a2106818908453021f529510c247418a61fc306118240c684309730fa949086123a0c5306818d50260430801048e826a42b520a389be0c200417e232c10ac085e442ac209d117c085ca42e1125c1848e8314c19e609f30bf982bcc2be61ff30acd87d6c16362b409960c2fc411c227811660cbe042e1134c1848e8314c13161d8b05c582bcc2be61ff30acd8246c11b62b4190c087d4c12e6298106118d50618860c5c92a0c2fc43ffe0baf0b844c5062dda178890a0c7db42c393e418b0e878746c8316ed1320c21b42f113a418bf8822a4195217889120c76ec2f760bdb061d85c9c3d8e284199c08214a60831f110ae84810617e22d8106294be061a52085104e849e062e5217110ae84ae065802161c99c0c3474180617fd0bae4b60616a617089ac0c2fc418a60d090fa94a60612e608830511486063ce6164306114ba063c860a510eba49a063de6086a9d40c2bcc3ed52a818ed682fd43c392281847082a542c692c8184708560269030af30af5492063de61d9a9c40c2f6c3b752881862e8c2062b022081858d87fcc2fe52f0185798596c2b2527018641876d276031ffd05cc4ac062b361fc29980c5e1413fa08989e80c2b14150a09649a80c7ae4147125018f128e4062c860d389480c7a0c3d8a1ed89080c7a642f320a7d0bae820f42cf209f89500c2094154a0a790bbc4f006137208d89600c900414a5340194008560248030b730fb982f4a500309f30af98762c2e11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x243584008247418a6161504f78f25453aa16a31a0a82bcc16b61f530f128d7545bab16c504b24d7562b5615f305458cc2253ab16a31f6a4c7562e12162504b24fb5617e20c53146a87d4c16b608db057987fcc1116165b05c5857c4642a1592946ac78942c860bf1112a82bcc3c16088b0f558566c2cb615f104b285f0c2b261ee30b7187d644caa15f30ec585f2c652a1708932ac2fc43e161e71192ac7b2415a1225585f88262c1a961dcb0b848f6547f3217c3195482e6c3d920bb10af98940412721fe904658b0527b2b0bf1194a825942b5615f305458232c12b615f10ac987b246b9209390f2c82262652b15590428824e2792b0bf106298764c2cb61e5b04ad8756c700a0af30f79857cc3fe6098b0ee582d6c3dd615ab05cd87a2c2be217310b84858943d920965150a87d4c2c8622490be14a8567d320c52990ac5c2417623c158bd88b092582b0a59044c4d05611163308920ac26543b5a30c4940ac314c53ca3be50511886043fa62d251db24ef9617e20b9b0fcd857cc3fe60a8b0b85877c4109215d094f2c2fc465ca21810acd87e6c15e61ff304c585c2c598132e585f88314c76ca0af304c582d6c2e121f530b128be0418660b0b04b282fcc3b553b658f0587aac2b3609d10ae88288c18460c390fac8259252cb080118d08560242cb17f50bb74f996123a0b1d0b8e87c74113a0c9d1bfc8aa242be21df118128200417e20d01043887ec44d4a0c4914d28764c2cb61e5b04ad82bcc3de615f305ad82b6c2b56308894d2c247415461edd1ba28fe64584a15929352c20041a021db11b024ca963bb6083b05ed830ec168e1ea715c04e29610020bf11544857c43be20d310ae08d8142c4a1ec905d885ec4150635249692ca1a43ea5352595e282a8c6e8a159316128590c2f86159b05cd82bcc2be60d4b0ee58232c113235c89612c314c3ea61e130bad87bcc14b53025978289112404b1dbb0bdd82f6c187608470fc388942578b08010ec98f5143ab615c10ff98c8124b8b2ec51d208f58418761f87062388b125d8b1dbb0bdd82f6c187608470fc388b16141a098c9e62c790c14a21ef504e8875d475021e0a9862c56346ab208471c408e9026e8b165b04ad82bcc2be60b5b05cd8e7227a8b1d930bee8796c3de61f1a9ca2c3474132a1dad183087fb4168e1f4705ed830ec148e0ac7044387b342eba087d0b9a4911610020bf1062987ca44b0a1e4504a2825943d5615ab0579857cc19e60a8b0ac08d61611621df092c2c200417e22a891a84857c43be215810b60834c46c0a1ec905688782c1a16170b0579857cc3fe60b5b04ad87e6c73921d929782c200417e2081106088284416121f2905688782c1a160af30af982d6c12b634c90ec94f8163fe61f9a9702ce3443f35360585f88f5242e113a058b1a8a044144532058f45877c2440b0c530b2189084680b38610fa94901615e6159a9c02c596c3ab60af30ff98262c3d1631f89bfcc200417e2168105e885f441a121e370b9b893a26bf30af304c58ae2273f33d8912248c7e657121df090fcc2004123a1f290afa827844bb20c15119c8e5e42ece08f70aa78753c2f1e1e571b14897a475d223790ac08996411420a35184888a4246f308010ee0827043be238910ae84e5e610020bf11a3c8fee418220a11058487c5c2d2e22611c9c8342c18862e511b0c4d1e62f22229118c88342c2be6095b15ec4fee6123a0c531a5c8564c3b260923195c877c411160a8b0579857cc2c360b5b05cd8308c144621810681890843fa615f70fa94cae610020bf105e887704707134b9840082fc412b61d5b0af987fcc1a161e8b0ae8857c43be209c10be88e0e24673091d0eee827746a731d9311c88288a7273080105f88320418220a11058487c5c44c223c90f0585c2c15e61ff30b0d82d6c3f3635209c1cc80e450730af3181cc596c57b120398400833cc131615810afb8cf6457b30b0d0ec94cf6617e2095b0af98342c5f022d5092ecc2fc418a626b11aa8858d43d920a6b0f35825ac15e615f305f982aac1a1615ab05cd8556c2ba20c2305118564c15661f5904b2825142c0a0c3906924cd662b2617bd0b2d82bcc113535599eb08563472b30c3b06234a566192a158098acc2bcc3e9521598fd88b9627cb31e130ac94b96610e21e129b2cc268c2fb926598400824743aaa1ea1062e857c458b3161b1a2cc2bcc111524598b2d8c4c270b30801055082684147120598650858e27f331e250b2185f0c2b36179b057982fcc13161dab15c4825926b3316c50b84496663d461f529cccc7ffc3dd6081b0ad687c327d331e330b864ba6618a6175b134cc7b143ea53a9986298262c17160af30ff98566c2cb608db0be18764c2c860c330fa94fc6612921f0c978cc5f0c47221d92938cc2ec42e113b1985f88562c129617090598879a25a332c010ff24d46616b63c48928cc2fc42c4a0ca50b848292412653e198621880646c33091d06298564c3b261dbd0571878e43b960bcb057987bcc42d2175b1d444806618a6165b04ad82bcc2be61dcb05ad82e6c127217c30f128d7a63d061f5292f4c314c19e609f30579857cc2cb621690fad8ba224dd30af306794eba610020bf1048e85a7471d20bd10f2b893a6589209f09c74c247466d216bd0ac98596c3ab60af30ff98262c3d163d6899b4cf62448923d6995c4857c25ad31f53057182eca4ad309c904b24e5a62e6229698ac0876c42e112169848e8566c2cb617c30b5e8564a74d3091d06298c1a42f8616bd0fc18564c3ea6165b1434c2bcc16b5306986298566c17360af30af982d6c12b61f5305718564a47531ec9049c4f6a62b0217b11ad4c34c42e1125a98629833cc13e60af30af98566c2cb61f5b0be18eaa62b262aa9855987d4a65530c53199482bcc13160b5b15c487d4c2be20a8b0f45857cc3fe60b9b0ead85f0c156615929994c314c1116159b0b2d857c42f86159315c482acc17163e298fa987fcc11b53629840082fc4123a0c5d0b0d8246c16360af30af987fcc11161d8b0bf98ae244612) (ReplayFast.packedGroup 6 0x15550fc8857c42eda0c6505a68308c2d7a0a129b61ca30c135d26c38f8b8585c44c21e0b068582bcc2be6161b0f358d80c520528c38400858d4146a2903064a8555461012743840082fc4123a1f291fc182bcc3c16088b05358566c452215d10b1a828d4154209c10ac089c842fe61ec9062887fcc2be20b1b06328a40c112a0c230f5e8c2827f070bf1048e833cc1316161b05ad85c245f7a2a83068585c2c4dfa15f30ff9879ac3f361635051a8308c4d0709dd0f5e831725507080105f888a442ba20b910f6485604138216c10b1a8f2c42de13f039b508c6843f862e051be04ec0e2cce17971981cf144460720fd1b014f40e13a215d117c085e443e2227209481c24742c6a0a35044a8b80e12aa0c5c9b01c247415fa1f7d062e4a80e1002161b058d82bcc3fe61e0b0bf98e00e13a215d10bc88b342400709830b488574415b2257d04854eff61722170895fec2fc42c36091b058d82bcc2be61ff304458762c2fe6170915c488c242f6216f0937ec782c2e160af30ff982d6c3f36367c967ec598c116534fd860083474175217a90f4c4c3f615e6098a907ec586c12360b1b0579857cc3fe61e0b0ec585fcc6f813d7d84658b5f6412215d09abecac843eb5257d8f798572a72fb240504c54a5f63da20af30f05485f6181a0ccc9f3ec5bf418b92e7d861d889f26cfb2fbd0511499f63e5a0a769d3ec2bb414392a7d8f5382f4c44fb1f471f2e4f1f613e61580963ec772c16b625010fa94e1f618020d1d05d4821a43df13fbd86368cf825f7b0c530f398d0824f7b0bdb04bd4eef66bd217c295dec76c42b0133bd8b1a8f2c43be13dbd85f985a2a5b7b0871045889c824b7b1e550ac04e6f62e621ef094dec314c3ea61e830b518d4325d7b0c3b04434daf619c21d61171a897a42b0132bd8529876ec10f60bdb049d8281c168e15a70ff285874178a08ed05e94dcf66622161c939ec294c10a61f93059988cf63f660bd29e9ec2bcc2be60b5b05cd87d4c3d060a22989ec57cc427b095b0ac94f8f62b361d9b057987bcc3ad6176b0f5a880f2447b1d690bae4f0f6127609c6961ec588414421ef8921ec758c2b0608b2941ec31b417a5303d95a48272a407b1f1505da4ff7617e21729069485c224fbb0801048e8314c3b96161b062e890842e062059049c4e776123a0c5304818340c2f853edd8b34822625dbb08990af98232a4dbb176d05a64eb762fea16ae956ec20042be21df110ac8c92259bb1d5b0ff987a2a49bb1ec70bae4e37670220a22946ec5e645ea20a030bae4fd766902165a97aec78b43eaa1ecd05238591c17b61fdb05a385a9c5701355d8ed68e7d24abb1f291b2e4e5765f420bd294aec7ff42eb9315d8b0e833b42f113e5d8576858725cbb0bdb05534d9761002091d162e878042e020c9d04ce88e3258bb091d06298ec74793a299d128e8340c2e06171d054e85f0c6e5a159b05cd82bcc2be60a8b0af8877c41a622ecc94cec200417e20c11050887c5c2c020d011f3288e34188633911b0c4f27610020bf1048e8314c1206251d0608828442c020d011f328f86447193b1d840082474182a09010f80822743d3a30b4928ec200417e22c490af8877c453da0d3105988212418923e651b968310c4bd215810b5087a8466b20ae313f68d05415e60c531bf6c2d6c6bd127ed90b485f0c15e61d9b05cd87bcc2be6094b1da8879a455d929ed86298ceb442da34ed195a8fe643ea616a31e664abb62c3624210f6c85f0c59db24810ae54d3b610020bf1048e832943d8a3a991d34896a42e1226a50f6482ec42f621581052c877046a4a2205062e85f0c480a161a90b6c2a0c2ab2366c9736c2de43b25366d85f88247418a632b514d682bcc13161dcb0b0d85b6c2e120c5d1210858943d9215c90f41834e43ea61dbd05d94ceb6525a26ad195a8a6b415e62ecd044189cb2535b0c530f558596c12ca1d930f128ea224d5b0801048e8314c2c66272d05798596c3b261edd1102822c46e5a25e91b0c8bcb6114215809b96c9d345c69272d85f88247418a6098b05ad8bb342e121f53058e87b244791292d840082fc4123a2bcd1d4c85c243b621ec905d885ec47e92202d0579833cc5d9a1581058e877047149202d86298596c42d215930ec9830cc58492bcd86298cad47f321f531e6682a8c5d9a0af30f55885a412ca3ecd8b128d8125d9b0bf104c58772c2c36170912108589447513ccd8ec98596c3cb6095b057987bcc2be6098b056d856ac4a32096493a6c2004123a0c530b8087c04649a090306818254c2f86159b05cd82bcc2be60c5b05458256c2be221590ac94c9361002091d062e8b1242c361e1b0af882bcc3de616a1043887ec41142165b05e58296c4a023e5891c6c2004123a260d060a8da345c6a09a90ad487c3c61ea22f51a464da361002091d064087c5c18ba2c490b0d8a0e43be1348d8400824745c6a09a90ad487c3c61ea32f50f128314c2e6238050ef88764c11160af31a8c4d43618a61d930b2d8796c15e61ef305ad82b6c12661f529306c200417e2091d185a87aa4135215a904b387c3c61ea22f5197a8789467ea0af304458272c3be208491e004cfd618a60b5b0fa985a8c3b2625f58b988e01273eb0b2d04ca8971263eb0bfb0bfd82f6c3fb61dbb05538581c74822d18997acd75412c922f585f88314c194a0c4904e2877c45cea088a987ac2fc472ea1d930b2d8756c15e61ff304c58772c3d1617090af8858943d920a389cbac314c2d4631b506528a9d45ceb0af30ee582d6c48121638953ac2fc418a61e0b04458566c2be22bb50fa985d6c11b61ef30ff982f2c17160a390f6485c22576b0bf10b2185f0c2c721f5905e587bcc2b1629b5992a85c22636b0c53195a87d4c3c4a164304b2858e456921eaa995ac2fc416b608db057987fcc3d560b8b18ea4a2d62c4a1708985ac200417e2091d06298f8d415020c11050887c5c18ba23c90b0d8246c15e615f30b2d87d6c426b3c490ec94f8d6486a2e3584008247418a6158106798d42415e6090306818566c2f85))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f030651822ca47370c53059582d6c1a0a259b8f7187d4a733715cb12408288a63370c010ff28571410b208b90fd085ce275371fc51c0d87bda65370a0706648af8279371fe505e282f4a69371ea3178d8826c3b25289b8ec9833e441371e5b1f8dc7bcc12552f1b8ec287a8c158a1f789d8dc772c10a23500998dc314c2b160b8b0f7987fcc179608db148dc7d4c623716431c504846e2c4a0c530428828e43b960bcb057987bcc2b36175b0511886046bd1241b8fa28c7aa703729cb0ef18cd4c2cb5201b85118ffae43022feb85f88314c3d061f5305ad8236c15e61ff304e582e2c2e120c910b628236263d70bf10acd8766c15e61ef304c58572c2e120c911e0048bae18a617530f8b878dc73ba0b9b1135857cc11c20c9517b5c79ac2c69376b8462823e24ed70b9b1dd5857cc2dc6213c91b5c5af418b93d6b848e8314c2b261d93055985af42d461edd1bd54f9ae1002165b04ad8556c15e615f305f98c4aa44d708010acd82e6c3f360af30af987fcc19e6098b0f3585c2c6c5537ab8fa98e18418b93bab86298566c17360af30af982d6c12b6213492d5c2d6c3eb60af30af9829ac13e6352a9755c566c17360af30af9833cc3cd6352a9155cff7413a13cab848e833cc2fe60af30ff9829ac2b360b1b0fea8288c13ba0c5c9395c248416813b2b8b0d82c6c15e61ff3053585fcc6a5733211461494ae144a35e89c95c342c192215d09895c33cc13160d0b04b58d8ae2b0233211fee8a8ae146a0aa104e8488ae170616749e15c200417e2091d0f54876a410ae15f7057b876143b461d930b2d8796c15e61ef304c5824ac2e120ab1067c4972e2cb63e7104ad4a72e130a1de30ac94872e594208e312b04bb2e2c3a1fe50663824ec120d2acb8ef18353265970d1d0f9a831f415692ccb842885c22699715f51d814932e2fe20a53041d8ca94187608ed0bdd87a9c7ac2283d0bc44ad2e6d7a080099a5c564c2cb60af3041582cac18f20d049ca5c2fc418a61e450eb78f92e2ae609649725c5fc410760c3b0bdd87a9c6ea617889125c31c43bc615f1166e8564a4897080104b087d842b01304b840082fc419e6098b1bc5ceff42b01278b9c01820027717091d1031822644dfa0c230f8c8d62e2bba258b84de8317273171f0704438321c17b60c3b0b1d82b1c154e1f4706538d78a65171dcb05958316c2c720d0504828590c18e20c129845c2ec4184a09049f85c57d42edd2f0b84c58762c15e615f30fa58246c40c608989e85c7a0c19b12d0b8400833cc2b021ee90fd88ae4a6217240b0f058242c2e160af30f7987fcc782615cb0fcd87c44534617a50b6c4902e2ba20c911e814a02e53e625f30f88857443c160b0b057982fcc1316084b041582cac16b61dab1139497ce1002359310594a7ce13e623730af98fbce3eb62fbc9779c283c2c0632f29379c24ec138e33809579ce34c179532f3860083474175217a90507876643e5a28f384bd875ec16f63f7385ed830ec2c760aa70fa38f584194e235291b9c33cc2de609f30ef982bcc3de615f305f987aac1896172b0ec587d6c2c560965063c8eeca44e70c7917de8b1ce776609649a39c247418a608dd056e8208c2c861e430fa987ad43c6627009dd9c2fc418a616c50f6285c243ea60bb1042882c142d661fc898d9c2474157a17e89f59c782c16160af305f982d6c3b562fbd04b248ace150632509e59c20042b0217e91259c5bcc3de60b4a9459c250c110617c29059c2fc472661fb115c982bcc3c16088b0ae88274415e20b9104248b14c2e113933840082fc42b020cf30b79827cc3be60af30f79857cc17e61e0b0f5585cac3eb6162b0ae88bef418f209650482859244a2537d38679827cc2fe60af30af987fcc2b361f5b058d8bef4402139d3848e8782c4dfa0af306418c9425da72891044c4db4e18d21f111ebe8226255a70d1d0f1d8f54c1276080305fe8271c2eb938d38f79830ac18f130d386388a44a41a71ef30b954fd4e15e62f5384c585c226ea70a5319528fef47ac12b538b3885c2266a73711068248d4e4e7a161c9ea9c776c107632a505ed830ec2e4e1ea7139e8f5827ca731590f8c4b94e17b61f069b29c20043f620bb10ac089c8419e60b291ff14b14e2b161d8b0f79857cc2e560a2b11c94814e19e609f30579857cc11161d8b1eb44ae4e10560b2b11c9c31e412093d938bc4823b4507935938f74856024b270c530679827cc15e615f30f558566c3b161f5b15c48bef46dc5329384008560419e616f304f9877cc15e61ef30af982fcc3d56172b0ec587d6c2c562b8917de831e412ca09050b628944e176227209c89c5fcc2b012913860983412622708010f0d8346c16361ef305f987fcc2e56162b0bf98b04a78272ae304004b04e2b020c790fd882412702708710fd8830ba6027161b17d18ff8e15e6341497f1c9d0c51860c9116be879aa57c70c910b844cf8e1342158091f1c77c47b7a0cca96f1cbe8c5ec535e3868e87cb43c3a161d139e8878e17fa08030bae4bb8e12c6175c9b71c25942f861ec512044ab8e19e627dd0ac048b8e49c61f189e71c560459c716e905348317249c70801048e823a452420c5d1f6e856025ec733631a2c89d8e2be21df10bd88b6f266c70bf1048e8314c13160b5b0b6d85c2457122fbd0bd8858942be20a8b0af9856ac173609650f6287d4c12da164305d985f0c17c6306385418317240c7091d047e8f9f25f470bf10b0d8246c15e615f304458762c69453da38ff98b68e16360c5c9ad1c8c24410236029cd1c31a42b0129a3848e8314c12060d0304114ba8e11620c9519de49a8e123a360317de858d4146a0a2304ee8b80a6947170915c485ec42be128a386658f6f42be120a3840082fc4123a0c15050a8585417ce16d70f97821dc2ede08ef0f9482784106a0a6b0f3582bcc2be6098b0af58342c2e1209d10bd88f08e17921e4c9611c5ee4149d342384458908e4f2236029c11cbf0c2b0208710aaa87e444db92fc3840087ffc112209c10b60856b4151923c3848e87ffc10e2) (ReplayFast.packedGroup 6 0x3ccf94a78314c3ea624cf9ca782bcc512e0a250f7b4833e17e20ca5066288e6c2e120af305d88222c2cb62e6d0f784b53e198a17089aa7ce53c15e628969ca7c596c721d294f85f882d6c2eb608db057987bcc3fe61e2b0b9582e2c108a2b969e27cd26c108a0af69a27c2fc418a6270f047b895742cc236e71f478e63c194a09c50b19830cc75321d930b848596c15e63b1a9cc7cf6443cb61ef310c7c572c7a153e8f998d8bb9c57120af30f558596c2b262117124782594104a1ef69247c314c194a3c970fa985d6c3de60bcb04688d4024e1f15d9133b8db9c2cc230f71e078883c3e8a290f1c87cf25c2b25290f85f885fc42cb63805057983124131638970b848ca6c3fc9220f92038cfda781f0c530fa982d6c2eb608db057987bcc3fe6088b0b2d85cac1716159315c48ab5a67ef0c53157b8ae245eae0af305ad87d4c71ae09650ad5876ac2be60bf304ad85e6c562d2af786298262c17160af30ff98566c2cb608db1d548308a61ef0c530b298901c5d6e31b705798262c57123d0b05f88272c2b960af30f7982aac191609ab0f2d857c412ca21b70ac9499de18a63ab70b298e6dc3d063bb7184b87d1419b209cb0ae582bcc3de61e9b05ad8766c3dea34fa9ddbcbadc14460b9b0af98256c3b260c530fe98f59a736f0af5175b8b25a636f20db0629486de2c0a09c906924bade18a6163306198d4e2756f0bf10bf88d35c3e8a3097057a8c2dc15e6098b1c4b8d8da616f0bf10bf88314c2b36165b06118764c2b260ab306518338c3ea6175b046d87bcc3fe6172b052d82e2c786e36378ff28281c17b61dbb0bc4833246b313c3785f885fc4164a3a9b11738d96c2f12160f0f09857b42b621dbb05dd85eec61160bdb0fed830ec2e120bfb0b23877ec3f0e0cc50b66859e415ee0c0d0b46857e255af0bf11a0a857c42e12308b1e0a4d35e62ae0bf5184b4e35e18a61eb30ad98564c47220c2297abc2fc418a6088b0f558566c2cb615f104b28308c2b2609c90b0282acc638d31578bf88314c14a60bf510cb8ae24772e0af305ad87d4c19663bfb057b82f1417a60aa70ad382f6c12760b47043d8c5042c393b9784e58d65a572f0af70bbc82cc47b2f1709184587bda6b2f2317066c4965e17e234150af8827242e11219786298262c17160af30ff98596c11b615930fa98f25e3dc61ef6964bc7a0c7acd349784458c0e43be138978fe28a25e47361ef6984bc5fc47a22178905928e8445d9527178ee4856cc5fd52b178ac982acc18452317862987aac2cb609650ac987acc5fd60c250f7b4845e11ee255d126d8ae24702e1f451eb387a0c5dce31b505798272c192208d89c0bcfb9c17e217f11e8885e2419923a110b84858742d8a0cc71eb3824ec3d060907177387f9415e61fc50f55825927dcf17f519734bb9e75ce0c529b73cb81c17ea35669d73c772c16b6291a9973c2784181d22e78bf88294c3f8a1565059285c942f121ef70edd821ec17b6093b0ed38569c17a617d3102d48d9e480a0c229eb3c288c59da0cd89ab3c5d443e523187060782784458e36671733c957411ed366786298f0ac664e25d90b8a8819c3e8a241b06118288c5fd60ab30ad98c54240cf0c010bf88fa9c3fca20270503855a417b61ddb0edd87dec2df60b410bc4821642aa20c19059c4fa9e180217f1052982c942e4a17890edd85eec10f60bdb061d824ec3e760bfb0b43877ec3d8e15a70b3c82f4c54e22c3d0ac84cc9e2fe20d1d05298571412d22027059285c942f121dbb0bdd821ec17b60c3b049d825ec17f61dfb0f638569c5ea2167905e985d74604f1d6304fc4809e1a3a1fe518fa8281c3c0e0bdb061d857ec158e1d7b10804b71e17e2165b1c0282bcc16622f5298e3c314c3ea60b5b0bad82bcc3de61eab0b558349412c922c78bf8833242f12211b0edd82eec3f76087b047b82f6c3fb6163b049d8281c128e0b470f7d833ec2b4e32470ff28316410b23e4710a3cefec15ed3e47852982f1417a62a470ed68e9f2548f384704564c91e14a6172505e987bdc2fa60bb11b2d4e11e14a61f450ab282f1417a60cb304768eeac143a0c230b5685e0c537a08b905ad8764415e61e0b04e84c61e180217f10f168583c6ef6276b1dfd8308c14460af70bc18c41c19921789108d876ec177617bb0fdd823dc17b61fdb061d858ec75360a070f7d820ec7c0e0cfb0ab48c66c168131079a6d857647ef53e079d03834725c0f3407047b8c81c4ab93a078ebd87b1c51b932078afa8334411a2213b06074d01e2bb224078f94857d43dea0c0f0f168583c7536276b1bbd8cfea77f71da306588a26a67f717f11fbd833242f6217890edd82f6c140e1fe50fa28e3ec15e61fab0af587a6c16b60b551a7d85b8c12da0b4c9a7dc314c12863bbc9c7dc222c139615f10668823627ef70bf112bd85c226ef70c5304c582e2c15e61ff30b2d8236c3b2633490ac9495ee18a616c506488236473b609cb0ae5831c415e61ef30555826ac3cb609650ac987acc1a49247b8b5c82f9416ca17b9047b8957413c20c0f15dd8846c4db52bbb85f885fc418a60a53057a8334411a23ddb109d8b4ec2f120cc90b7685c242c3a16c505a38236417b609cb0ae582a9c3f4e0af30f798772c16b61e5b188d878e43ea615930bc185f4c19c63d3b853982f4a5a771dbb043d82f6c12760b470ad38db6a42770c530f168583c5076311b051c8329411b209cb0ae582bcc3de60b5b0f2d884d250770c530ee582f2c15e61ef304e58596c2eb629010ac985b8c3ea53ddb84c58cc6c15e609cb14804e76e2d8a1731046c87bc42b962edb8f798322a6db7373d052949b6e17e217b9047b8936c2e1216c518f58806a69b73feb047b4936e18a6098b198d82bcc41b7159b0b2d8288c6eb71fd30ec949d6e2b360a229dadc7a9c507a3d6099adc5fc43bb6083b05ed830ec140e3d6114adc7d243fc9315b85118764c2b260ab31d444d96e18a61fc50f7b88e6c120a0af30b958566c2cb61ef306118564c2eb62aa8902dc8e6c15e6159b0b2d8288c3b26)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4561841582caccb420c790f718564c160a155b04788bb4afcc309cb046c579862c3a1e1d06768f64aecc3080105f88247418a66061040882844a8c215930f7182814cb420af30f558259448b20c331bd555186123a165b0f2d82bcc3de6161b0ae5831743dba0ad8b030c20048f4215930b2d8556c15e60bf306798332c9d4147a184008314c3c0a1ee305029968415e6088b0f55857c412ca0ce10619856046afa1f52b2d0c247418a6161b05ad88afad34308010f8b8e7742b360b9b0579857cc19e608cb2750c560419c23300ab50c768cb98273c1236092a84108a1ecea550c2474e9422b8904c582bcc2cb615930ede932863dc621beba50c2004123a73210ede878143dc67f21162487ba458ba2e35046087bc2fe430801048e8314cbf820aa30f6e87d4c6552175b0b9087bcc169617e8b990c247418a615930b2d8796c12b61d5b057987bcc2be61ff306798262c10560b2b067582d6c3dd615ab05cd87a2c18f25a210512820943ea658210fe9826f42f855a21840082fc412ca0b050fd882ec418e215810b8482034189209490ef882b043e19442184b282de43de1582184008596c3ab60af30ff98352c3d1645c10bf457f061002091d0ede8781418ba161b0f0d82bcc3de6088b05a594f02e78308450ba754f062fd217210af850f061002165b0ead82bcc3fe60d4b0f45877a48b8317210b50857c2b383080105f89eb043d021fd10f1b9db048d820b5710cf911046b0176c19a4d91b02ad83289b236059b062b46289aa360c21142aad7ac1840082fc4d7020a810f8b820242c120ae7366097306108a08e6b660d1104c9821ea3056296402c983091d062987ffc3ea61ee310cf828942b26165b0f2d8256c15e61ef30af982cac19d60c1b0b0d85b6c12561eeb040d856ac17361f05063882034a2820ba5053282dc415f215a3062e87e0c66b20bb30611825d416d95141848e951049482744104b2825e48c820c8304ee8e662cc830b6d05d9519063ffe0a2304fa856b411194a41848e87ffc18ba1f8319ac82ecc16da097506119d1063b4a5100aa20c55e43b720964a220c247416b61f5b0579857cc2cb6091b0ec98e3bc2b257f81912f87d4abf0339bf04005be0615660ae3166485f0aaf03091d062987f4c1546236b0be15ae06123a0c5304228bbfca8027e810ba78233c18f2082b0515858ac15e615f305f98596c3eb60d1b0ec98564c2bc61ee3115f5fa0617e2460115c4972042af2097906628764c2e12165b0ead82bcc3fe6082b0f45829e417621ef0ae40c2fc4b6025f010f7197804144a159305798796c16561ef30f82824ac1762170905988b7fabe0317cf053c820ac2c560af305f98596c1a36225ead80c314c9a020a790415828ac15e615f30b2d87d6c4b321d92a680c314cbc020af305ad87d4c3d4659018ec98796c3de6092b2880c32c415f16101852982a9c3f4e3d3aaf00c222c2cb61d930ac9875e4100a1ef0a300c314c13161d8b05c582bcc2be61ff30b2d828ac11b61d930ac9829e43d46259aaa00c247418a609030681878bc3d9e37ff1fff829945712397d0be14fffe73fe08051dff4dffe3b4a1579178c4effe19621ef1064587bcc12562dff8ed182be26bff24cb06768ca9273ff159304ad857cc17361db91cee4bbfe69be0a650b528769445fe3bfb0f6748bfe1002091d1e5f8efec2e9e08cf19a58578c6cfe1d930b2d8756c15e61ff306798586c18b6239b15c987a2c18ba215904418f5142b020ac10ee0877c26cff091d10df8b1fc15e6161b11cd82a8c18b92c7f840082fc4123a0c53044585e2c13460c5d0f0d8246c62261ef30af985cac3eb6308b0fa985c24106639bf8698835243e821df090dfc247418a61d8b05c5857cc3fe6091b046d88afe51e20c5c9e5fc200417e20c530b298867c2f9e174f181f85acc15c62a3f112f8586c3c36091b058d82bcc3de615f30ff98222c3c560c4b0ec585fcc2ef20b310f988997c2e112a3f848e8596c3cb60af30f798586c12560c5d0ad187de2607f080105f8824742b26165b0f2d8756c15e61ef30ff9833cc1316161b044d824ac3d161f790bbc8568c16621f31062e85c242b021f830ed885ef43e4215f09a6fc2fc418a6369f144f8594c433e17cf0ba78e17c15e6098b0b0d8ae2444be1e5b04ad87bcc2be6092b0ad5823142ef209650598824942e11265f8ac0876c42be20d210fe44897e123a1d930ac98568c15c60c5c9c2fc247418a6088b0f558596c3b2615930ad187acc15c60c5d048d82c6c2be61ff30ec585fcc57122e6f04b24867e144a1ee3178088e6a6d3f39dd0f1787b3c2b361d9b057987bcc7f9e092b066282cc42ef1289f84008247418a6381f0579833cc13160b2b0b0d82d6c57121f531a4d85d3c119e3fcf04e28b07c18ba15e30ac985c143ab61fb10ff9856043d160d311b374b07e1546088304d68d432703f088b0f1587aac2cb61d930ac985a8c17e20c530fa985d6c3eb608db0f79857cc3fe6172b04f9828ac12360b8b15c4895bc2e1234ef0ba78b5bc198a0b3115008259269df2dd504128c3ba71df15a30af18317261df0bf112b785c245ade15e319b7825942c0a39bc99b7c2474419e08cf1d244b5be638e0cc50ba7495be611617cf0ba78b9bc12ca3eb112cb4b9be16f2366f9f58877c24cdf080105f88247418a609810b54826a42b521da904b38215c3fee1f0f0b8082674779e1f891ad7821143dee0af71fe78d26c635d35af98178851c3b8a09b916574c6be15e6165b0ac987b8c3ea6175b046d87bcc3fe6172b05c589f3a595f0bf10629888bc14a60cb3129787f94140e160705ed87f6c154e0ba705e9831b4625e0af31fe787bda4a5f389705798e53a525f1ee30ac94c4be18a6159b0b2d8764c2b260ca30559822cc3e0617c29117c7d4c2eb608db0f7987fcc2e560b8b1ecb4c0be3dee2bc91fe7c2fc413160b2b13e7cc22c2e113bcf84dc8314c689e3c4f1e6782e94194a2acf05798e53c3ea608db042287fcc3dee0af705c58833a559f0c5305ad8d53c3ea5) (ReplayFast.packedGroup 6 0x159b0ecd82bcc3de6098b042585b2c3f560ceb062d85b6c2b961f1b0bee82e8c3ea60bf1210887b643f320ba5065285b142c861709297882eccd09239991f1e829543ca216130fe487814dba168498bc68203290930cf304f982bcc2be6159b2bc45fe26664208e104f9889ac2be657899f798288acf130a6b0f3582bcc2be60b5b05cd8bef4abe20a22b1c4c2fc43c920849054657626123a7a093344831742c36091b058d82bcc2be61ff30f05829ac3b1617f332048200466421635064a85604154222aab344c2004123a6c890f5e87554a7e27c890ac098a26192a33210b1a5f22619e65bf104f95b2261002091d06299a424146a0a6b0b35879aca7e20af30f79857cc3f0616bd0421833cc13160ceb0af58306c16b61eeb068587d4c3fa60a331fee827442ba25d09064a9db42ba13080105f887ffc609615810ff8821241142176d20e85a42618a6760904708cc8444d609f30611857cc3f061f5b1af45d8265f7a56098fad857cc13e63320bd04c247488122fbd05ad87d6c15e615f305358566c13e6091b0fe1831743d7a64099990828d28813091d05118566c15e60cf30b0d831746642400984008e374740a1d5514ac53fc6123a088304ee87b742c6a7f7129f856fc615e615f30acd87d6c9be153f18535879ac15e615f305ad82e6c9be32fbd06115d7c63e821580aaf8c8acc123965f198349bcc28be30c5d311888d9c2c3569f1848e8314c3ea631b705798586ccb420c5d0ec988e44530176f1848e82d6c3eb60af30af98566c2cb6091b1e648288aa5e3096d0ab685d5285e30c5d13c8829aab9e3091d06299c3c418ba1e1b048d87bcc2be60a5b0fad8784cb6e170f1848e8220c3dba2c2505495fdc618a60a6b04b582bcc17e60b5b0aad87d4c15660a92adb8cea2415256b71848e8314c163a08830f6e85d543ea616e305495b5c610020c230acd82bcc19e61f6b0ac0834842ae96971848e858d44d060a34a8b8c31743f061f52a0b8c7c442ba21e0b068582bcc2be6161b0f3582004123a1635051a88a0413820c5d0ae887af42e163e0506115b1c6d36208e13c3882bcc13163fdd38385e1c614d6159b18db88a04de617071848e8314c2c3673b10b1a879ac12d615f305f982e6c2ab60c230ac98764c156616bd32d05cec61002091d119c8270418ba15d1068585c2c2be61ff30f3587e6c146a1ebd06115a6c6123a0c531f35889ac3b260a23061187f4c3dba6230a758c7e14ed63098505db55ac62cb6095b2358c2bcc2be6161b05ad82e6ce5637cb1061154ac62fd21f04b158c31743f060c22be58c247418a60a43042187d4c53020c5cb258c2ba418b944b18ed685e54131958b1861d875ec69f948b1868e8294c2e461f230bc9502c667021798bf98c3054142a1fd4b798d88c418454f318ab98eeac144557318fa1822e2ce630bf115c4877c42be217310b8485ec4a3a2099f0f4f8bef2fa63312105d3574c614a617250bd987ecc2e72161d1bd085beaf2630c710f82564c68262091cb498c7b8c17621e930f78875e416094131867e85df418b95e31ab4885e5adc631da30f49538c62f622d4ebb18c2f6c12f634fcb318c31c43de1463184008e0142be22dc70f988aef2e4630aed0fa1823d2c463091d0629960c43ea60b5b0fad82bcc2be6165b048d88dac2b255831848e8314c3f060ab3062e937442b2540318f56824caffa30c530ee582d6c3ea616430f12824e2cfa30bf115c482594104a1625053c85c24166208f8b1e8c314c2c360b5b3fc0577462c862dc8b6e8cb1f418a54dd19f888586aeba30bf106298351414f145d185f887ffc2eda16c90be482592e3a316a306465474617e20ac912b450746169a080d044657b463ffe1fc906a6875b2eda316c1054655b46123a1e8b122487fcc2d7a1d5b0ac952b46123a0c53044582a2c3d160af30af987fcc2c360b9b0ead9be042b2544d1840082474b382645104f787c043d3a1f292fa885f3afea323e3044c57d46b4a243510ec98596c12b60af30af98352c2b5609190bf482114104a5f11046750d4612320845046787a8cdca2082534a88564c12b615f30ad597c42d2a30c530f71878143ea60b5b05798222c3d564420b728c314c2fd2582105a58564c3de61ee311a45694618a61eb90adc85fa4b0420b4b04228764c2b261ef3046787b8c2eb62598b228c2474e8221d930b2d8796c12b61d5b057987bcc2be61ff306798262c1a96082b067582d6c12561eeb0ad582e6c3d1675910f8b878dc153a39dd15c487ae42b725820bac8d2a44b5225691053c9a64415ce7190b4c8c7ae42b7243c0b8c8c2004ed2273c121e08a26c3e62251d2748c5c842b017691a47091b82ad23080105f882f442fa21ef0ad48c2d5c15ce2b88a548df044aa2215e93b889b244174a471115c45b24610020bf1384885604962208c10f78830141762359904b25c24618a65cc1378887d4c144a5f11846282592de233d010bfc8d26aee230a650ed29ec448e2351012e605ec4610021581218892c4617e238050af8834c44e31431184008230415821ef106388203419195511ac8887ae42b720a652c105644612327e1115c4960843dd22e350bb089472fc23080105f88314c18220a110680973042fd223c90412895743ea63d010562833c415f14211854182b62f823080105f882f443fa256c0ba08c200417e20c5304dc95a84cbc20bd10be887f443c6e0b5705749f7843de21ea529f082bcc2cb615930f718f124123a1f5b0af98246c749153e18595996843dc60b04bef0c222c3d160af30ff9996843ab6292eb2f0c2004eec251e11cee9a68417361721176e5478610020ae7247091b8457121d8b1785857cc2e420ce11e3e51b86100272e10b9085a8451460898b970c2004a9c20af30fa58cc0419c22b4b0ac0892cc103154e18400833cc1a961581040c8338458b948e18400824743b7a25e90b748564c2b02155b06708bb4aeec30ce905749a6843b46080105f89d9843d4a0ba50594824a48ac20af30fa58cc0419c22721040882844fcc1)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x276ab4bcc7a7c73ba1e2f263c82e6c3bc6313cbf3cc2004123a0a150b0a823bc2f9e1dcd0ef18a72cb4f33f5d06a65a9e613a275f10f685c9e652fa0b5aa93cc782c3da16279849e830f410a57c799f818553ab8f31d970ee68585a98f31f5f0ee687a7aa8f31f550666591e614323b00a23cc247418a61e23049185a4a90f30cdf041687c7aa0f31f5f041682c7a80f31f530f828834c2eb56fb98ae68585a9f7337d3048e5dee63de6160aabdcc3474114a1f3904be8f482b7730c01051d82dec1682161905cc58ee6123a1d9d117582c7abb731ebd05a65b6e63af61ec738dc5d6e63fca0a070f0382f6c18760ac724dc5a6e6a3720c52a4dcc75ece37308a72f5c546e613e67c890af98290cebd15eb9868e8ce0480b21f9305cc825f42eb946b9a2548288af573091d06298586c16b616db16b483172c573165b04ad82bcc2be6098b0ad5952e2e9731d9505a0552e67fba0964b25cc57d43c3d44b985018a572f17365f126ec562e6184653f13e4498a2444d550b98bd1900c2c17309ad0499502e617a67631055357ce618da17f51eb053ce62b8a09690f7c55ce616d20b40b39cc2004489615d10b8c827443d820c91182554ce6100216e10b1a82f0411315d39868e8776c3c760bdb049d85c9c138e7ed8bc9cc34743bb61e3b05ed824ec2e4e09c710f187e4afc7308a728ec82ff43f254e39922587c62ec730bf105628f4042f461ff90612823e415621708b91cc200417e21fff05e885f443fa20831062b828dc126e1f370504909643bae603939ec520e6db32090505ab540e6148a0ab6b01cc7cb43c5a0ab70beb85e5c3f0a4dd932f89d7644ed6159305118796c4e225458b9ecd976411e60ab70bcb87e149bb256d138ec53766e5320c52baecc278c2dc673e8b2ecd3b6418460b9b0af982a2c8eb21796b8ecc7ca4bc6151d9868e87b1c114e7ed98bae87e4c107a1792a76cc247418a61797266c85af415660c5d0b0d8246c15e615f30b758566c3eb65a9905115b36619aa0b40a66cdd96414465b590bfa8247418a67759062e85cf43f061ebd0fa985d6c3de61deb06a69e5642fad77598b0d82bcc111647598f9499164bc615b59848e87fd4c6b20c5d2aac8586ac6b3091d0b9e87af4f2b217d706a6857acaab30af30b75951628ab31f290f685e5661a3a1f6d0faa85874168e1f4705ed830ec158e08870bae856543e697659848e8566c17360af30af982cac2c360a8b062e9b664137a7a98a12cc247488b20c5d0b0d82bcc11166058aa2cdaa6418a564598f4282d5a88b36799051182e6c2be60a8b302c5c166110a0aa50b82581669f321796a02cc347481623381069e8214a9f3309e10f9485bc2af331e85048259e6618a61e8338cc8308c2b360af30af58306c16b616db0fa99a664eb316d99855287a94bc6175998fff82d5c144a17e305d9879d416d9699984aa82f8c1a997199848e8314c3f0609bd0b5e87d4c2eb61ef30b9591a642e0a0b56a34cc2a94f533088505ab56a663ea66a99851987f4c11197299b9f48594c8be2091ca14cc2004123a0cf30b79827cc2fe63cab057987bcc2be61ff30f908596c10d61f5b058d9adc418b97f19848e8314c19e609f33e4482bcc2be616bd0fc18596c3eb65b70a58cd5ac4cc3208430b2a94fc4f9120c23051a8566c3b366da9057987bcc1316084b0eb5833ac1836161b044d82d6c2db6176b0f758206c3e360adb201459866abd25a191e558cc82b4330801048e877543caa0a5535f494fc4f9120c230ac08566c3b3608c1057987bcc1316084b0eb5833ac1836161b044d82d6c2db6176b0f758206c3e360adb04068317480521edd06465afa6148653e919905cfa6ede269f0a9f4c314c19e609f3242482bcc2be651293af4c7d6c3ea555e9bd748290c93d20a5520f495ba4909149e9848e8e374146a4ff12178507a610021e55052a85604add20c951d0255ba6b9e27ca904c29a7c2f5d30801048e94fc4f9120c230b1a828d42b361e550579856042c360a95062e553a6123a0c5339b48240c1a0668e98fe18566c17361f9b0579857cc3fe60cf304c5879ac2e166768abb4d6da41001676984008cc842c6a5b699fee889ac138215d0b9b4d83242ae64e29275495824a3526da921348200418a631a1062194fc41846159b05798306c113616db0f4187d4c15c61e2505d99e9a43faa17bd056093a42f4d30bf1048e87ffc177a095536e882f2416d9426986299b1a43f0635e8b634d4fc4f9120c230acd8766c17360af30f79857cc2d96089b0ae58256c3f326ba90400824743e4215bd0ac08564c3e820cc10ad282362d7530801062987f54158215810b9085ef415c635e8b6d4c20042caa084329f88308c3faa159b056082bccdae21d6b1690546a61506091d062e9faa616361ff30bf98cc829d534ff13e549e2a2ad53091d062987af42d7a1f83051a87d4c12d61fd305f98556c15257ca985ad87d6c15e615f305358566c123644a9b4b88308af153091d06299dca4146a0a6b04b594fc415e60bf30b0d8556cc7920c5cbb94c2004123a73290eaa87af4a7e27c8914ac858d2e6530801048e831742c360b1b057987fcc3c160a6b0acd8596c2fe616350611832542b020aa12f14544a618a6165318db82614b9e15e299eb58219413a14e29848e921241446159b0ecd82e6c15e61ef30af98262c10961d6b06758306c2c36089b05ad85b6c2ed61eeb040d87c6c15b61e6b04ad900a42c6a40091948500a61002091d062993b243faa1f15064a822542d6a1581062e834841642172136e498f263f0616bd0fa985a8c15256dc985f88314c3ffe17bd36b882b8c13c61f532798875b42d46086505528569412661fc904d685c229d93080105f88247418a61fff0eea87c842b021f410460833046cb20c5d0f5e8595412aa15bd0f5a820342b260bb50f869c744154a15ad0fa987fc4cc8160c9840082474bb120b1d044a99e242c6a1fd50f9082a0c909215810fa0823041982754905ad82bcc1396159b051185e943db1754986298bef41446) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1655062e5c15610020bf10fff8320415021fe104088304414220b0906338559c13ce17e7048b82c5c112e1e9704dc9f652872b33812c925f656d1ca6b152aca87994e4f22fbcaacad6654d32a0c170f969da52b32b619534cac599c452209e1061697052c32b0c173b4a823cc148a489522ac8599aed2b1d970b3387ca43da21e0b068585c2c4dfa0af30af987fcc2c361e9b05ad8256c3f360c2314509f2c4f8c94495868e9c51414060b3d055a522563c16170b057987fcc2c360b5b0fcd8a2842ece17b936dc85fd48e2b0c3b11f09d09493896b15860085984802a4815390a8305c3bc20be10b3382d0444c2083b0f058342c2e1626fd061d82bcc2be61ff30f538586c3d360b5b04ad87e6c580228a106119f2c4f8ca17f50ecb8291455a57215be0a830b42ccd62158b419a3143ea57c159130970563c160d0b0b8589bf415e615f30ff98586c3cd61f9b2254520565f7a0b5b05798782c44c1401584e68599c87ca157317de8765c16b61f5b0f96824b415e615f3060b8585c14d6091b148150f96c3ca69e50ecb87e14808a0c170f168585cebb2226115488564ad3cb1f2d060b8225415063a04b0f2dfb9489ca1d96bf72c7e14f1724dd918db82bcc2c360b5b29728305c3c5a161722828aa4444c152e5848e9d394a7e20c23051a82e6c2b7a313cba72c2474ad521ebd1c6e513963e5a092d13618305ad1cb1e290bf2827943bca3a410b33876ec2f76087b0f6882f6c1876093b0f058342c2e1626fd04bd85c9c3d8e15a70579857cc3fe6161b0f4d82d6c15161e6b04ad87e6c5f7a28a1061185d9cf9627c650ecb8ce0484ca16612332827343e5a6971060b5199644821f9323128585c15ce0bcd0f42831c42be14265a8329b6e2f8cb091d062987e1488ca0c5d0b5e87e0cb3494465848e8314c163a1edd04a182acc2d255065848e83474139a47a5062e87d7413ba175d1aa8991e4182d47a5862987e0c3ea61ec5324287a0c733553a5857982d6c5f7943a58f058342c2e160af30af987fcc2c3608cb0fcd8ee2af34b77850f0e566963ea61fd30b4952696123a0c5d36528288c18461e83375257a962b660964b752c2fc4123a0c53062e87e0c137a1f190fa58232c15e615f305ad856ac3ea61e4504a282592d94b08010acd82e6c15e615f306798232c3e3208990b748e68ae14b0bf5234292492c14b0a8305348bf82fe4b08010b0d82c6c15e61ff30fa5829ac2fe61f192d92c28d4a67233e2a592c2fd48d0a5d24a992c587415da16ed3e92d27142f115d258fb685874168e1f4705ed830ec154e08a72c92c7e4cd24b462504295249655024b8505a3830ec17b608a705539b8963f264a2504295d89618761f470f538db6a8c4b0d1d05298344c16267604a512c347414a61e630531908962eba091305e95709610e23248b612c7ca460814c258f9489e2ae84b398b173e95a12c84b0b1b17d187fccb04b17f311845a09619620cf8a412c2eccc04a34590b6d5809610020bf105d987b6c13b615db0f79857cc3fe616f30ac5830ac3e56164b0b8482ec43f921f0505789b51419420c790f9885602ab8b0c19050c9c3e28b8b0c8d0ef88bb6c3dd569c585d8857c2938b3b5b05295c71612f20c78a8e2c78ec787a175ca0e2c2474920a1f193b62992c29d8b0b130bae5db1610021f191f6e982128d8b098b33a282bcc1906275aa562c8604480a5f44a962c200417e20a710f649a9e2b98b1ee30ff18767a998b1dbb0bdd82f6c1876097b0b9387b1cbd7168c58b858e74c3fe61f830fcd8308a818b096d042887f22be8b0801048e826a42b522ee6aba2c2fd45a756745848e8262c3b160af30af98566c123662b0a9a2c20042ba21ed1069082542ba8b1f2905785b516144a0b04a6a2c2f6c2e4d754586a582cac2fd20904a2a2c2c14bf825798aca2c790c14a20d38a4a2c2784f889714586008347410761d7b044387b1c2eba32cb0ffe832d43daa157d05a0878843b316a45841d8ca94187617bb0f5395e147ac17c458bcb9d114c88a4c45863297a12e88b16f10432827c2c88b088b054585a2c15e615f305f98586c1736096b235c501163f0a7b84bfc2c5eec3e8e1ea71eb09de162c3a57858bf89b21414a547858f6a82d02f70b233927f88e812d70b6505042952e162fe20a530bdd87d1c3d4e3d610b0e82eb42f5a7484bac2c314c3ffe0d4d0f2685acc2ed9598586298594c3d063bab0be15461615aa16d520c2c5d74172a0b40af42c79945f7a0b5b1a2c978c2ad0b1ec7045394c128d0b17f1052982b1c3d8e0bdb061d82d1c2f761ea71eb085874d90b086d0fd69d21646c21788aa42d9414196964858f4185b62890b175d05ca9b362b10b091d05748346418ba1fa3057c5821619d21580a042c314c2ea61f170f1b8e77472fa2b88ab82c200419e615810458831a4fea16b05998489d8a960b15810b7483172a60b0d1d32829f8e410a60cb5055a879f4127a175caa82c31e4e0b1650590f1834728a0b091d0ac98764c13c63a48a482c20043ac20ce10ac05841610020b1b180987fcc3ac20ce11c895d8162eba0c6305e95981617e216af0eeb8305c2e116a058567820bc19626630a902c2004123a15730bbe833f49d6276f92002828542c2a087704778233c2f9e1da306388778cb4f21e92a002c2004123a63f929fc876a43d6e160f057b87bdc3b460c710ef187a4ce7f32f11382c54fe6b3f2091cb1fcc55dc3d9e1e9f0f1787ca49bf31da30658831c43bc61e93166e87bc2b3f30c5d0b0d8786c16360af30f7987fcc1116165b0b9585fcccdf176f98ee6828b42ced66f9840082fc4e5f25cf90be887f44907172f98b0b8239c15ce1da30ef187a4ab9f308013c7c87ca47d6268f90ef88e04c649178f99a489b8c43b6d68f98f948fac42be170f9ab9c85d72a1f30d1d0ab4875a4b772175cafbcc7fccdef317f31f5853de61002091d062983054142a1f2f04f785dbc3faa53f10535879ac12d60af30af982fcc16b60b9b0aad8c56acaf31db931448f9aaf2f316e31a02565e63b9a) (ReplayFast.packedGroup 6 0x3a410ffa9fcb63b76668d0bdd5bcb6d48a712ca796c782c48a20af30b0d964c28e5b1d8b2f168da82b65b0a530bfb8343c2b1e40b8a996c5fc414a60cad05568343c3f3e0c5f060e87fd4ca5b0b470fa382f6c18761ddb05639f8b2e25b6e8d2896dfe148d0a0c3b3f16c221ce7e95e2d9078964c2dc5b08f30f3b97b32ec5b091d1210820e42dba4210bd16dc0b414455a2d848e8782c1a16170b122882bcc2be61ff30eb587dac16b6169b0fcd85ad49faa2fbd0411832f415061dfcb816d273418a5502d8eed820ec17b60c3b05a385eec7c814fcd9b2085872ef9b0c7731e655f362b0e1d8705ed87f6c168e16a71b6d52f3648a255cd04e854f36c69a51ccb1e6d37343f2e09b70f3398b3474814dcd8fcb826dce39955cd85f88be042f22678d10318da84ef1949cdb1a68d7a2e39b1e6730265473618a61e0b137e82bcc6fd95ecd8bf895334195208a9063b87e5c3f6e1d770bbb826dc3cce17890ffa98b363b7617bb05ed830ec3e0e083b3a66c7b1ce7e954cd8fcb8799cf19944cdbb1296a32f19b0c01068e95d343c2a0915055782fbc183e1ff53fc29bd36187608873ba6c580c2e69574d8bbb94d32ce9b16fb0f7d82f6c3fb60b4705dd85a9cf349534d8ebb92132c69b091d06118288c3f063062b6a6c7d6c11b615f30ff9827cc17167f8cbca6c2fc418a60c230511875643eb21759138b82592fc9b1e0b29d290e92dc9b424d17de82d6c3eb608db0579857cc3fe61e0b04f982e2ca49b15d13fc682742849b43a50ae882744a89a2063305292692a89b091b058d857cc3fe61d8b0bf99fe32909b1fb704db85fd4c09b4685328298632ff1b080105f8832443e22378abbc6ca5944f021708b3c6c200417e2091b058d857cc3fe61d8b0bf985c24871b27810ac05f6362c36091b058d82bcc2be61ff304458762c2fe674d4acc6c7ffc12ed698d8ae88274419221f11182558636e81a7f0ca0c6c2004d61a091caf46c5794dd1b0be5160082a9c3d4e668d85ed830ec3e0e7434ad46c221cad096a8d84008314c3ea60b5b05798782cb21a15d104e8856042eb21d5905c88bfaa891b17f11cc595a14187617bb0fa385874c11b08ed06769f492fe1b1ff523429fe14d48a0c3b04439f7d2ce1b0a53042987e4c14c6233cb586c3054142a16150f8087a749de9430d8eed820ec3c765d3905ed830ec127617270f538271cd249590d8f059b092d21b0a452a1a8776c17b616270b938238c10a55e0d8ed6826543d194e0d85e685a7aec1b0a530bb9875cc17a5460d861d9f8e2f41b1675390685a1c5cba2c00b906c787448c21674b106c30b4179a1e1ebe06c32c43be20cf92606cfc6c1915740db522950d2a81b440d068e590363f8209b0a206c7d543eda17350666856549d89700d8600826542e6a1f55066a8e3846ab96ff5befa93fd61a3a1dad04ca87cd465961f550bae82834107a1e8cb9fac3474a86a44b93efa50fd62f461f52befac30041a3a0ab5065a856543b2a65f5a3c285d728beb175d046a85d0c3af969f58bf8820ec654a0c3b0b7685eecb06a5f390bc45bbd618e27e78a77ada3d4cdea1f29043b59bd6c66a176f05fa90bd410ee0a99345a8287c3dfa52b4a17ac55cc5f7a0a1f05ad82bcc14d60c3505be9a2d410ed78f5861d963d610765434b47adb2d410ee1f29375a87fd48d0a7f85061d820ec178e0b272f5a8287c2ae61f850f3a94dd2d6eb098b157b82bcc636d5375862995d14c2ea15d1293a8262c17160af30ff987aac2b3608db05118308c3d061f592f5287d4ac2eb0c530f058342c2e160af30af987fcc3d36095b0fcd8308c145a24350ac982acc1285527585f885fc416220c910b84833242f12086d0f0e82d1c2e8e0bdb0fed8561c18f61e8731da82e6c2f361f9b0af982fcc3fe60a8b0ed585c2c13a21ec90ee482bc412ca09310fa282322c76b0c01068e8288c18461f030bc1859d42b2a0b350610878d42eba0b410ed085e8419ea3ba10ebe87db43e255eb5b282934d2dd6b176f061a829ac15e60b5b17de94ad4143e0bf5255ad1a14670268b4a95ac7e142c5a25d8a15ac2fc43c9208490f865b2d616fa63350bb787bf4143e08773c5ac7ca417ea68b5a3429fe14187608a70fc98214cea6a0c2d379ac2fc4106a1e6b04b5857cc17e60d0b0b45857443be208492a9a8828ac66b0c010ffa9fe141876083b321a534d6926a75358f4285f3aaa6b0d1d058985d741962096304675a4d68c4a5034a49ad2c94906a08ef061d82f34fc720ce3331a82bcc2bd67a3506a6598d6111615f13d1ac31c42f9d5a358fc287bf49ef14a35862982594656a2b90b11ac5fd4c06a5435241a9b0d618764c3584439d0d6892a3e06aa1ac3004c86b1de105f082d02f06b0af3054d560d654fa0a52b41ac30ec906b1f471f2e9bf52a06b0bcd0477580d6107632a5061d82bb4dfab49c511f053f5614a21e430aba55f5610020bf104e88574411220a911bc552f56920a43d50f8c54f562dce41c50f3350f56113208010af8877c42d4215c10ac0557563d920950b2eac2fc4144626fd0acd8ef945f023f52b8eac7bdc18e261d58af89c164fdab3711044557b563b7617bb043d82f6c1876093b0b9387b1c2b4e5454b56ac9ba42b354ad584008247419e6161b27aa50b563b724944be6ac3004ab8a0d1cb66ac306416814cd58fb682b32e9ab15f10ef88200417e20b310f988a5a2d1ab5f550af8523561a2608ed06665435610020bf104388f6a2feab35a90ac057d561002675505f853d5618ba1d550ac055d5615421580b3aac77c45d463968bdaada5547fba098b0ec582bcc2be60a6b0acd8246c8d715d558f328bef416b61f5b0579857cc3c1609f3199082742d2ab5c1504e8525562b161708b8aad0554a2ab69b904419212282ab23092d2a5f95614d61e6b29f882bcc2be6161b05ad82e6cf9617a559a4b858d2b4ab08010b1a828d4152a25bca92ad21242d060c5304f993ee4f91215f30fc19d7a2a8ab172d19c09b89288ab0a23064185a0ca2e168558b2a8a20290ab))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdb0b7d82a9c16720bd30614974c43d994ffdabfe9a0d43ff557fd84fc8e1f41946093123b68764ad7fb160321fe83394fbf953fd8bf090eb42e7543fd947982662fbfb0a990bdc833dc6ca20a0f2aae9cab4168e0c3b05ed826ec3ff608a7055391b7410a609f7041295bf42dee49bd3e7e55bf614a6387d0ab18598c126209b105e992d743f120d1317b18783af9fb527d2f88573f63d0a09f6b67ec914448154cfd852287ddae9fb16830562942e2c9fb0ab5065a923f43c420b3d32fa523f618024f7d0acc82984168140fd94e58778ce7f15f7d860092df41a394f7d868e9adf4156a0cb50acc82e54b6fb157d0bae5adf689720d1ca5bec23548909737d86008347499ba6505046a83354830a0ab4a6bec2c4c8619757d841d830ecdfaa23e10b928cd6ab2fb091d06298240c1a0617530faf855dc2ae6659caf3ed241445c56e7d8af89fb541609767d849682ddcc67a099ea33ec3364a73a1e68ad3ec30041a3a1d690ab494ab2a4fb1eab0ad582bcc2be60cf304c582a2ce9a9747d841d951f63af61ec7223ec2e64f9aa1798ac3ec5fc4154e15a705ed824ec168e087b0b0e9b4743c396fbd84db87e14171d77bd855382f6c168e555ca3dec2fc418a6098b05ad85c243ea617310f41936f42f857dbd8fd682874fa62243ca6dec2e6c75227444aadec7fcc10862da2a2ded40b42fe179bda45882b7ab37b0a352d2a92152937b6e9d04db5c6f618020d1d0610989e410a97ebd96508ec444ac16ebd8400824742dea7e5533ee9c554d0aa0a34ad5ec7d6c77796abd86298764c2b2645050b519e5e2857b4cbd048e85fcc4bd23da2a65ec247419e617f3057987fcc2b36165b058d8564c3b2657810f6e896a2817b157320428e7742b360b9b0579857cc19e60c5b05458256c46122add0ac95ccf6d5aa1fc2a99ec7b14c909633d84009f6748a7a15810438855541a9a15eb35ee877aa8a7b08b1064a832348b8a35f90b755c4f63ab62930a89ec5cc4135a1f0ca09ec24742f6216250f78825944b2671c5251e82a0c120a09e9062e5a8f63fc62698a51ec2fc4123a0c530561858cc2ab209390fa98c46c17920bb30ede87fa2887b17090ff283324c7ba1788a41ec2f4c2cc60b92a81ec2fc43fe2092916f15ff763ad209630efc5bf7615da1f43067a5df76636215830b3a59f762dea7e5525ce5ef7610160c0b35eec2bcc3de6088b0ac591872c7bb17f10f84821b474fa08a4b6eec79945f7a0b5b0fad8236c15e615f30ff98222c13e62d9105c59b272c3bb1e6517de82d6c3eb60af30af98222c3e9609f325ea51b762c060a450fc956b7614c20cb4b56ec2b1c2eb94add8faa82b32e5bb159b05cd82bcc2be6098b054591872d9bb1f550bba533763e5a5484ba6ed9414fbe954dd85229d6e2c9bb1fdb0bfd857e2f1bb161f0ab99a3761162380525ae95d72a1bb1dad059682654131a39591eb05bd761a92096504d68ae42aebb091d0ec98268c2d460c5d31188e7e296bb161b048d82bcc2be6088b0ec58c7e2babb0b8f067b855cc4ab9755d8fb68c182aabb17f10f0e8b4ec9f99795d840082fc488ba1df10af885cc4f8ba57050ac089c8415e617f304e487d2c3d56159b0ff98259411320b1b05ac87b1414d26ea50be15f17610020bf10b50876c43e321709187e87d2a88bb0801048e8222c2d160af305f9833cc2c360ccb0ac08226459c61f18a7cec78cc1519779d841d875ec3d8e40b119c09f35417316b9d85359e952973b16f50f2a828d2a73b08010b6c87b0419b17d9d8679827cc15e615f304458762c8c39659d840082fc42f8640850acd82e6c15e615f306798262c15162fc8af4ec24b442816e9d840082fc43cca2fbd05ad87d6c11b60af30af987fcc111609f305c58bf22853b17f10529824b4bcc16c9da86a857c2993b0c53358e9f6343b26225f0f5187d4cc7a2489d8fad8236c15e615f30ff98222c13e60b8b3a6a53c76123a179d0fce85a5c2e6e447905bb9ac762cb61d5b16e382bcc3fe60929067987a2c8c616d1d8bd68c5029a3b0bf1062982314c5720c25051285c243ea609ad14de5c47618a60b5b15c89eae2823b16a30f628d432bc3b087b169d824ec2b4e2c00ab0ec556412c9661d945a824e28c3b2b8935825e87617e20c532c769a3b4d6ea165b0f2d8256c2ab656b112e5917b47fba0af30f79857cc17e60cf3050585eac3dd6081b0685856ac1736096b04e88574414466579273687fc43b92304b04b2858cc5f8573ed8bf88294c2f761f471d20832b4155a1feca6f6c3004156a0cb50eca9b3628bdb091d06298596c12b60af30af98586c16b60b9b222a8308abddb0c01068e82ad4a30a0cb4ab76c7cd42b2a175d043e961b2b5db08df0b0198bb295db31a112288da84c9d962ed8600820ec3af6088705cc832d4156a0a613a5c593b67d6241aca276c28b4e1da58ed8ec99a3b62d4609a33c5c5c3b62cb6095b23b682bcc2be608b10b98833cc1a16304b1f58827428edb165b1c0296db615e60cf31f5852db62fe20a5322b6832b4155a756d2996820742bca46acbab6c5f9413ca46ad0ff6515b6d2da09e53f968e902d2db0d1d395698ab418761ffd050189372fcdb59790ee6931b414454e6d85f8824742e1253450b8898e2413ba1e94b536c262c3b160b8b0579857cc3fe6159b048d8236cf4594c6dbaec8564c2cb60af32236c586c16b6702cac36c7db4a8f1686d8b0d82d6cf961706d8bc2941b6bf5a3fdd3726501b63d820ca10ac057eb613161d8b05c582bcc2be61ff30fa58566c13e6091b046d8bef418467dad051150eb6187672acbed6c24745e16358b271c536b6d31a6d4d2a269fe3415e648490acd9c0b2d35b1ff53d56526b6187671ad8fa387a9c580236daa0d6c2fc413a22f810bc885c24cf1a27812c988a5928d5b6c350fa35eab6d48a5aadb9569aab618764aad84439d332e55b1ea7285654ab6a38a0b40b156dfc34d48a2c01055387a9c17b60c3b0f8387b1cfbe944ad8f9a9e2b63e0e088705ed830ec154e50ad96009fe12c15b) (ReplayFast.packedGroup 6 0x91d0629908cc12060d030ef7855dc3b721f293919978cc8c660b1eaf19c57d43f860b9b1135857cc46f22f6aa319d68ccb2f97a33aa1a930d2b46758833519ce62ca86a6c42b919c598413c2696d058f508cef4a60c770edc92f4c2ae61e6517de87ddc16b61f5b0579857cc3c160a6b04f99ff4c2cc25e52bfe9ddf4c14ee2ad32a1a9794aefa708010afa975542ba21635051a9af4e13825754a5e9d254c123265530fbb9794cb1065435053b857d46ca27b552e0a856dc8d0a674d3956876442f723381061d8a3cc2e0e0b2704538214c3f260ce32c5c85e0c96a65cd3067985fcc90920af30ff9829ac16366970ae69c200418020d1d0ac085d04192a0b410b1a85e8414d67e5521fe832e415e60d3d0fe28282c13160d4b059585d74176e09511fee85cf4a58a52b0a5a9c30041a3a092105a082084af9a5d2504cc825f413aa6fdd04495954eb2a60a770afa9e872b2a7468535be9863292a716612f2987ddc857a332134b6829dabca77163061d96a34db720a770bdc8d9442b6d7a53b349859843b721f2904f087b847d621e61067985bcc13e61df30bf982bcc3de615f305f987fcc11161eab0acd82d2c1796172b0f6d8762c3eb6162b058d8bef4857a6b932bc195a4c110d6b9385f89a64ce2c60c3b0f6396a34db7233810bdc8293cf45a5d250f0f904f42e12428316ea5a64ed2da0c9ea4c9c300410761d7b044387b1c892a0b4135be96b743b317693ad4695a4e18767162b349c26e4f52546938af19f782f52708013b319144c14021f293c6e9544cd1262fbd05ad8236c15e61ff30f058222c17161df12e89857c2d12740131ac28222c15160af30af98282c13160d0b258983324d31a71631725830ec8d0a088722f152c4e17e217090b8889e0415a21ef504a85744e10020bf10b60834c4536955138ab99fd8c6b09451384009044c2c3e1f292e09855cc857a7b630ac05044e3e525c132709855ccec254e13a00993f8aec27080117de9b77416b61f5b0ecf82bcc2be635ff0445827cca9c62f2d0af85704e1002161b048d82c6c96ba0af30af987fcc3c16088b0ec585fcc2be259e30ac05004e2bb2255d1a589bf8ed3ea512ca7f1c20048cc644e30ac09c78c11160a8b3fb182bcc2be60b4f05ad82e6c2f72757d241a830ec110e1ec73d169178e2bea73f5064f5678e17e21db127d185c22e3c708010ef8857c410e208a10ed89ed8c17e21d9f1aff9538c15e6098b0b6585c243f320849062493e8c12161ef30ae585b6411b20a831d8c5538e3c16229120715138e19e642bd057982d3cb58617b90afa9d5f481c75aad064f5fd8e11161e8b2b6882bcc3fe61d5b0ec992b44cb417b63848e94d8c3d1656d10ff99c4f2a6c70bf1048e877c42be217310ed885c2413160af30b2d891642b260c5d0b5e8f62292c708c533e85c58e2fe217bb0fa394c9282c71ec704538a102bcc70c530b6287a44deb976638f949ee8cccc761dd2331d498c2d160bf306658226418d2445ca931c20043be215f13231833cc15e61f4b044c85704f2b96463840092f54119615f3068593e8c11625102a831c200417e216a10ac087b04abaa0ad0a7d1c200417e2084906988bcb415a17ba38600834748e8661a30f0a824549b4615f50fb79dd345d7a4834a6d1d6b0c15e60cf304c582d6c5f7a72ad061d8221cee9a55c30fb75868ed64636513f51c314cb10646c33451949f4e306468539568bef467020c3b2e928229c3c3e1f9306588338c3be2082f04458209415e63d0104c587d4c2c8650c2b451c347414a65883236182b3c8d0a72ad2aae8ce0418760b47045382f6c3f26085305539230ad6470d1d05299620c8d867bc30afa91a14e55a555d19c0830ec168e5d25045382f6c3c3e1f93042982a9ce5ba6e9d06718328c105e0c710af88222c19160a8b057987bcc2be6098b06a582cac2bd60b5b056d856ac984648c305675308e18a644230561894aca185442384008247418a617c337e18f4043e0a1f5304de85fa413665742b7e1c2fc418a60ca5061282894ce861708bde1d6b0c15e60cf304c58586c16b62fbd2ae19970cbb8774d536e1c2a2c9b8715f306859a632ab876445346a5970e1a3a0acf23429cab467020c3b045387e4c10a609630bae82c4c3c3e72dd3d165db0e18a657d5310a89bf28d875435238a930d2b587080105f88782c111615d104e8877c42be208490b60822843d922720aa61c222c15160af30af98262c1a1657d4a461c258ce187166321125430e17e20c5304b28f404198a1f530b84825b49049574384d082d32ce8760b90fa951d0e8486554323429a914e55a0c3b044390e0cea8543438acd87e6c15e61ff30b859a632ea8773f52ec15550e18020d1d1b289850c3c2a09150fb782a64f15a1734b0a1d1a14d48a4e42bf21c7bd414a2245104e85390e15325435367e9ba74ba4a64b918098bd8c2d8a17310ef88a34415154243a2c19ae0c6ca24c42b621d0eb4ad094c43868e8294c8d0a72ad061d8221c114e57832b4282b3c67021f9304298258c2cc6175d2aae8244c72b957838600834743c2a09150f9a87dbad70746853956830ec110e7d8321c1c5ee4189d7d83ab429760e2f7233810527857d45fc65d250b275160ee3062fbd24c185ee4d90549838aec9460ae307489d05ad5460e18020d1d36418d944d5061e15048a87dbc3e6a66838b0187c1c110e3f7306435aa0ee55a0c3b044395a14f9fa42838412820baf9070ab52fbe832d2d9070c4f2a419a5b4149d54838afa991144e860ab10ef85620e3c7626f31ea95220e18020d1d05d485ea43f520869062b82fdc191e098f0bc083104136e1db90f94973f48206490326819b40c5de617b91b28833dada0717b92eae5340e13c245031779855cc171d450384f08fac45de642bd05c75240e69fa43ad0ebd5440ef8ba1580b081c7d0c2e7141038b3094ff4d7fa0b8f2eae855cc993a17b90b7b93ff42aca0bc50ee288f8418761d7b0f23826641a6a54030f078892c13ed54038bf88294c657a1789067685874168e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc01068e9f06c3c2a0915068a9f3ac3ede0bf52b755f06ee83634fd2af5919ac14ed741b8f9496cb4ddd64473064f87e148415681b8b30917acdbd63eb104f082fd419e616f304f985fccf91231a1242490bacb65a0af30f79857cc3fe6165b04cd87d6c16367c6534c95b7aecbd60a771a7e957ae3fea73f4b2f5d3cac664145eb8600834743c2a09150b0f9f3ac3ede33213fc492c64acd55eeb8bfa95e0addd70bf5374653bae2ea2682abb75d62c4aae556ebb13597054f6aa6c8b0ec8916ac3eea3fdd0bc194fc4e55542ebbd8582472f9d71ff52256573aea6d6546b39859d3ae1002091d3f21827443f220c5133c696dac15e6159b06119f2c41086175b046d831743de61ff328aa8582c1716416aadb5c200419e60a0b04c5905aaa6d7080104b9879945f7a69b93f2182d6c2eb608db057987bcc3fe61e0b0b0582e2c13a21f910628905ae96261580bf35c21942d0a606ab735c31943cca62ab3135559aefe324298b335d89ac8cd76c8b2e0a9ed548b563fdd26d685742a4d7686b048e589ae3cca2fbd05ad87d6c15e615f304f99c1aaa8d71e0b0b8582bcc3fe61f9b28855a1aead524ff1062e5c1ae3c160a6b3955581ae1002091d25e69ed54b82a72ab0535879ac2ad653f10579857cc3fe60d4b0b0d82e6c15960a232ad582c742bba1719065082062ab57091d12c599ce28b570801048e8262c2b161d8b05c582bcc3de615f30ff9829ac2b36086b048d8236c146a798b13518308c3d7a0aa10baa5caae2c6a7a2b051a58aae2d5e7f251b69962ac19e60af30fa5829ac11320a3505349c02ab15708013e158560411960acb0af987fcc1a16156b15155bcae2d8a2ccaa795c33cc13e617f3242482bcc2be61ff30acd87d6c1636702ca995c55cc193d632b848e8314c12060d030f1b9a3a29a5715e128365d4ae2ae66c70aa95dc6f4e41a7ebd0ec18872ab25709c51ea85a4ae124a096d0fe45c4ae3c2a09153095ddd343edd412b85c79f8ae130a09f6af15c771470f96e2b846187d543eda0cf4ab15c9904e419662b8bae87eb4efb97a2b840085744d7a609d0a515c342ce4571d8b2926548ae2cb6095b05799370af8570801044c87c6488560d0b0af9879acb649442b84008574480da09d0b415c247418a67d8b064287b94e7961e2305a985cdc16ee0a4504228337c139e15730ec993c74b6da165ab9e5c76e48e960af538b1830ec107608870f639272c136e0c770afa9cfd414ed59cb86299d8e4a19549cb840082fc49e9666cb05e885f441a120c570f6b95dcce7ea1dd6b365c7ca42bea6ccb0b308fac4af0609f30af987d6cb9962fbd3fc55732e17ee54cab665d932c17ee08af2a65dcfd42d5d64cbbc65855ccb19578cbb7a59632e148a60cab465c314c7a0250c32865c7f8c3ea560cb8b0f82e3c193e543525b65bd2e857a4c4aa7a5c323c3bde15f539fa82c7a8e97091d06299352c12060d030f1b855dc3f865d8b0f948566c4dd2450aa6a5d252c3eae17b70f949652c148a540aaca5c7aacb6da760aa4a5dee2cd49609b7063b9792c2ae64cfcaf25de92c2cc24cfd215e8cc8414ee0bf534b65e92e99fa0bf532a95a92e3e52778b382596b0c15e60cf304c59570ca8964c4ba64e9662ce781544b85228587c171e0c9f05fa92db4909745bd2a1a5c12e2cc23eb104f082fd4ff1742bd05228587c171e6992bbc5df22c7d62357d17de51e2e3fea696cbdc5c200417e20bd10be885e5c988a1f2933b9940e2fb170bf53c055762e123a0c5304818340c2aee1db9399e8fac2f31759bd048e5662e10020bf12d45877c42be21fb105d8856041a62170904c582bcc2cb615930ec98578c99415a8b8f4587fcc3ab6159323498764ac5170bc1046c50a2eaed23a04be45cbef450d25ac2b645c33cc2fe60af30ff9829ac2b360b1b235c5622e3fea0a0eb445c314ca4aa570b05798782c2b3657d5051182e2c8d8a16831f1455c2e13160b5b3b6151c2e2fea0a0ebd85c5fccf91251552ade52c2e9afa7938b985cff7413161d8b05c582bcc2be61ff30acd8246c11b672b0b285c58a42f11450b85cd87e6c2be61ff3054585c2ca415510bb4368308ac2170bf105cd8ef942be6170905459a712ec171eab0ad5876ac15e615f305f9833cc15160b0b2905c57c4fde61df0a105d6b0c15e6161b05ad8bef486867a2caa05c2fc418a609451ca55e02e91067ff33a795a02e3d8e08a735c25c02e123a0c5d256a82ef47ca57ff385f88314c3c8a094506a287d5c115e17b70edc87ca4ede61d6f0ab987e1412ca1eab0ad5876ac15e615f305f9833cc15160b0b1f589a3e43be27ef338b1857d4187647330b575fbce100215d104e885b045e5976f3bbb985abc13c246853956830ec114e33810fc98338cf9e642f38f428773af9e71dcf373e831c4ba4a09aeba79c200417e27b7305e885f443dae1e370b9b85e5c988a1db90f9499dcc156e57730eeb9ddce55a65bb2abb9c57d485a967738fc29fd8c3de17b73bf5987e9410ca0c6530b982ddc18ee5953053b857d4a9d16d73aab9935ce1876083b3d19555ce3c0e1f471eb0858742fe20a5337ea88f8418e6295ab0b9c7e143d0a6bb30697830041a3a72730f0a824543bde161f223987dbccd06774cb939df1cc3ebe44733d568327af8e774732d1982c7c2bea63b8ba39d11ccb1066a330417511ce10020bf10afa9ed546ca25c15322289d0c2ba21ff113c082124dd7a4f9904508560412a277b90b7956ecea86a4bb2b5d9c5984b3654bb3ad468e62c2c060ab5065a830ec3e8e1ea71eb0858744e7a172705ed82b1cbef959b384f0986cc2c3e1f6f334195e0ac36769933b49820bafd67091d0629954cc3c46092306918207c16ee1db90f949bccc2cc23eb104f0833cc2de61f1f057987bcc2cb61deb04c98337cb51a16031cc59123418760cb504cf87d1c18aa164d053685872de677b3338b1857d418761f1f2399c20ec95597b33ad6182bccc6660cdf04c99370c12b56333ac41974ccb55a1f1eae99d1a146702633d2e928267aaa67) (ReplayFast.packedGroup 6 0x520aa213c31c455957827aa1a9a0eab04f0af30f798222c2de668f8a813dbf1c748160278b0192c2ca8697fc7860082e8412e16fc78edd85eec10f60bdb061d824ec2e4e1ec70ad396492978f0cf30bf982bcc3fe6165b058d91412bb8f161b058d82bcc3fe617f338355971e123a0c532723856742e3a0a9d04a9824649d8e1f5f0fc287bf42c5a40bca763c324c185a632b34638553c998e29a304d283194b5860af306798262c782637c104588ba42998f159b0fcd82bcc3fe60cf304c585c2c6f8168c78aec9dd1a918f5ac32ca59cb7415e629a304c582d6c2f4a6dc333985dd1e3c5e1e852d6182bcc19e6098b06a5820ac16560c5b22858a68c134a55472ee1831e29a8f080106508c6caaa8f08013f238304c8c3a0c71054595e64ea8a15f306508342c45217e47b73e834143f6231b2a723c247418a675870f118248c1a46098f04b78207c10be175f3dc38337c11e673872a2382734ff0e767caa23d8a1c18761ec704538ce04185a08530fc997e1c74824b252bc35fe1e3d0a0d2eafc3c21ec127615a7231295e1e133e0d2f0f4298cf2f70f15730fc287bf4a4564478b9c3c3214148a0845066f8273c2ae61efd0b1693c72eb0f450720c35561e86867a2d29e682744b30f6d4d0ae85a61ec81a0c00a4c3dba1c6c057187861d9461e2fe217bb21fd5061edd0e36032f43c30b488e56e878b0d8246c16360af30af987fcc3c161d8b0bf994932950f7f8d0ae85ca1e3f1e1e4f3143dcfb4e55942878ffa85c7af90f58fb22438fac419e60af30f058566cd2f54487848e963ec1306169121a18208c2ba21f3d0f058242c18ba0af30f7985b74b37616cb0eb582d6c2ed620031a3987e62e60f0d1d052985c8c3e4608a30f698274c17ea450727035541eedf65931377d5141e134a17a506328bef47d661f5b046d857cc3fe609f305c58fac4a4994e07b40382734b80e0adf0fc29081cb262161b058d82bcc3fe66f792d615081e857a3eb1288d5701e3e5a092d044f8567c13c244732203cd80c60261e8505975a01eeff6089f04f09ffec3dfa4ffb056f5ffee9ff60adf0b169446a9ff77bfb0bf85dfee2fe25dfb330d82b7cf7f708f30bc985c9c114e0bdb061d876ec87f71f4739f68f902bbf70b7d30fd82b7c3f0a59310b0d82c6c15e61ff30bf98fac4b5861fcd3fbd587ee11e617930b93906ec194d6efba92a8fac4d11576fb8b0d8246c16360af30af987fcc3c161d8b0bf99e3eaa5f709a50bd2831945f7a3eb30fad8236c2be61ff304f982e2cf1f73eb12bea563ee139615cb057987bcc19e6090b207dcfac4d3197f7b8acf961b43eaa0a471729832d2aef70c01068e87854122a0aef05f79f3ac3edd737b8aca85d72a6f759310b0d8246c8e5a4f2d3abd5b5ee2fea4d7bb7469b5caeaf70af30af987aac8af71f5b30bd991ec12c9697b84c185a441046762d0f68585ee17e20c530652858943c4a17090fa9832443d06527b0f6885f64187216d916768208aa4f7090b0b8587bcc3fe615cb0fcd992143fb20822aa3dd7b342e3d647b85f88314c3d8a16c50fa985c242c8608510f68825643eb27fd112028208a9f77166d05d95deee18a608c504b287894104a1f533ae887a0c3d462519047c58eee105a752aa1ddc262c3b160b8b0579857cc3fe6159b048d8236cb2627a2cacddc247411ba16dd0f6c5c6ee123a16dd066e82be283770bdb0b1d8776c190e52baa75dc347414a67fdd386159aee10022f8104e8895042f22438ca55dd73ac85d6244aa95dc77d49bd962bba6959b22cfcd57cbb9d958baac4b562fbd3d165d2ee134a29a2aa5dc7d7ca0f215730f7e98ee2b17717b93bce5a2ee18ca1e6537265c2ee3ffe165f04af828dc6606094eaf9dc247418a60b030b5a5dcee66423fdd292659cee18760bf52ab95ecee19e6443aad9dc7db417ea3060a59dc59848319733b8f8b85a5ce0a9633b855a832d4173217990530878841681753b868e8776c3c76793905ed824ec3e0e09c7328282ad4196a15950f3e85d72bc770bdb0b1d82b1c190e74dcab1dc2bd4d47608f30afa990ec193d6a3b8afa91a14d48a4c3b321d8327c67024b253106829da98771ee505229832cc8770a2d053b510ee3b163fdd2515560ee2b9a1676b41dc5fd4e2c669f5061d8221c3d8e737cbfedc29142e5d5fdb8bfa9bf6e2fe24bdb061d85eec3e8e1ea7160085874c11a76f8a5edc20ec110e1ec735be97bb4edf17ddbaa3590bac7d6274eaa6edca28412a175dba775859cc3eca16e50af282f94580208f305b987dcc63ea0aa70b5387a9c17b61fdb061d825ec3e0e16270ec3820ec3d8e539b057a876e42bea5b5b2bc19d36c18ae6f2d0eeb5d36ec19678db06479bcb4163d78db9a7e9c36c130a6e8d04175c36edeb64f5b2e6590af47d626f2d053b5bd6ede5a1f1ea7add732c857a6f2d053b87ca4b316082eadadc30041a3a16612a2d9a56c17520869062b82fdc191e098f05c79bef4136e1f292bfe932742ded695b840082fc49cb60bd10be8834243c6e1737234d82ada9cb760cb232d9e96ca86a1f1ea32dd50d4163d7a5baa1a85abce4b61f85053b5c96e857a0a770f949716a84b71dad3aae8d572b8b70801346e85604b8267b62aa2dc30041a3a1e15048a82c543dae08af0ef78207c2cba161f0fb785cd418ee0c990fc287ca4fec64c9d0ef88333c126250dd0bb182fe2a737091d06299866c3c46092305a985cdc19be0a930b2d82bcc19e6098b0edc8ff74a4563eb105bb5866e10020bf12d4d82f442fa20d090f1b82adc3b72469b8bcb9ea6e3e526772ad4dc247418a6689b04818340c2ea61f5f05e18566c15e60cf304c5876e47fba15770fc28fac48a15689b84dc97c6c3ade17b70f9487e14b296540aaf8dda06c8c364e1b3c8d9ec6c136e5435053b5ec6eb82a7b553645916ac7fba706b395582bcc3cd653f10b0d82d6c2be60b9b0511949ac3eed791b8f949446c171e543522398327aa2371f85215e96b0c8a160af322368288a9c37161f063b9586e3e52661b8fc2913b28c37))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdb061d82b4412f6083b0f6385984d6fa447d057382e642ece176904128d4028c1f46170fdb831dc136e69971bbd9aaf42cb60af305ad9dfdce32e09e51d20876ec2f761fbb05ed830ec2c76097b041d87b1ca86a6b7d05db85e64a1f24d1d0edb5dfde3bca4776abfbc7ffc102a0be70ff385b5c13ae080f0657833bc2dde15ef0ff79abdc13ca1de51d20821dc2f760c3b041d9ebdc2baa4e17237b5c7de132a1dad37fa87fb43eda0aed1aae8809417a61fc105b187ac28def21653d195ebde2ede162d2ccb5abdea5ee176f04169665aa5ef40f704e6993dc10ed7cf78bf883074168e0bdb0edd829ecca1564f78fe6823bcf1ef17f51aff950d4dfb548f7852987c9410e67fc717ae503dedd6e0be50f72821dc9c2e6777057a9bf8aceef4b3b23c551dde10020bf128bb8320410220c1105089ccec2bea0c172e6b878b42c2e6abd0b2d8796c15e61ef30ae585ee42ece533d3fe8545de10020bf1048e921dc3e5266170b5487aa4135215a90ffb891ec3f1258773c3b859842f7208f70bfa9a5b43c5a160f1bbd85c24423608510668884eaf0ef17b91733561de181e17b910fc521de3d6e7e973aed9a65c6ef63fdd06299d76cd32e6abd2cbc8ddec2cb6095b0579857cc16b615ab0bdc856dcc8ce16533adb85ee4bba215b6badbc2fc4b06217b90adb87894e23a096504b68d662e36f0c67052b8275c857a1f970f949185add6f45970f949eadc18ce0a5704eb9985af56f0801048e9075c102a0a150b0a8217417ce080f048082274b32e4037225b85f3ac96f1ff536b9512de846e48b70b309385c8f1548b785f88892c11de1e2d2e9b913447b221e5b0aad8756c700a1ef305f987fcc5d320ccb0f4598ae42be209c9060287c6476315d37a31b8f64417e2165b04ad8756c700a0af30af987fcc13160d0b0ad587a2ca7ae09650af8827242e1208490ae882bd4dae54637960082a9c3d4e0bdb061d87c1c10761ec72af5508de17e20c530fa982d6c11b60af30ff98222c2cb60b8b14e5823bc3c5a73d70af88d0544e314037aeeb85f3c3dc60a250ac98596c3ab662b9057987fcc13161e8b29eb9cf5e2cc2478aa9ebc2fc4700a15f1062489c62bbaf0bf10629878b411de16e31bbd8564c2cb60af30af5835342c9a17b10ed99d19a83af52d7376b9fb9c182d6ed7b30b9ef9c181d76d786298ff3cc2160a23256b87d4c4bea375aa56bc314c2ca6219ea96bc575489ae5cd73d0b9d76ab9af15670bf39ccec15ea71ad35229aab289af080105f88314c3ffe1e2d202b8320410220c110b00820242c12733b0b0b9aaf413ea1ef50b2d8796c12b60af30f79857cc10560b2b0af58306c16b6092b0bd587bac10360d0b056887b8494ae16530b71856b4f4ae091d0ed1832c4f5360a8d063887a54eba20bdd33605e95e18f20ae706389b51294af091d062987ffc2eda1f530b519a15c18f20ae706388778c81fa0b4d153082ef4b0416857865882b14f53608f906389d74280af0801048e9985c2d521ea904d4876a43fee0c9d04ce899bc77f61f650af282dcc58020bed057b87a9c134e4de7061d858ec3d8e6fe6a2cbc599c10ee7196accbcfc2c9ef16997853b878b42ced71978fcb97a5aa32f091d058e8a2ca832f17913fe85fa5e2bea752aaf4bc2fc4123a0c533df39e85cebb66b17053b878b42cee59791bbd9aaf4fcda165b0f2d8256c3dea0af30f79857cc2bd60c1b0f4d82d6c15b615ab0fa99919c3d061ec50b51824ccb30a34fb22e8826b42d7a1ebd0b849474416996b17853b878b42cee377b355e85b8c7fba165b04ad82bcc2be6082b059582d6c2b560bb705f893474144a0c7904b29045e160a16c515a95785e62361e252b0e5385e3c5a08ef377a85f3acc2f42bd230bcfac4b8b57a178400824743ffe09810b5487aa413521ff7048782c3c111e0c9d04ce8303c3d6e1f8513378579458021ea704d3830ec2c76083b0f6385fd4dfcf543526bd8f81cd6fa1e2d287c90012f7cf0801048e8314c2baa6ae70b299279c13521da90f5b87e14499d4de785298776c10760bdb061d8281c3d4e2c011e4d5279e83ce15f527bc9879e130a17cea0f3d7b9cfdcf15f5399d57b9e10020bf10afa90eec9e567e671fee8cc84bb8e5586b573d4b9c7e165c67213354b9e1002091d06299559c3ea60b5b0bad87d6c15e61ef30af98782c2b36099b04f992d9c3d5209a90ad48259c10ae099d0afa8288c18462feb108d8250c18a26aa70f5b52d9e17e25d67048487b5c2bea7a6705115759e2bea6e67399d8cc84f95155678f4187b141002091d28b387aa42b5215f51eb35459e10020bf137339f99e17a217d1234d5b99e2bea733b28e68288c87767f8921455e99e18a61e83054187d4cf9521661391c8cc8284cf08013f9882472b8cf0c5305358f4f43cd574678b8485b14c5716467862987d4c3d061ec52cc290474188609ad1f6698ae280cf0c530f218208c3d061f530b71878949f7567a7b99d87bf43b2d7ba78bcb830b4ebb6342327cc5ce9e168e1f4705ed830ec158e0aa736d3c229c87294da7848e831743bfa78350b0d5169ead4e7746bcd3c586c12360b1b0579857cc3fe61e0b0ec585fcc894d5ea79b019ba9e4f221e0aa753dd2ec621576a7bb7d9f21aad4f68a7058f59a9e2d5e09e10bdb5ea9e2f9615f30f955aa9e3b722290a553c247418a61db92e538240c1a067c78ae53c30b478a215b6a653d529c163574a7865891712a94f1ff32c1292d72894f4a8711485e29eedf64486ac53c5e84168168a78616855da914f17f105538569c17b6093b05a3821ec62b96f27843685fc4aaba5e1d2be682d1c2e8e0cc70bc482f6c3fb6093b0b7682c9414f61f7b055387e9c3d0e0ba70483884c42c517927b8d6830ec110e1ec735be832d4156a08d539bd5f89ebfb675daaf13c30ece7da7162a713c29a418d24b04ab13cbaf4c50d6627ba069189e2fca7a27bc7a9cfb2b44f161b058d82bcc3fe6088b0bf99089e10021f29347c970943be14c27b23c9d09e18325a7caa13c76e43e52) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf306798262c2d960b5b1f5887e64d31a3eb3349fc2894184a1f530b8483244c909413f86298782c3d560a9b0acd82594144a0c25211f8208c3d061f530fad857cc13e63eb13546508fe123a17830f9e822e43bfa1d912cdd8274419221f110f3089c82d07f091d1f589a3e4dd3a72dd044582a2c15e615f30af58306c3d360b5b0ad582594144a0c251a7d917448f7a08132edc50f7e3ffe489ebeefc314c19e609f30579857cc2b365abcb2efc20047d623013281e9ba74844e2f6304458322c15161731064882bcc3de615f305ad87e2c1a1615ab2f31964ac15a2158104508fdc2c5bf0c530679827ccfb3a0af30af985d843cc20cd10bc587d6c4e42592b0fa95237e3d565b6d293e5437e18e208251ab887bc2febf3eb1335d57d7e9e5633212ac38586c12360af30af98782ce4555b5fa2d59ed52d6bf0c230bc183004fabe0cb904c89b352fabf0c0105118308c3e06178304ec832e4104258a6bcafc278488e5595f8fff825dc92bf1f2904f097a1aa2bf15f531dd5857e3ffe705f272f8757abcbf09f50f949bbea9cbf4a5f2c988246c2be61d8b1fee87ffce8de0976a52fc7ffcb4de0976a92fc3474d6fa0ab5065a82e642b2a5b7ca62fcae243f9a098b05798596c3b2615930b718278c437d705fb84f9d834b13e0a450fff9d4ec9e3e0977068e8294c3ffe160330f791b7410a616b90bdc8253c3e52162f04129e67c2d9e09630b3182f4c1226649f0bae5e67e3ffe08c5234f825945f7a51ef228382d6c11b615c3057987fcc4b26088b05c590a7a8d3f1fff0f55856ac15e615f306798262c1516429f9f589d354a5761f0705ed82b1cb24a4e0cb24fc2b1c17b61f07295d5627e3ffe0977244fc7a142c5d709f855387a9c17b60c3b0f83820ec3d8e74dca78fc5c9cbc760ca6ab8fd2c7ca5de09e7046b832bc1372731ea58fc77dca5dd731fb18f87edca5dd631f8bf88294cb5de52ef05c48591418de096f05699247c2ce608f3308f82dba923f761f05b7855ccc23f41af2c988246c2be61d8b270fcae24e8dd761f8b0182914ea765a8d061d87d1cc3de1de50bdc937b42c3a72870f838321c14da0bdb0b1d8249c194e46dd06719afbc7d6216f304f987bcc2be6172b0435823ac3bd60b6b0b5a96fbcbd3a15af05e6957bab7df1ef517405afbe3cea5e9d0ad782f34fb3a4227044582bcc16561fab0af5957be179e08930412831c43e0a173d05a687ba416a951ef8ee19141ac3df68ef0f838321c150e0bdb0b1d824ec158e0ca70bbd97ae2f5df157327d756bbe3f0a1e85267790bbca5df7cef0ef292db285df160305b75f3bed9de532d34b65b3be17ca4b6ca677de3bc179e62ad052f823cca65978ef8ef282f3c96d968ef8600974bc156a0cb505ed8765412f60b41053082e629edf0a530fff8780c2ba61dd3044b824dc111e086f0af785d7c3cbe09b920b7878a42fca09e50ef29cfb43aee0c3b041d8221ce2de1f852d765c5bec2de0b7d295d585beff5e5aeca0b7c75dcd4de666f3b375b9be179a4662a737c7bd49575766fa3378580cd8dd666f8479919be11be7a6f8fc2969be3e527faeb537c2df4e4dd4a6f85e698412e4df1f29213787e14f8dd426fba379f1be11be08f33637d16f4bf5e52baba37c28b4b262161b058d82bcc3fe6088b0bf98fac43be208b12e09501bebef20b1abfd7c55ccaa9d5fafb8c38221adf5f0af315c953ebe2fe20a5321d7832b4155a0c37068782bbcca5a73af840e85f943fd963afa99782d1a875f091d3cd7821743e5e09ef0bf7821dc3b7245af8fc295fdaf35f41af0b548295c3bee1ff728d7d989cea9e696ca0d7d4abc2c8a1ee7066b822bc2f6e72af0bf29cfb41876083b044387b1cb99572af85169d76aa55f60af0bf387b5c2bae0aaf0ef78207cb15e577b2bc185f945d7a73ecac57c598418ee1f850edc87ca48a9d60afa758902bef65e1697045b8263c12de4d4f23139d76c145a0b76bd97d34bc13ce08d70637826e4865d532f85ed8776ca869432f8fdb87ca4aa9d5d2f8eed82b1ce7e94d2f84dc904bc2ace0c570b2b8323cd25d592f8f7a9f76ad25f512f3aed828b4fc9d512f8f149553c136d412faa17938bc3ba20d373c47538be9a9e0801044087c5cea9e72ad3156830ec110e1f8706238791c3d8e4ff506069c53cb8f2742fbbfb9badaa85f782f06339189cb9ad782fafe7834dc805e17e539f6830ec1076465aa017dd76c145a1576afe7d5f3c3ba2788ea7e7c222c8d620a8aabe7d0b3c132a59cf0bf2832a4748273ed0edd821ec18760bdb049d820ec137608870fc38311c3d8e0b470ad39853ab39f0c0138d697874ebb66a45061d826ec2b7608870fc38311c3c8e1ec70f139c0349c9e355d0fb699a3c17420b410be09d63a859f0c010bf88347414a6462738d697874ebb66a45061d9dbe4110e1f870f2387b1c164e1f6d0faa83034db1e0ccd05d082d04184217c10b9a821f42eba1fdd3d06821b42f120c290b8982dcc2f66604ea6a7df89cea9f1de522b65553e145a6616b2a7c2f6c2d0d454f851690af4b8b5594f8ed68265410e9494f8fb69b372e29f0d1d0faa95bb2c29f0c0138fb8294afc9f0c7704db9d034fc4d4e4f860085fc41a3a0a530fe082d0419aa0ba10ed09b63c132a1dad38069013c141a5e0d041e85d743f7a504f0b7685e242e9216b13d06834cc3ec5504f98309813eaf9a0cf4a027c5fc41a3a0a530fb68bd74b67639451c0495f34b0fa1fdd0b3a833d42e9217b30f589f3dc17a615653ede5b63eedf21f6d29475d63e1a3a0a532258876b484b624152c3e85d343c3a7a0d041e82d1c1a66175d05ed82f4c3f7a48f7308059a3e1a3a528f1aae9c034482a1f55041e8e512a51f76f9060692b72851f09cd215e9523c8c2e17770f339223aa91f1f291fee8ddecd32d788fb8db828b43f2d688f857a9c6b2911f09cd0f1690af4be1e0c67230b87e5abe1f080105f89183c10220c1105088559c13ce17e70b338585cefee6abd20eb8596c12b609e51d2082bcc2be61dbb0bdd8772c1a16) (ReplayFast.packedGroup 6 0xc621840082fc417a217d10f1b85cdd7581ea21f11082734125a17ed49108599c2aeef820c910f8084cb8de22191209bf1c3f260ca3067193aed8842e421048e8314dc04284210ace82a7412a645a73195790862cce1577421071086185a583ac210f6085f0430b7724c3999abb043091d0629a208560420d232fc3620863d0a15850ba76c086f9165ac31211911cbc043169737dc89b0b8043080105f8add0411e6a7c1060887c5c2d2ecfc18afa9ccec6c06161b05798782cd54e1666d3e0e77043c6e1db90afa95a9d97821576cde0c79947fba397d14d172f0613c21f2961e0b8f04125a48c70f4f78f07fb821d8d246370f0618ca587f14d17f7063d3ebdc1b9d382fd4bd399dc1848e8314dcd821e2304918348c164617370b4e876e42beaf9c1061682ddbf3830b7704f087ca4ff0e767d2d619d76c15e60b7d04c58352c165615eb06979f91c184a20410fc4bdb04133e73a737e382fd4914e429cfb60c31c41a9a70590aaa85fa3cd83080105f8b2b050d830bd10be8aeb075582dac18bcb93e646846697ed560c30b42f2dcac184dca730315834ca70b989909365831ef104b29c715c5830c530582915143fc651970fa96f3063d0a5cff25ae673062bea8f416a608273417ea555d39d3960eba983c8c11990833cc13e617f30579857cc3fe6159b0fad82c6c5f7a4e7ee460f03043cca3fdd0ec5857cc13e6091b1b0196d7b8183ff4124c39d76bfe83092d0b3b9261cbb8e626b12d58baacf4598f4184f087ca4eb0db7418fff8597c12be0b17051b876e42bea1fff04bb827843e52eb41bcd38d80c8a0e595ec5a0d89acb2bdf3418400824743ffe16a90f54826a42b521da904b38759c10ae0a570efb87fdc121e0b0f0f878223c2d1e1e8f0b80826743b1e08f3694082df4148a09b94ec0b250352830ce305c9725062beab14178a0c7ca43d6db141cbc0823ddb082c1416a40a05038283ae010f5b605063dee1eb74b2082734125a160f0638857c411160af31fe78324473b59641b39d834743af61ec70453b490410a61f450616b4c0415ee09630b7c85d7414320998e920c2fc42fe21ec7045387e4c19c60c2d4b0082a9c2b4e0bdb049d8281c10f61fe50fe282c94dcfa0d050bc482ec42e561f890f7992553b0833a416a4087adc3b7617bb043d82f6c1876093b0b9387b1c2b4e0c2d0f7b87a152c02092d0b07831c42be2088b054582bcc2be6392b1fe765e077b0215a50652b52043d6e1ef705f88314c65160af30f05857445f0216490b848562c66361ef30b2985cac14b630d304826f6079502d48164c0676062f7208f70afab5205f3018d81e540b1a045dce0af304e58236419b20c910f618c6d3f3031eb70f94830b5430215a56540b2607c3021e0b048582bcc3de6218f2fa278607cd020bf0d0c0c2fc59d0222f50f628bb9c66360af30b848782c5f01ce8185f8b2a058d022ee705798782dcd0315d117c08af8b8d0309731e858272c2b960af30f7982d6c135668bee540c262c66360af304e58f42ba50309b96c40826942f4a0c650f328bef47d660b5b046d82bcc3fe6088b05c5857d52902d48184f087adb290309d10f5b82fc4185a15f10ef887b245aa1d881de80829142bea9b0104e6824b43d6e160f04f087ca43ceaaf01047bb7c042b4a9f011eb377c06cbaa9f018f4192b154401af018aecab8043dee0c710af88222c15160af30af98282c16560d0b18458254413a19b018f5b87ca413c20c2d570082fd52601b3018f639b69ba6030cb14a0064c06c50e4685061d8ce04114e77bd4b006f4063c5217650572827943bca3a4106548c7d43d6e1dbb05dd85eec3f76087b0afa8278417b61fdb061d858ec127616bb04bd82bec2e4e1da70f7d820ec3bf61ec7067d8569c185a545519c0b38055c031e850f7b738072c02d6013c3f9a61d0c01d601da0082bdb2c031f9321ca8338ce3aa160ec300c77b4125a160f4100823dc502a65d50f81ac804f81a0af6d900c294c59fa0bd30659a8806a39a2f8117f560807480208595a0082bdc3dee1679063887be446627cd5253f6d006196208c54a00c77c4981a1778d200f200415ee0cb10ef88c64415161d910af982e6cd6bdc8018b3c93ce310030801048e87ffc192615730f7e947fc13521da904b38759c10ae0a570afb877dc121e0b0f0f878223c2d1e1e8f2cff878a43d6e1db90afa827843f0a162d35ba9ae7415e60b5b3b6b87bdab3ff1eb70fc2858b43b72742ea8ffc247418a646ff0f118248c16a616970b9b876e42bea6d7ea37fdabfc3b7215f530bf5abfefefe1f850b1690bfc3e5278fea17fc299499fd7cff8ef8973fe2be208b11b29533fe137274ffbc7f8775c182e16af2aa75e3fee1fe697f0afa9b9fcea5570ff8f7387d5ca81615f52ca55fdfe14ee16670bcb85edc3b724eb128af59dfe18a61e1b048d87bcc2be61edb0fad883243ea5637f998d85c2286ff5931187887e149c3d6d7fa43c82a4c2cb6095b1f3582bcc2be608e13d9d5a5fe10020bf105e885f44aee5617f848e82e74a9760b1eaf3fc58b4b4696e7fb3d38305a9cff36033d165d9fe3e52467eab3fc78a43eee467f84f082fd49c8d5a7faeaa8cc84b30d4a7f8bc185ce2e4ff76a72f2f549fef5365931162c87bc2f8ff746f2d37571fe5dc609f8b63fc5c9c194e0bdb0b1d82b1c16f6787fa87c902c2b0ff159b2db690d0a90ff40c50b845c1fe15ae17f7055782dbc3fea1f2d398f5befe3ffe162ea7dfc2fc418a61fff215f82bd43b86615f04e6834b42d3e6dbf04b2858bc144a0c2538df5b6fe3d5615ab0579857cc19e60a8b315f5e6fe17e20c530b1287894e37f5abf315f8222c19160af30f798262c16b61f8b0b8487d4c2e620c912c9556afefb3a62df0bb09cafe3cc21731139058afe7d624226a15fdbcfc917e0af30f5597cfc7d6209f30af98762c3eb62fbd345fd85ec12c948bf86798262c16b67f5f17de985ec7d655f3f8f058902ade7f1fff04a7962ec187608fb04fd87ffc18b258fb2283821642c5e633f85f88314c827e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd47069385eec3d4e09c7063882f3410a615f1396e9b6fc194696e104458322c151616cf057987bcc2be6718306588282c1316084b06a5820ac165615eb049585eac3dd60adb068585fc4136ab0510efaa2e442f120cc912a08331412ca67d137e1939b413864c22d828c7bd597c2d990c828c7c1c190e0bdb0b1d82b1c154e0ca70fc9a5b8410a5ef91860087f0410421ef8c7c8c5fc414a61fe50ee285714178a1789042c82f4c3aa25730ddc8c21ec998a093b0ad39d83357231fff2caf8347b17230bf10bf88347418a61f090fc485c24184a16711e8087d4c1966692b04f68224c3b2208d50b3e833d36b238f215690756462bea767ecac8c7ffc1a3e8f210eaf71646188a680b4b709f8e37323e991044576646b5861df174c8c2bcd1bc1a99184f29409b93230af3041562646123a0c5340b08324d5d22179d0fce8754c2d2e17377630b7a462bea767f05bb7ba4618e26e7cd748c2004123af2917e4882054182a0a15040787cbc13de09b9325b85dbc7e1608770f9482784dd6a0b7d3c5a7ca462d5215f70ffb988d55e41e2918fa587bdc15e6082519457f2461372dc90de48c323d5ec1dc91860083475cec2ab110f0a824541a2a17e70f6b877bdb1220af52ab9830ec110e15f5309576247612275db063b830b43ede17f537a6955cb61230b7d05fa955cc187608870b9a87dbc6c06161b048d82c6c15e615f30ff98782c3b1617f30bf88cc847fba09d10ae887644bc3a57cd058885dd455c23140d588c30041a3aad1105d485ea42ace0bf57188c26ddba220a0f21fe82df57a230c2d3aed774462c0643fcce88d7d7cd4da3fdcd688eeb85b0220af52ab9830ec3d8e08a736b98305c3bae0b1f2aae82d1c17b60aa7053b87ca5f422b1110ac29a28b6223b30119c09a28c3c3e08535370879e491be718306519d76df5c26a05041785b0c1386088b064582bcc3de6098b056d9bf0cd195fa118b309b6e374236e6f6ab08818b34230801048e826942f4a1dc317de8facc16b6175b0fad82bcc3de615f3044587d2c2c1609f3048d87c64113294112831975142b823ce2ca08c200417e20bd10be89751308234a6f10317e046194a0938dc08cea442be1d811b11aa3f8330230b850f709f934ba8a09d1044582a2c15e615f305058586c16b60b9b1031bdc849bb5dfe18f9494bece4fdefe185e6adb835fc30bcd211373f863dc26e4cc7f0c305c3bae0b1f053b87ca58fc2a7e18f42820bb8fc3fbe1339d9b6e3f7c3166159f08293d7b820bf531069fa8b97c31e430528968b413a1b3e18bf8bb78417ea73a72342878742c3a33810436833b4df8e1788f6f0f3784c41a75dae6f0c2df54bc18de18545857cc1a1609d1062887e44b6d5a5e185fa9c294aae66a452aae99d348d0a68a3061d85d1c3cf20cb1310682c1c2e0e1e27045387f6c3be21fc70545857cc1a1615d104e882c443b226f272a956db86fb3a54c3315f65b861a3a48c3052969b863d8e08a72c9298833f5c30c65374e6eb8610020bf10aea857d511c2bce106089ccec2bfa360364708586c2ece0af30f059aa9c6995bce1840082fc50d82d4e15a709d76c954e15d945306d386fd523602ea70c246591c2c4e12e539d76b89c33603048d857cc3b161f5b17deb3d8457124186e470c57651a4188e1848e8314c120617030f8b878dc2e3a0a9d77b0abd8537821e2f04128c42bdec309e10abb6bd8714c2154ee7b0c55dc2f2e9cc0fbb0c5f342fae1f2905fa9971bcec30bf10629825141a8a1ee70fab82fdc115e1faf66b085abc2bea66a70bdb87ca4185a75db1b018586c16360af30ff98782c111617f321799482b9ac3683b46b0c5985cac2602704d775586170a0bcd2d1379586a86a79390bdb8773c19c61f29063887a14179a6e7cd4b0c3474b24a0b13055385d7417b6093d05a385cd43e9a161cc0b0f76842cc287a15b3087cbc115e1d6f479085abc75ba6d72db30fc984143e1d8f0ecb82adc2c3e1f5f066f876e4c46a0c9f0afa8cc0c169e8a61848cbac83e4c308010ab9a098413021ff74790988d4181d8261848eab1842f3a081f4790bb186c46a1f1ed630c247528c21d9d0ef7a3c84c46a0b1eca30f7e85f14280617030a61842ede1db90afa9063330c38f217830829dc3b72437ec430c7e14e8ddf061b21d9d76b60c30bf106299a4fc12c9e061840082a051e420c16c030c20043d028f210eeb77e862baa0c01068e988d43c2a09150ffa90ebcaae60b7d061d8221c2e69c7a1b64e877c30f430c01068e835042d520ba90bd482fdc101e0b8f4790855cc141e6fbd2c45902bcaae60b7d061d875ec1331dda1e6d08203c171e8f21405073687eb421ff77f907d6873142f8a10edca6684143e1d97055b87d7c3adeb9a1d6908327bb34309e12723666862ae6c4a10f9487e1529428f21058f8305c3bae1f1f0b57b5a84149eeea1227682df4ce76747cf750c2bd4e2c60c3b5b5082df4e8f9b6a1ab1d9d76bad43cca1057a9c58c8d0a0c3b0ebd95574118e163b55509a8ecebb5aaa185be964c42f32161b048d8346ca1f20af30af982fcc159e1e2b0f558336c3b161f5b0b159deeb99434aed279691cb4835a406f2c98652862fde3f0b2f3f85dbb894308774790829dbf14308150fb7a3c842c3d98a18aea95decdaf5a8a18edc827d43e525506f850c76e5c1420af54850c27d4ae3de0a1b99d91564dd4e5930c050d1c2cedd5ff218400826043b1e8f2136bd8303b5e43f341060773c87e6828f218aeaa2003ee43088b29d293f3bae430d13246a87e4c9a8a0a46e390c200417e24ca70af882ec43f627f54f590e8c84148a4cfd055b8765c19be1f5f0edc857d51e81a3218fffa3484156e1d970fafbb4843abd9d2193de85e63da431db95690c57d4ecfe1f76c690c7ffd80421e290bf285d9415cac9210b2f8257c162e0a370edc857d412ee09e175a07248674820ca918fa876ec2f76087b2f6a82f6c1876093b0b5d85c9c3bf61ec72c5d8569c6702166134c3859e58c42e620cb10c24b4df8de6218edc857d5d441) (ReplayFast.packedGroup 6 0xc87292f6c2277e120a172be69c6b418761ec720b1b46c4fc71bf09868e857d466061f677a7885ee4af9a71ad64989c8c4187616a70f6382c9c114e1fdb19c087bec180e1f932e928224d5862167d2bdc6cc2777e2ae917284ac4243eae15f70f9787ebcb10617b90bc79e09c2d5e15f5335385edc3e522a031b01af443ca13080105f88320415020c110f8b9620c2ccec9093c138305b921315f5355397a9ce675b109de04bb8242f2e81093bb9829db821323531eb0604262bea1577043b8cc0c2f7215b6f704c200417e21f296e04857542bea09e1430487a0417a217d160b861826123a0c53710487674120617030b8e82a742f72154f7ee08c42c154a8170f104c2004123a93f1060a828549569bc09bbb9abc83b813ec093bb985dbbd813777316118775c163e800938b1830ec8d0a555d04539058c67020b4739d387e4d4fc20bdb0f0f98834f4a679bf05539b6fc3b8609654b7082314159d8009a283a9f85afe23eb11205af7041a161e1f3106857cc15164226ebf8c33cc13e60af30af98782c3d561d8b22bd6efc63c521de51d209cfb410f60c3b049d87b1c114e15a771f864fc62bead9a0f1f8c20044482bb9119c0acc04194616617ba887e4c19c696e152f8abc8513e20a81060b857d5c041a5f185f88314c128a0d450b5785edc135e1dcf6210a2085dd2189f1d790b07c42aee0877053b8d32d43e3c8e10adb707c618a688217e7885dbd4dc2082f05678787c3bae0b1f36df831c4e306fae1396e9a81411160c8b054582bcc3de615f304c58352c165615eb056d8342cd31aa2f16e189308b45e316c304e19bf0ca185fcf1840082475884215f5467883054142a6f34c678f1884cb8df4f1d278933f482c60c3b0f3398a1b49e309e10f9482915a1e21de57878aa3c4192eb0f0d478de69c6c0645072faf7c3c614ceb0f19120b99c3a1e349ad20b1643c6148a160334058214c187617270f938329c17b61fdb0b1d8291c158e17fb05bd8321c3f2e1f2938d682b943bca15f90eab85614a4be16610658950343fae0bcd2d61877c415e66dc2f1b8ed0c42be1a371bbe682e152ce1837185228580cd0160853061d85c9c194e0bdb0b1d82b1c16f60c87371683474e35a1de564b882ad4196a0b990bcc855f4167a175ce4b8e99c43d0a16e6f8b8c200417e21dd105e885f4414cec1718f1b9ee9b02e31f2904f085f3448165ac3068582bcc2be60cf304c582a2d8f41d671c5608d80b2ce31f2967f0799c67482ae90d338c5984180217f10fffa8f442c221e110488834442b121d670ff385c5c3f020c890544823cc2fea1e670b018294d9fa2fe310651bc1c570e20ac70f6382f6c187616870b9387a9c3f260d137c38fe6c417a5b871a4a787d543eda1d87746887f6c2d4e4624f838c785c179a083f7d709f6743dfe0aff047f87ca589a2afe136df8222c19160af30f798262c2d96082b0eb5824acbe7617df05bf825fc2cfe0c7f69d8877942f7257cd38d6abac5a362460ce9d8c347414a682b10aecabac53362d1b13f1c830ec130e1ea704339c6b42ecaf9b105e982bb452e217750bae878d4147a0c74fcd8c294c16660d33053a666c63b0e0b870fed830ec2d4ec59124b18339ba3630d1d0529b8ac5a562175d063185654147a0bd3063a9953c154daeb185298330c158e16c70f6382f6c3fb60c3b0b4385c9c3b0e0a270f5387e4dc562d2b1046182f4c3eea0b330f1a821d3a5630a530fd9b2f43c5630d1d046a859f43ee982b18fb387e6417be1fbf0edf826fd31620ac70b6387b1c17b61fdb061d85c9c3df61d8706939c6b43f2617655618662c7de620aa70b5387a9c17b61fdb061d85c9c3df60c070ec38349cfc72723156188224c2e8657b8f798c347414a6c9310bb2becc4fc720c3b04fd82e1c16727231050c9d813f6630d1d0529a5b8419ce16e70658831c586620c3b04fd82e1c1672723104be9d813866309bb0add9a61c2ae215df0eef87cfc2d7e0abf045f87afc1a7e0b3f0adf8277c3c7e0bbf0f6f821fc3ea20a7f0fef879fc3efe1d7ee498c294caf9a36db391885d1c17a61fdb0599834cc3d0e0a74ff18da02c10a60c3b0b9387c9c13f6098705c387a9c2f4e0bdb0fed857ec158e1ebb0bfd9a61c929e1e1705e6beb84fb3a1f2957f09b6fc11160a8b0579857cc13160b5b06859c6b43bca9430ee18c2094d1963d0112046b0c61a3a7231059c825f41125b4318f7ab2f8573219431868e8294c2eca0ae534c6b20c43ece7231059c82f4c1432662ae418c34750062175d0aca831d43c7a79bf05fc9f3f419cd8031846a85b9c2cf233a10412857e4d1960ce6e7e8c294d17a20ac70b6387b1c17b61fdb061d85c9c3b0e1ea70fc98214cce1a0a6305e9b2f462f6608f4c5e8d653c2d0e098705ed830ec154eb0d0d1e8c294c3ffecdd1047985dcc3ae617af05e99e3d43d4dcdd18bf88294d3aa2a3515ba8b0d44168a174506578334c15a617f5068e90bbca86a1ddb0bed878ecf2721f2905ed87f6c12760ce30f8382d1c2e4e1efb06938271c10a684d14b6882c4c2eba093d0faa9dd332da315af05e69f674c57e088b0579820ac16561fab0eb5857ad89a25f3b4168877942f72161d0fc7829b4798a55eec168c347539a20a5d044977346eba2376ace68c3474d21a175d0f3c859f412fa0c7905e785ce418e22a610fc77134613eaefe0c268c34743cc6175d0f3e82654ee99e8d18fc985c9c17b617870523885f361a37e3925129a02b21a33a4139f6821ec1876093b0f639f8e4d01615a74b708328cd26a74a704677dd46f44edd50dba8c2004123a09a90ed4877dc3e5216032a1a9809c3bb6083b0f1d8583c17b60c3b049d82f342e4e1ea704e3a580346a31fb761a8ef544748278f50bdd6f5462feadd519569950d33aa31fff058785ebc2ddee95117de82d6c3eb60af30af98222c13e6b95104bb7e5469cde9a10dca8c7ffcc04eafe10b4f7a5463ffe09190b01950d4c04e09770eed85f6c10761e3b3c9c85a7c3e520bdb0fed830ec1276162f067185c9c3b0e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff5318f77ba613ea52fb3b7daa284bcbe0b6f047982914db720c3b04fd8260c2d22587f22438208c7d6217830679822e415e61d91293c7cba779d209cd0516b0ba325d308010fd882ec482d5c2e9856f8587c11befc28de74f15a43c5209e50ef28e9042f761fbb061d858ec10761ec74db4820959ed259317ab4a0aa42c361e1b048d8346c16360af30f79857cc17e61ff3044587aac2dd6172b0ec5858ac15d617f304b2831e57a51cf69856f8587c11be0c9f7e14878b4a86a1d9f1f039b6fca1f2096504628573b36d393692c9882b7c2c3e08df064f82d3ca86a547cc9b4c586c3c36091b058d82bcc3de615f30ff98782c1116160b0ec585fcd6ad1f569c154a82a36ad368f91f5887ec417624b132e09715a610020bf17954b71a4b262161b048d8346c16360af30af982fcc3fe6088b0bc587aac2dd6165b0ec587d6c15d617f315c4bc9a43f620c7105d885604101a1709069892d741582ba691f8c8259374d30c530652828942c0a5f810fa9820cc3d25f269840082fc42be21ef10460856042e42bc6906128b54378d382a91889771a79e521d8d063887ca5f3528fa942089b6fc12cac46905959609c2e55c469ff14b61a4111628697034761a62be21ef10bb08fac43cc21df31e5982fccaf32162b38e2781a618a6088b054582bcc2be6082b0ad5831e412ca0b052e6289a631f530a250612b1ea411160af3059582d6db751c7a98400857c43de208c1395f76ea6123a1fff04458322c15160af30f79857cc19e6098b0415857ac1836161b056d8342c18f220631f58b1344b6d6e3710bb6b16a4117a4da7046e83374df85c5a9840095d0ce0b1f9a9840082fc418a60cb10f788222c19160a8b057987bcc2be6098b04258352c1656161b05ad87e2c125617ab0f7582b6c2b5620632ce5b2aa4194a0a250612a04a43ea617093a7e826b42f46592b0546827043d29caa985f8a78a418a5f2a9841287ca5315282a96794a8aa6196208c5286f60aa617e20c532c988586c3c36091b057987bcc2be6088b0f558596c2e561d8b0fad825947a020cc50fa99a4c42e1198a9f394abca43b1a0c716c948fac419e60af30445b82a646e662bed054d64c43c360d1b0f7982fcc2e56162b7794c31e5f251af29ba37b3ca615be161f046f8327c3b3e1e2d621479ca616b6175b0fad82bcc3de615f3044585cac13e60a2b048d831e4b2620adf0b0f8237c193ec4290f16b94a418e21d9ede94c203410020bf15e60b94a41642177105d8856042e120ac11f8c794a610021ef12bcc822c46b25f92986388778c54c1d9299809857c411160c8b054582bcc3de615f3041582cac3dd615ab6b148259302530cb138dd7f8a6123a0abd040987c133c5309651e809e4c4198a1f5326a39a4ac2e11d629848e8314c57260c79168582af454c208b1062e973142d2a0cdd6514d3e743ea58a298f4285cbbe4532fbd7d7087d6c2be609f31f58688a6571223090f42b1c83f853c4290ef28e9042f761db9061d820ec3d8e9429064f857d4acfd9429aa1a9adf42fea9028e214da6b550518429b4fa9c58c187608870f639adf4f905a829864fad645105316b90f5c856e5d6420b4ec814c3005f7920d1cd014c59cc134a17a50632879945f7a3eb305ad87d6c15e615f30fa5827cc1236fdc9046f82b7c2c3e87c9f5e4a6f23f7931d7b044387b1cc9f99bc9a28387ddbd7930af549e487794e7da0c3b0afa820ecc19593c9b8b1857d48b7a0c3b25568327bfb930d1d4ae4875756b92edc9857a857d42e3e8dc9a8c39e3d49eddb5c9a283969fca8f595c9868eb072416ba177705229e6f42e4e0ca705ed858ec3bb60c872283bc7262bea089f0b01950d4a575e1c99031979f55d91c1c9e664b73254592cec924828226505921f18d764fe544d175cec9fd6482fd4e2c60c3b0443830041a3a0a4557489c4adb811fac986008347413ca3a410edd82f6c3e0ee2c90f0a824543ede0bf53ba678b2617eae588d164c8c24185a6e9cc164c20049c4e091cde64c57d4b4fddcc9848c8291417ea0c7772c4733263b8620631b01b5323699317f572c475326148a0bf572c487dbc8a0e5eccc264c30041a3a1fff06a082ea42f520b670b2b85fdc1a1e170f05478563c2f020c410f2e82575d692e7494ba482915569209cd0f96824b4141e09b76b388783b2e93b64905c779d26190a08652095aad243e5a0a0f04db82fd527e1eb49c1a4b2d2356930bf564a472d27c6920b8f0ab9a3c84141e588b295778d2611e60a4505faaf923069309cd7ca4bd5243e5a0a0f04db87ca413c215f558107d526171e157347908283c3c5a09b70f079317caa9df949843283194df7a1f2d05079e57c136dc949df24859cc17ca08f3160082e3c154e8f2105ed8283c12f68648df24ee924171e157347908283c3b7252af3f15ad926b262091b0af98762c7fba746f04db61926a55e0b7d04cc6e92619261db94ec4ab624141e16030bf898a1c187609bb0add875ec3ff608870fc38791c3c4e0b270453826643b3208530fc98779416ca0ce50bdc87ee4bc3a57cd2aae82d1c2e8e0bdb0fed82aec14f60c27045d87a1c3f8e3b114bc482d443e120c290ac8b7e243c6a3690efc4c294cee9a099506069a61c99aa387d04498234c11c597898bf88294d171208d369588344d67121fb50ac885d24bc5639f5047162e2619866e2b04496ce262fe20a530fd985ecc1a260cf50eb8878d42c52562aeec4ee22414a59d898554821e5c621ad898afa8cc0c19ee17b96e48878a527e209b6f2c4c30042fe20a530ba8acc243fc216110f08824441a220a670eb38579c3fce0c970ec087e041512b0890ef28799dd9128a89050ba93c466061f67634485f84db720c3b04c382e1c3d4eca88e344c294c1a760b3b05ed87f6c2b0e0aa70f43b2a26e462f870c544c575506e2c9712d46830ec130e0b870f538294db112f9b1236eb4ac417a5ec898529857d4142e160364b896a341876098705c387a9db11246dd0429ae227a562f870ec44c5c9c194e0bdb0b1d82b1c16f6) (ReplayFast.packedGroup 6 0xa310f188319c14ae09d70b5bbed6413ca5a8d0fcb830ec7d621ea7609cb86e75fc21fd6d0dcc77943dca0919535cbbae414aee5890ec77bae72d721dd1063387e5c2d6e45076a2c96a332d73e58905cb9bf8b4d7309d772c48287b0d731fff058b85c5c146e1637058785bbd40b1cab9f0ac826e4180217f10fffb12e414821fe10ac48299c3ace1fe70b8ba32e43cceda99052282e5b19730919525c82e5c3cce94b98fc2b92e63e527c7ed25cc324df131c4b98fffb9565a1720a370b1b82c3c2f5e16ef382f87ffc3abec859272f742e6180217f176ac8774414621e310f448295c13ae0b81042082225ba720c8504f2857943aca08e52a6e85adcc15e59310b0d8246c108a0af30af98755c2eae1f9704458596c3b160cb10ed1828b457121ef10f49858150551dd39f69ca34e43f2ded39960087a9c18769538c69ced4e5ea731e850bab6d4e78a720c93308f654e63af608870f639497b8a7316b72d46830ec197608fb04fd8261c170e1f47041387a9ddc721f290f70b04e574221fd6e09cff6643eaa6505266a85b1c3fb61646f71cc580db11246dd04298338c1946c1090f1485d9415520bf10629a0f64b25efd990feb82f34db7edfd90658a30e42eae0c71286f820943de20cc505628222c15e6098b042582d6c2e1240c50fa9630e62eae0c71681c87bc411160c8b054582bcc3de615f306798262c1a960b2b0af582d6c15b60b9b1f589308ba0730c710f788222c15160af30af9833cc1a1640faefecc294c3aae90510b31a5b84196a0bd3056385b1c11aa0cb305ed87f6c2eae097b0f3d831c4173217690f0c85765a7b23eb1696c93caba7b320530af89a0fc11160ca537d760f6614a60cc3746c8270c2d86fd990feb82f34107e6dbf7a6c8755c18b290510b31a5b8412c61591065a82ad417a60ac705c18315419660aed0bd982f6c2eae0c3f39d7828fc12f60c710bda85ffc17321ddf6ec482ffc2ed21d910eff857fc13fe16ff067f85dfc2afe1e7f053f821fc2f7e1dbf04df85afc197e173f416cb4b667d621e610bb096afc184a3292c16cc20042dbe20533dee858fc2b42093f0ac087c443dbdf4d98658b43642eae0c71041287bc411160af306798262c16b63eb128617a367fb321fd705e6a5d642bb290d9686cf0e642ead90d986298294c3aae0c592c7d8598c10b20bd33081832cc2eae1769063898cfc194a1ec5203c65d6612aed7f11f5898afc71224c24fdacc29141a3a5a8d1cc5830ec3e8e1ea71eb0858742c06273d065a82ad451e6172705cc85e6417b6157d059e9ab73dab3b559484c935ec2bca8428faacc20edb4b1b559846b877dc195ef598f2acc200417e21fff064082a0410220c1106338279c162e90992f46a2644148a1d9778508599bc2b316b90ef282f943dca1fff472cb99643ba20a67046ba10a4146d8e598fff87f8418ce09e723c582c5bccb31fff752c8759c14ae1df7421482c3bb4b308870f63ba663d4b31fff692c87f9c13ae0caf23c585bbba4b317f10fffa51642d121e890b1bb7164899a16b6ee2cc324cf35e5931048d857cc3b163fdd443087e5ba8b30c3b3447651662fe20d1d0fffae1642b1279270b8b6e1663ffef599442c85ebda0b2c85984c2858bb10b31fff7acc85ebcc2bdd0598fffb0165eb32a059b82f8757b80b30c010bf887ffc2c221e110488834442e2e0a89584482e5bef330d1d0bcc991e4447997998bdd87eed4f330c3b0b1d87b1c7c0e6b7d287c76e663f32b060cdccc294d2dc21663056382f4c17b6091304bd85e64e84e0b98d1cce7484158dc399863882f35f351fd998faa832d43e0e0c8705ed858ec158e0ca72c927d6672332091f68cc85fd55bd20b470fa382f6c18761ddb05638221dd3336b7d481482ad43dca499305ca9c513a3331ff5784c646672d321eaf048cb7a6416de1fb70fc2a9a63bd330c930522ada6410caf699584c9b8b3ed33ab190fdb6da674ce209b5383f65a6757d20bf5434c69a677132d918e34cc2df5e5d18699d94c824655532da998fc287ca4e8de554ed54cf0ba4148a8498c54cc2465e533b899558c6ca67c53209e5704c829dbc53369ad053b68a6618020d1d0fff87854122a0aaf057787bbc3edeabe9063b87ca43feaa4990b0fa2184875da49984799589cee998499fe14be26611e6e588dc4ce5c643e52b0990bcfa3c643fea631f784cd8ebd5bd1b099e04cb42663fea51aec84cc2795c1331de526b9ad7a381330c6f6f8c82dbc148aaf18ef8cc7e1599420af568f46bc6616def719478cc27d5bfc1f719b83fa99c43d0a0bcecb8cc25bc10be87190ef29a6b30e33bb191d209a6b3763317bb061d820ec3d8e9428d58cf6464190a1fa50f4287e143f9e9d1904b78217c3a9e0cdf0bdc823cd8a328990ce8cc28bd2a320c6f0aa787d7c2f7208f3628cab4432a330bcf6174823cd6991c5198ef28e9042f7678f526627646618020d1d4e0c87854122a0aaf0577877bc103e4383610c859843b72abe9750cbd864148a16990b0f87f3de5d20bf520d77d8672c32161f0479b72432c330c9379308b004154e0bf521d782f6c16fa1f070b9a7a86674821dbb05ed87c1d4432161f05fa90ebc16fa1734d10cc5fd4ee99c219abbd8e9043b760bdb0f8397bab3833b81904b78217c3a9e17b9440cad066a86a083b061d85eec3d4e3a411600be0662fea69f4dc0cf57a5a7d280190bcf8553c2f728819a3c5bc06613ca3a410bdd830edc033083b0f639adf4a8f980198bf88294db7d20cad05568793d67d2bbe973f48297c2ae61db95450afba3cfd308f30b0182914183a33613a3e6efa62fea756cedf4d1e2c13ca1de530566afa62ae6a028e5f4d2d742e622fa2f9f4c5ee42a9db3e98bdc8793ba7d354350eed820ec17b60c3b05a387a9c2feab5e956f48b004e2c5ade98bf88294c195a0aad39d76d7a62fca73eceaf4c5fc414a60b8905a285d1418de1f8f0bdcb07a42cc21db90f9485fd5a3d20b6f0522a87a3a3d30c930ab99d1bc835da1e9d1e882dbb83d31db90f94b7ba57dd3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15d563e2bdf143ba215f50fcb87ca413c2b020fbe2c200417e2f1f94be2eae458f0a495f0bbb71f1610021fff04408319c162e1e9745c27af1610020bf10fffb071410220c1106338559c13ce17e7048b82c5c112e1e97060b8765ce67608f30f9682bd5d6f216610b3387ca415a251870685830ec2be6083b044387e1c3c8e1ec70545994142be2700d0606950342c2e0c710573707161232fec4c0e2c307d3189fec58fffa9b143ba20c57046b87b5c106e0a37049b87cdc3bae0ab77362c7cb5a131a6c5868e8294c3ffe84c977c2b731416ba17230f9185b4c3da60cb70aaf82b7c2c06e2c58522823cc3e5a0b9375bc94cbc2e4ddcc5868e8294c3ffe84c50eae8574c3ba60b370f2f8237c11e61f2d05faa3723098b1fff6122aa3143dde98c58b0fba3163e5aa298d462e031499fa90c57862c7ffc173e9f79052f643163eee1fff7bbc87cb412ed80c58f94964bc3ffe95450eafa9a643c5a1d9f56a285cbc18e2c74549228209453e665dee3a2c2fc5da8a0cf30b79827cc3be60af30f79857cc17e6088b0acd85cac13361f5b0b1587bc419621731063c85c24184ae2c0f6a2cfac517f1ad4584c58762c15e615f30445827ccc57d95458fff82915448a0b9f7bbc834b42d3e6dbf6d228fac419e616f304f9877cc15e61ef30af982fcc1116159b062585cac13361d8b0fad858adec8a162ee722c58943c4a5abefb22c2fc418e21ef1065885cc418f217090612825947766e2c0ed22c7ffcfb3a65df45fc858bb948bb245065287895c909b24585f8afe1412c992458638820959109a2458f96a9a63848b0c010bf88294c3ffe09410518878c43d1209890b1b85adc11e61f2d0b0182915d6f216610fcb87ca4b25e0bf5402287f5d508b73a70faa87db5ae424cd539d78591c3f5a1fdb0b5382f4b008b7d9d32efb7e137f0b4e31644277e1717f21756cfc2e8a65eb31ef858fff8347c3ede171f048f82f5c113eab84cbc2c2a5d7df1e7858f53a9e64134dc785c5c287dbc2e3e091f05078305c3b72ab85c8ccb2e1617eac584c5c2e3c843b7215f5399da1325ab0a838505faa07e3070bdd8505fabfbe43aeddd85fac2b3615db0b0bf57f7c879db9b0b0bf562c2b9613eb0b0bf57f7c87edbab0b15e1373598aebcb0b75db04f2a12638b0b080105f88314c139a8a850f7387d5c3f5e1e090aa985abd1e421d6f0edc857d4125a09af0bdb8ecac5d561f2904f08a40c14d61e6b04b582bcc2be60bf30679857ac18360c5b068585a2cd54eafe1063287a14478641710ac062a161372a5f90eeb87dbc3d5e0a0f058f8305debf21f296afcbc8a4bcbe592f66fc8327c11e6092d05228787dbe0ad804f242c314c11160c8b057987bcc1316082b05ad824ac87ea67d0e442c314c2b0a0cb1246f825943de20ac506628222c15e60b5b578287d4bbe0b8a057b82a9f84cbbdaf0585f88262c1096487efb82c2004123a0c53067985bcc13e617f33ece82bcc3de615f30ff982a942b4a1e850ac28782c1116178b04e582eac2dd6171b0acd8216c19b60c4b05e5821ac3bd60c9b052d87b6c3b161f5b058daf8143ee217b1330283244b2560ad10fa98590c2f860a83062e8218c17c60bb3062682e342f7a0c8d05ec98a2c3d29be0585f88314ce88a17310b8482144d2560ad10fa99f77c3d060c4312108284c174609330b06834341a9a17dd05aa8596470b18a059f588798419e616f304f9877cc2fe631a1057987bcc2be60bf30ff98222c3d560b4b05e585cac3db61d8b0fad858ac1636a7e13cdf904f45baa6604ec02c293c5846cbf90b308fac4b1760cf30b79827cc3be60c3b057987bcc2be60bf30bdd823ec13f61e070f538222c3d56159b0b958266c3eb6162b1d20b6fe51f220acf0ac29a813b7f31fc5041787a1418e2b2c0e5fcc20bd17f31e8506389cb74fb3aafe1341f8222c194a08c50579820ac16561e9b05ad831e5c581cdf9864987e14e9fdf5f9933e9fdfd7341d5f98f9487b84170a6662d2fce3c8573f21f170afa98cab73f3080105f8b27e5a3f20c1167e0727e610020bf178fcc2f442fa2dac0e8fcee685fdf215f504969f2ec2ced81f9863bbfbe63e5293f0df7cc30042fe21fff0b20879043fc2158905338579c2e2e0c9704cb8565d69f209cd717ca3c84172e092d0edc857d43c2e1e6712d5827843e522fbd223978be6142e1f2d0f1682e5c3c2e1e670ab987e14d57a4bc70ead87fcde9f31e8b315f6d3e63b72f8f9057a8246512f20b973d378799bf1f3c0f9050bbade43fea1661687ca25e4172e1e670ab99586ba1f3e0f90479a83e3c1f3a371507cdc1b4172dc0f9c79082e5c17ea091944bc77de62fea8978cfbcc7cb5eb31ef79f5bc829154ce1cf79fdbcb1de557d1f779d338bade36ef31fff0f2f8557c173ef979068f71de63f3e0c5f7acc7ede63ffe17af0537855bd6ab1eb798fffbe5e42c461e970acb87cdc196e1e8f0f3787fbc16be155f0edcb15e411e60a45245885c9c194e177705ed858ec3e521ddb0643bc724e60dc579856fa52e42eedf9798fff877d5e2f216450af38335d9cf20baec4bcc29154971f1798fffbf9e4132e08b704b7b39e412bdc17984458d2041a99fe798fffbd9e4192e0d3706378597d9cf35e8d2f13bd563ecf31fff655c859cc2ae609a50bd2831942cca1e6517de82d6c2eb61f5b057987bcc2be6088b0fa5878ac2e5609f3048da71e413ce1de7056bad5642f5d9c798400824750d72a1b94adca11e43d5209a90ec787add60f21ee1058c611e73772d079543cbc1e4143e0a45535c6a1e63fc21d970522a2643e0f3c079583cc2915cb11d079dddc8818d8f72ffb9603cc2e5c156ec2e8ffdcc200417e2fbb905e885f443fa20a6744c8831142f2e0b570aab82bc4b10a0904e3dcc7f852142733afddcd4f552b91bbb98ff39a0ec143d9bb984008247413cab5b961dc830542c2a1fe7050f821dc3dc290d0e1dcf36e4b51a0c3b5af487f8414ce1e672482b87239b730b970ecb82add0f91b5b9d25c82e5dc13195b9860085fc43ba2) (ReplayFast.packedGroup 6 0x157b05ed87f6c3bb615fb0bfd859e534aaae5504b4875a410b2175d0b9c82d0c2cfa483cd72ac5fc41a3a0a530f7c827e416929b990b318258c2f120bd30bae820a416860a72cd2ac347414327cd52e3f729563ffee01504a77c9561002d2251d20bc0643e5a1e2d0edd85eec17b60c3b04bd87b1cd6fa0b990bb4ac1551042a45505408765c2ae6d054d22afe1542ae60a1f79147e1561002091d7fca828542c2a084f050f823bdd7ca17ced82ac599d3e29d055c410bfe542c2e17670473a8aa415cdff95d7ca85cbc3b3e15cf492282d3b5f2b52053d3773e56123a0c530fff876743c060d030b8185d4c3e2e1e37063785e7c16be0a9d0b2f855ddd6f209cd0f96878b43ebe1e9f0ab987e15fb2ad22531fc7f656c7f21e794bccb9e154c4a697905be878bc3bc60c710f949b6fd5a8a17f570ca85da5452a1ddb0f1d82f6c1276097b04e3bde642a9e08250b1c9ea9c3e09e19585f885fc41732097b0abd875ec17b61fdb061d87dec2df6080705638571c124e0ba70f0387d1dd52a154f0412825943e8a16c5221e7aa561a3a0a5347c885c942aca0bd30f8987eb4487a45f4d14ac300414a61769504a82d043b2a15691f0385e641876097b0abd85dec11f609fb0f0382f6c3fb6093b0b3d857ec2ff60a870b3c822d411aaf6250f0ca3e442e4a1565181382f4b412b0921060c8553c104ad7251579858e33e2b17770f3b87edc18ee08770f3387e5d804a862575bc855cc139a1e2d34cbb8c543cf21d85458a878a5e62a488ec58add0bde62b59310b0d82bcc2cb678f8f18ac76dc108ad2253b589d0bcb262161b0f0d8246c1a360af30f79857cc17e609cb0f558336c2e561d8b0f6587d6c2c563fdd460a87e657829a9158f3387e5c2eee1d77043b9663418eec0257acc879dc3eee09cd0f169a65c2ae676b12147964c42c361e1b048d8346c16360af30f79857cc17e61ff304458272c3d56165b066d85cac3b161ecb0fad858ac2fe63fdd460a87e65782a1e792e7c6f05617e20c7905db8778d60c20ca5208b6305617e20c5329bd8270c2d86d8150652878942c4a1f531a6885c23b02b0bf10629825942d8a1ec50b8487d4c12da677ee80af80542bde746ef00ac2004123a1fff4e72855cc13fa177d3a3782054182a0a150b0a87f9c13ae0caf067785bbc3fde1f010516b8b9411def2e54cf2bb793d7cb082506389109c2bd61deb0bf582bcc3de61ff3044587aac18560cab0f7882594e38af928f6f2c5f3c884e15eb0ef585fac15e61ef30ff9878ac3d560cdb061585d6c195677bb77946679618a6098b0ac582e2c15e61ef30ff987aac2dd6159b05a582f2c3bd60a1b0f6d8236c884e8ee50b62944f477218ee5862987fa515cadae504b287b143ea6164312809785c11a20822ed72c32942c4a4a353ac285dc4e3a18ae58f7a9019be5cb17cf06388778d82f215f0f172c78b5d6f25435041d830ec2feab5e91aff673963ffeb4e5040a8205c2bae81c50f776d3963ffef3650aaf858dc2dde0b9f0eaf947bc148af77904e6834b42d3e841136dfab515deca3eb1067982bcc1116bf650412a4915c151bf65ced282474157aa7a4f7b2df6748c3a088b054582bcc2be6084b05ad8342ccd76c76585f88314cf37e09650b6287b142e121f530bd89031316cb082516397cd96180217f17532828c43c621e8904c48275c196e16b77d12823cc3e5a166128f7a3596123a0919052287fd5484a1fd705e68c04d5a8a6dbf3582b291411160c8b054582bcc3de615f306a5820ac16b61eeb0685831e53b4a0abd062e8237419ba0add733287fa5f74a17910eec82b4412b20964f332c314c104a0c7116859b9f412ca08b10ff1b28a3d4cb0d1d0529b89942e461f230f698565dc58a0adef132e09941a2e0cef78626099798caec654e32ac695d0c99c65f0d282e5bd8cb1fe70657a619398cb09a50bd28770c5f7a3eb322838236c143e1ff30f9682e2dd6f2166170c066197234ae865848ea7de5eb320919634c827343c5a1d9f56a29b6fd3b4a0abd26d38237419baa7a53582bee9415161dd905ec857cc12ca0d0b04ac82b434f4b1e611f58892cc3fd1fba585f89ac1411160c8b054582bcc3de615f306a58772c15b60d0b0ff485e44832e09d1056885b0c5cc2661cced2f96947d6216f30f7982f2dafe216c30468b39141a71e5a585f89ac1411160a8b0579857cc3b960d0b120585b0cf37e0d39379582593634b0caf4fbc82dbb234b0a1f70d2c2915bc49a1a58400824743ffe16a90f54826a42b521da90eb38295c3bee1ff7048782c3c111e1e8f04ce85fd5654a1d8f047987cb5d6f2b0790f5b85984170ae291058c6ca962ae6e2a50fc287adbc54b832578bc827343c5a1eb70b0787ca54a4ad0a56252832943c4a8d8117f585b0c11a20cd9181e878e3894b0bf14c5282bcc3d56f12504b26629613161dcb2fa2858e43d8a16c363406c2963b466824e852c314c2c4a08510bd88c0843b960bcb0fe582bcc3de60bf30f5585d6c14960965206289a63ae4bf92904128778c18e20b2b0f95822ac19560af30af982fcc3fe6088b0b2d85f2c18d617eb0f7887a4cb28a0b55501260c962cc2543578a087adc10760c3b0bdd87a9c74822c0138b1827343c5a160f5292e8604138616c36492858942f6216390af88d1643b95c92585f8b4495e24b16c50f6298dfba24b0bf1066cb2a042b9617090f7985cc419161df0ef12c57543e5af778f712c324cafedae25f862baf14139af978fb12c3474126a08d52d3ea8e642eb9a62585f2b9e1458018625cfbc87ddbf44b0c010bf887ffc128209890b1b87cb5f2f18a258f96a0893e44b0c8505c2a92e3a44b1de54bcc8e903c44b1fff244fbbde3844b78f528c360896148a4ffafe12c29142c06088b04f9b9093d84bf5394012829142c06f42585e6a90943fadd4258649855cc8b5de425f0dca9097508a0a52e212c2cdc1a3a0a530fff875742ba61dd30f2f8237c2e3e1f2d0479bb723a04b0cc30b4385f1c4455a025848683533804be8c54fbc60097d78a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe08db5828222c19160af30f798212c1a9616cb041582cac16b615cb063ca2d94149e1f994986830ec10761dfb0ffd962ec2cf2ab0d7586c329560c1ab0d86008259457261f4518d9bbe444e55930d8bdd823ec13f61e070f53a3e43fa1b0af3042582d6d8ec99d0d8f949b6fc12c9ad0dc286a7de56a1aa914fa86e6ed5ca19b50d8f94947bd376aa50cf286f1a64ffb5a50dc514b1a642e5d850df086823cc58020a1f0f53827f41876a915041d87e14a86af97904e6bd753c21b9e0d04e687cb410ee0a1f0fc2827f5eba99e0df5bc950d410760c3b0bdd8e905f031b60df40685dbd4c1ae6c5050f698362ae6a6f4e306c5dbdb41a0a1f30f3aa1d3b41bdc0d04e6824b410ee15f50f948278484ce20a30b35879ac3de615f30f758342c856a15d0ee06c57d410ee1f2904f0830d414d61e6b0579857cc16b60d0b0ad582e6c5f7a09d10ae882fd5e44a794cf406c30042fe21fff643ab0fd412821dd10518878c43d12098906338295c2c6e0b37065bb5fd417ae15f50fcb87ca48a0e495eebfac57543fea93f575bc85985a7ea0c93047987e5dd84a0c6517de82d6c3eb60af30af9bf093a7eb7aef0b5b64fd63e5a16b77b7a87e5b87eb1fff5cfa8259c10ae1ff7048782c3c111e1e8f46faf3c84181ea5f50ec7855cd376a1eb6d2fac324c3d6e0a455700b789373eb0d1d052987ffd0dea155d0eae8574c3ba60897049b8797dbdeac7850b8f827342beaabe94e8877bd62baa42875b7a87cb411be1d777b7ac55cd40e9b6f5a7b7aafa58dea08df537ae81d55229c6f58479b08930deb1fff447a8557c162e0a370f7782e7d19ea92f50aeaba3d41926afb4c97ac7ffc1a3eab9104d285e9418ca1e6517de8facc3eb615f304f9af32319eb09cd627abbe15572215f517de958251681c4f58fff85755d1ea0c9304bb90f7dd0e9e8f58fff8757d91eb157363da623d73eea0917041b82bbc18bedf7504e6b1e142baaff75f862855cdff69df75f6c2bd6633eeb080105f8b45d417a217d104848235c3dae1f3705808282596ea0ab70ab9a3c8500c2ab750ffa982bb56eb09cd234d72dd6192608f371ba827343e5ac9f90eeb78dd752ea1dd775bc859843fea17977912a504411160af305ad8bef5838a5187061d820ec110e1f870f2387b1cca0a700d060682f34a81a17d6d4bac57d417ea17970f94a6045e0f1d175868e8294d24eaaa756b3aa3c856ceace750b9187c8c13a60bf54112739d7eceaf58550147d9d62bea9d10db3ac2dbd85d1d675868e8294d20ea9f8577c285c8c3e4609d30ffaa2895df6a0aded53ac279c2fce1e97399d857d5a1320c16c93ac273558ea1e97399db1e142bea1f2d6e3ac765c2cceec758ab9a6ed358ebe4750aeaa5f158f0a1e650afa9141c2eede475f7c287cb5b0ea0c6577daa28a55229d875d43a87dddd0ebf22940126a1d62ae6cfb4e43ac30042fe20a410ec48759d2f099075e7bc8307d3f09a0758fc2b3ed380eb5d2505e687f5bff6b091f0f3ba7de5376af0c4f7dac324d8f69afb5f112966339f6b0c937712a3c852f6a5a6f0ebb65ed74f6a0bd76dda69ed6f11ec7b5cddaaa4530f6b15d705f7a6ed418eddbb5853ba6ed63ffe1f855ada8245c121e0aef05cf85e7c18be091f7acc827343c5a0a9f2d37964c42c360b1b057987fcc111617f3315f6d6d6123a0c530fffa2cd4173a0903068185c0c3e2e0c6f0ef782d7c2e3a0a9d0b2f82c7dce6a0b7d04fea9a64139a1e2d0f4f87ca56e6a6dbf56a2ac2d4d60a088b064582bcc3de60d4b0ee5820ac1656094b0ae5824adf16acf952a1a8776c2fb6083b0f1d82f6c3fb60c3b049d8281c3b4e1efb0ee38349c2f7608fb0f538271c74822c015a5a879e4c7f1b4b58f67831e43c5ef929631a8553c2ed2ea94fc5ac5ee42a9ef0b5063c919f5f2520ca513ee8e983e16b1da324b16c2d62cc23eb167ca833cc2de617b9057987bcc2a9e09cb0acd82f2c53460cd10468be0442db1b735842287b3c9bf21e2ef39ace7742b360b9b0579857cc19e60a8b534c827343c5a62bf0f4f62cd61002091d0fffbdf543d5209a90ed48259c3bee1ff7058787a3c181ef9350f94a44d4139a1e2d0b078efec15ee0845531a85985a44a742efc9afe8d5c26a893515c48262c15e61e2b5852624d7226a09cd0f16be0d42c1d9135da0cbade3c26b0af7042287ca5086a17b9731a8583c3c5aeb792a1a820ec187617bb0f538e9045802f260f31ac7f359469a6358f7bb18d618e21de330ea7e8d62cc2eb7904e6878b42c1e1f29651ac2fc418a61ef706388778ce0b20b2b0b95832ac15e61ef30ff98222c2cb6158b0bad85fac3de21e930b98824342d46170904a6825b43ea58435d0d2823dbf06b0bf10629ac29419621da30f15824ac1a560af30f7987fcc13160b5b06458796c13d61ef10f4985ec42dc6084d0b8487d4c135a088cfbeac7ffd2faa0b17725c65f561232080105f8b92e410220c1105088279c2fce1e970b008305c3e52e0a1684c827343c5a488f067e964c41386161b05798792c1396165b397c879e43cd20ad8faeac2004123a1fff725c83054142a16150b7787c043d3ad4250f1687ca416fa08ef656a857659daa08cf06588768c191a16eb04f582bcc3fe6082b0af5834ac884edcd0e76ac79e515aa17cf0ef582fac2fd60c710ef187bcc17e61ff3061585d2c19560c790bf49c16395abd015042762b561002091d050a8585411de44270be768b563ffeeb7904e6ad3542c8a09e7046b832bc2f5e1fb758d287e14f8fdb4d5840082fc43ffeb0d50f4082f442fa20d09051b931142f2ed2250f968555c156e1585293f6c35617e20c530fffa5d543c8a09450f7387cbc175e17b7691287cb43c5a1f4f0eb7826bc2b0a6dbf1f2565d563ffef255058b85bbc12eef2290b1787a1546aa16cf45aa9f1fc3abd8b558fff8324c1a5aae250b4fb8d57248ac398d1aac7ffd2f32e7853e3fb73143abe0b7d652a9b1fdc0320c3b047d827ec10ceb955056382f6c12f61799261382e6372ab0d1d0529bde6412f6) (ReplayFast.packedGroup 6 0x1db97406aafa416fa0a455b3a824bd1e42f2e8e8f6ffbb543dae1ed8edcb1eb343db81ed05afa7bb303db1db975e67fbb63ffe165f05cfa7bb63b72e80d5776c291501d9ceed8adc857f5d019f6ed8edcaddb36ddb09b9048e8314c3ffeb76d6576aabb43c0609030b818325c1a6ec66cd576e2bb5d019caed8fcfb1eb315db1fff7176858dd79da437f0b5b78bb63ffedced0f2faf3b486fe08dede76c23cdeed9dced852987ffd01daf76d047985dcc3ae6155f0b8b85ebc3dde0bd30f53830ec1076e0ed1b018246c163615f30ff98762c2fe62b891184857d5f359e0ed8fffadde4a86a0d1ec076c7ffd9eda17170eaf855cd1e421f85459a73db686fe0b975b3a7ddb61926d76cdbb6c323d0991d76d860085fc43ffea46d057aab9b412820c310518858c43c621e8904c4858dc1a6e0b37065bba03416fa09c30ee1ae4b417aeeb790b30824643e5288ad0572a90943fae0bcd7a9c8314d1aca6b053ece9b6fd5a8a088b064582a2c15e61ef30af985d5c14160b5b056d8342d873292e90eabbb9b419466fc304b2a79b6d47afa8cf736f5eb410a5ae6d848e8314c3ffe946d63d6ba9b412061703064bb19b618de1def05af85c74153afdcd0b2f7a9b6180217f10fffba035f8da1e410ac485c5c2b2e89797912857f5e359fc6d8fffab1b42abe1eef0afaa5eb358db0d1d0529a84b42e461f2304e993feb28db0a970afab109348db0d1d052987ffdef5a155d0eae8780c2ba61dd3054b82cdc3cbee80d05bea81b5ab22171ed036c5fd51f5a0c010ef2ad7a41876083b0ebd8221ca86a633ac7d6d212c9eddf7ade3d687ca53759d7adb26e87c9b2f5b1fff068f90f7deef1c7ad8fff8345c186e0b9f062fa84b3375b1fff59d68205c2bae1eef060fb10b3675b0a530fffbb6b413a61597065b8557cf37a08a7061d82fd4a30dedaddcd682785f35a091d06298240c2e060c97069b831bc2e3a0a9d56e67e6b6930ee80cdcd6c7ffd7d5ad1ad78d6baf342cbef779068f7c6b6192ef779050b746b6170a1e8537df85fc5885a15896fbc8285b7d5b0c010bf887ffc18620a310b18878c43d121637069b82f5dd01a450775bc82df42cc2f53946b2b3f842fea17573c53ba2b5e84a5ac30579833cc14160d4b05ad9f3fc19160a8b5cc887bcc2be617ab0f7582b6c1a16a42504e8a4ba43fae4d477cd4a43c457260ca30612939b4df85e8ad84c582bcde84a5ac2c456ce62d365af53946b285d5c935a1ec704539058cfc720ce354b087f5c18e28f2d603a857c31e5b088b054582bcc2be60d4b041582cac1a16c07504e8be6a49a8e5504cd96c270cd11e0c3b521287b1c82c67e390febb01d419460ce37a9c9ac151aca7d9d56a28222c19160a8b057987bcc2be60a0b05ad82b6c1a1617574974b0e64df86fa8cdc96cd80c12360b1b0af987fcc3b1617f30fcb88c245712e12cc896c57d5d999e12d8afa9e69b425b8e2d048b820dc121e0cef057785e7c10beed857fba8247b1c5b080143168260412ce08570ffb87c3c2d1e8df4c316c247418a6c42d0bce8788c12461d530b4b85cdc103e922d6f4887c7b245b15d54a168337c2ae6e42d04e6878b416ee099f0fc287a4c2cb61d5b057987fcc19e6f4f8ca16c7cb5c85b0919794c82ddb885b080105f8baf3411020a8106088279c2fce1f177406b3f04182e97cd6e3a823cc3e5aeb790b3082914c04e16670b0b889843e520ae705e68342c3d0a0c715c0865f3615ea1dc37de68765d376a1666fde6c23cc3e5acab90522bdd43d79b091d0629a97343b3a09030b81878dc18de1def0b8e82a742aeefdcdd6e682c7ddb9a1f2d454c7b737d8ea1f5ed6e6c57551e4215f50f9482785cb9a4cc7275379737e7d2bc90d2e6ea73411ae0caf055787eddab221eaf4a5cac693539bfe4d0aeab6d359d9a087774068d80c2c36091b058d82bcc2be61ff30f058762c2fe615f53b9d73b361002091d6ac882054182a0a150b0ab18343dfa15fd050f823cc148aaacd04f0b2b33559b09cd4e6672b367e161f29041a859ac3cd61ef30af987bac1a1615d1215a8828c125a9ccd85faa9ae3d99b080105f8a4334e88ad8cd045885cc417d215810b8485554106a15a10f068f08bb19b080105f89d114116217310ac085c242ca2155567a66433610021f7104388aff42b020c950f48820d4b2561f8d0431832339e9b0c53349587f243ea60a130f3697b443c1a160d0486820d413860932eda6c200417e21e8105e885f4410621ed74030ba034156e0b7d1b01857f411e6161b0f0d8246c15e61ef30af982914111616eb0ef587d6c2f2e994d525c82bd413c24f997bb0aa645e2e1994d862982734125a74450beb82f542faa1f0d06a687934191a16b304198d603fc9b080105f8bc9343d020bd10be887b5c3baee80d0bcb991641232da4d05798586cb2620ab70f96b7de3b49b088b452682735d6f216614a08629363e521ef0f926f0934102a1f6f60128587c2ae687b4e126ed83416faad0d0bb7a4664139a0a775a2683214148a532b7a866d1361232e58d0f1485f942eca0ae50ef282aa42fda3a410654877b463ea1dbb0bdd821eca3de0bdb061d824ed29721f3b0b5d8341c2e4e1dfb0f638569d7342545504968787d271a0ca50552ab514db7e428305279d1f42cc2082f35828222c19160af30f7985b2c16b615cb6dcc64e36105e16790f42831c5651a0a4f7cd49d1f4159e69870afcbbe44ffba4f390b318564410aad024f2c6f16343cca51eee2c6e52e5734208f304968787d4fc2082f0638b2a35791a1fc50f94a723418a61e797546a74359d1a6b057d468222c3fc60af305ad89a639d1b3eb10f3085bcc3be61ef305f982d2c2e56162b18d988e4bf51b6b05373e8222d93220c78f546eb514db7ee28ce546cb08c104a1f295946eb514db7e92457146c8dccc57e3eb10445bf4345015bc8d8f94bb235391be35505677b2363cf20bf156a29b6fdc11a3eb10f30833cc2de61df3057987bcc17e6088b05a585cac2c561ef1063c85cc42e120c251845b82a46365))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x9aef5aedd76c3c5a17b704d787e143b729d0ce9aef5074139ac35d0ab3be07386bb0c010bf887ffd24ba0a410ff0876243fce1717064b82a5c132ebef9552e8285d9dda8f21057e87df46c060b970b0d8786c12360b1b049682bcc3de615f30ff98799c3c2e088b0bc5829ac2dd6085b066d8302c18960b4b0ef58286c14b61d8b0fad85fcd15822b8951148bef446120aa50ad2856152259aa5d8f96878b4172e1e670f0b87e1528b9925d8fffbc17418ce09d70b1b834dc116ec45d0f96878b42d6e1f970feb87e141372e80d4a2ed64c416365f7965f47117617ae8f210b5b824b43f2e1fd76b0eae4b46c061fa545607c177a0ba1f9f70f6741763ffe805d0f7782fbc183efbecc02ec7ffda43aef9d0b11befb412bdef9d8fffaf4742cbe155f058b85ebc2dde1fff048cb2c741a3e939d6ece85ae42f72e80d04a782df4b13ed39d2cc687ca569c9d39d8649b23d3273b1fff06428291412ee1d5f0ab9826e56b69dd9d8fffbd6743abe157304dca6ed4b319f59d8fff8324c1a5a16030b4f825dc3b721f297406947bd0d3a17e50bb282b9545aa1661784e87ffc2bb2162f0f429b6fd5a8a461d04458322c15e61ef30b6582d6c2b961f990fff858bc18e2c39975868314d3cda9d0cc34ec314c14a61fff744e85984a86a1ddb041d82f6c18760a070f539d835313a094f21efab5148c3a088b057982d6d893a1fe50fe285c942c5e0bd30638b0e65f51a17d32865712763ffe1565498685b3d8732162ecc4ec7ffd1139e89d8fffbec75613a889d8aecbc276913eca54d84ec7ffc129e779d061d8781c3d4e489f4f8e87f943e8a4fbecf8ec294c3ffe1fc50b92858bc17a60c7161ccb3a342d9efa8d363f8598d5281fb1dbb0687a9dcf0a0c3b4410962ed94a9cb1d8fff857551e4295910522a0c7591c2094f0f5cbf473063b16b97e8ee4075d019bd1dfbf6a1fb55a3a156f7df66b477743a15d54790a2874125ad91d0bbb855dd425aceed0b5c87ae499faa1f0ec8ec247418a609190522b04741206170305af85c74153ae5cd0f5cbf733823b961d470eb56458f0a16b90f5c8d80d91c28ac10b27638762b3e8ac11b01b58763b72e80ccb0ec7e9410caa12d74068567c6b464406dd0ec26e5425a089f0bbb87cb5d8ea0adec50ee3c8415be88295096748761a3a1fff0aae8780c112e15ef0baf8797c3b72e80d0ebb87ca5ab22171f0f96a218411bdd41ddbf6a10742bde175f69f6875db083bd81d7c0ec203c131ef6ecec0ef207413ae08b769f687e5b903b1fff5ff68257c2dded3ed2cc6640762baa8f210afa88c0ce17617b975906ffb79fdaf7ed7df68588da7da1776e7f6c265d77da1e66fbf6c7fbdf7d9b7ed8fff87f8418ce1567058b8225d0fdb1e977df6c76e54259bbed8fffb4fb43fce09d70407833bc2dde15ef0ff7a07b3a7dbb6ed0642bdbb5dbda0d37052285adc3b721f293a37ba033dbdb17f14af687624192e0a975f7c876e55dd995ed852987ffda3da1e030ae98774c3cbe) (ReplayFast.packedGroup 3 0x86f0b37879bc18121e090f298554df1ba16af4790875bc11e609b9456e82bf43efa15fd1b01829142c361e1b058d82bcc3de61ff30f058222c2dd61feb042d877ac14360a5b0bf9820043ffe15f51990a13742f6e1f2935539509c2ba21e850ac28284c10c6e2c904968e08c135d8add848c829142bea66a7526e8e9042f6e17bb061d87b1c185a33814b10826bc6d860a6b04b582bcc17e60cf30b4590bccc57da4ddc26eb2e14ebb584dd84e6b8b23f1bb15d5048c85edd81bad0dd0eb787cb411e60a4546b0bade3a1bb0c930ab9add74b262875ce06ec78a42fca17650572827943bca3a410bdd876e4187658f5516a6dd762c360af30f5587e143b721f291ca561d77d6ba09cd0bdb87f34f1ee)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1e8f7df66df7617e21fff4dee877441a120a67062b828dc126e1f377df666f7617e20c530fffb4d742c8a1e4504a2835143dce15e7066b82fdc3e5e08af0ed782ebc3f5e) (ReplayFast.packedGroup 0 0x1fff5bee85aa43ace0a570afb82c3c111e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 76 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 102 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 76 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 102 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 3 (by decide)), (sz.holeEC 4 (by decide))⟩⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 14 (by decide)), (sz.holeEC 18 (by decide))⟩, ⟨(sz.holeEC 19 (by decide)), ⟨(sz.scInitC), (sz.scStep1C 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 1 1 (by decide)), (sz.scStep1C 2 (by decide))⟩, ⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scPropC 2 1 (by decide)), (sz.scStep1C 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 3 1 (by decide)), (sz.scPropC 3 1 (by decide))⟩, ⟨(sz.scIncC 4 1 (by decide)), ⟨(sz.scIncC 4 2 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 2 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩, ⟨(sz.scIncC 7 2 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scIncC 7 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 8 2 (by decide)), (sz.scPropC 8 3 (by decide))⟩, ⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scPropC 9 3 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 10 3 (by decide)), ⟨(sz.scPropC 11 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩, ⟨(sz.scIncC 11 4 (by decide)), ⟨(sz.scPropC 12 2 (by decide)), (sz.scIncC 12 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 12 4 (by decide)), (sz.scPropC 13 2 (by decide))⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scIncC 14 3 (by decide)), (sz.scCapC 14 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩, ⟨(sz.scIncC 18 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 76 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 102 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = false) (b84 : f 84 = true) (b91 : f 91 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 85, 90, 113, 152, 169, 182, 193, 205, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 76 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 102 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 182 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h182 : (2 ^ 182 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h45, h65, h85, h90, h113, h152, h169, h182, h193, h205, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 182/2=91 by decide, show 182%2=0 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, false, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b76 b84 b91 b96 b102 b103
