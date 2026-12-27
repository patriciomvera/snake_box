import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (C5FormatShared.subsetCount cube w f List.nodup_range)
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
    Nat.le_trans (C5FormatShared.subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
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
    Nat.le_trans (C5FormatShared.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 4496334851) (leaf 1275125763)))) (.fork (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110511187370117)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42332338626565))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 95118293049477)))) (.fork (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 9346855575561))))) (.fork (.fork (.fork (leaf 18143082831885) (leaf 44531361898509)) (.fork (leaf 44531361898505) (.fork (leaf 44532435656719) (leaf 18143082815497)))) (.fork (.fork (leaf 44532435656717) (.fork (leaf 44532435656713) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 30238650327047) (.fork (leaf 47830836371463) (leaf 47832447049751)))) (.fork (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 122713866609000723063652486)))))) (.fork (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462613))))) (.fork (.fork (.fork (leaf 101715094462601) (.fork (leaf 101715094446217) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))))) (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 51129237069845) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397517) (leaf 121506572230805))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528357404677))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125906229502117) (leaf 125905692565637))))) (.fork (.fork (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059360903)) (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 57728185999399) (leaf 57728185999397))) (.fork (leaf 57727112224777) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))) (.fork (leaf 59926403964965) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 25841409253391))))) (.fork (.fork (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 35737416572945)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 132504104607919) (leaf 132504104607917))) (.fork (leaf 130572843752768134553338000) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 29140480991253) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593222676) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))) (.fork (.fork (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307581975) (leaf 65424633159703)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841239) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))))) (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 125908377215173)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630687948871)))) (.fork (.fork (leaf 56630151012359) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 1646665) (leaf 99135164195684672269221896)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128107668906183)))) (.fork (.fork (leaf 128106595147913) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 59928820162629)))) (.fork (.fork (leaf 44535388872717) (.fork (leaf 59929625501773) (leaf 51132727140365))) (.fork (leaf 59929625468997) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 43435743043599)))) (.fork (.fork (leaf 52232104534031) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 131406606491847)) (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523155985))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 132506252353743) (leaf 132506252353737)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 51133264076883) (.fork (leaf 48933972369477) (leaf 64327672045651)))))) (.fork (.fork (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 64327672045589) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726248130400518164))) (.fork (leaf 134705007206597) (.fork (leaf 121510330671253) (leaf 134705007206549))))) (.fork (.fork (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 1761367)))) (.fork (.fork (leaf 52232775720983) (.fork (leaf 65427317907527) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804653084887) (leaf 122609976533143)))) (.fork (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 103972048137830297449857048) (.fork (leaf 119311441764553) (leaf 123709622509769)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))))) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218653) (.fork (leaf 143871470702081848601379020) (leaf 143871470688569400049107100))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)) (.fork (leaf 123710025113761) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 131407277777123) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (.fork (leaf 135805190037703) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108807751488355205487820872) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 136904835915977) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))))) (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 139104127590573) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 110620845065368920025317422))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311710749391465442230446) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 132507192107217) (leaf 132507192107185)))) (.fork (.fork (leaf 132507192074417) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))) (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 2023543))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 151729562424653919393988822))) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 136905775554777)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))))) (.fork (.fork (.fork (.fork (leaf 8389615707) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607277) (.fork (leaf 70926889607261) (leaf 68727732019293)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825015)))) (.fork (.fork (leaf 70927023825007) (.fork (leaf 70927023824991) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70926889590849) (.fork (leaf 116061638510497148659695712) (leaf 141304358904001))) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4260103) (leaf 4309255)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))))) (.fork (.fork (.fork (.fork (leaf 4325687) (leaf 4227389)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))) (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4276569))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4325725) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227433)))))) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4227449))) (.fork (leaf 4276601) (.fork (leaf 4358521) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4227457) (.fork (leaf 4325761) (leaf 4407683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4555183))))) (.fork (.fork (.fork (leaf 4424113) (leaf 4489649)) (.fork (leaf 4506033) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4538831)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549)))))) (.fork (.fork (.fork (.fork (leaf 4473317) (leaf 4407783)) (.fork (leaf 4473319) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (.fork (leaf 4456943) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214255627)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948)))))) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 13087637548) (leaf 116559775957036)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))))) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 116559910174766) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))))) (.fork (.fork (.fork (leaf 15772074038) (leaf 131953610063926)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))))) (.fork (.fork (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644923512) (leaf 16107069552)) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 37850546188) (leaf 37984780302))) (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38790381618))))) (.fork (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39461732434) (.fork (leaf 39595999320) (leaf 39864483934)))) (.fork (.fork (leaf 5046837) (.fork (leaf 5128809) (leaf 42149421623))) (.fork (leaf 5210739) (.fork (leaf 5227125) (leaf 5292669)))))) (.fork (.fork (.fork (.fork (leaf 5309055) (leaf 44162933309)) (.fork (leaf 5390985) (.fork (leaf 44968337983) (leaf 5571231)))) (.fork (.fork (leaf 5653161) (.fork (leaf 46444913219) (leaf 5735091))) (.fork (leaf 5751477) (.fork (leaf 5817021) (leaf 5833407))))) (.fork (.fork (.fork (leaf 48458424905) (.fork (leaf 48592659017) (leaf 49263829579))) (.fork (leaf 6013653) (.fork (leaf 6095583) (leaf 6021709)))) (.fork (.fork (leaf 6177513) (.fork (leaf 6103631) (leaf 6259443))) (.fork (leaf 6267475) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f11078c5f147ee31f5b17b8c2a1c6ee30c4913b8c56b476e30a4915b8c20b466e30b0911b8c53142b913d7190a88b5c6140a35718f02895c62a0a39719ba88f9c252e30a150eca4c5c6189221718f0d87d6a7ce317c51738c2eb46ce31e391338c764474e31eb31538c5f4c64e309ab1138c84c478e332b11638cc1c468e30c831238c547c70e30bdf1438ca544127d30718af8881c617463fb198e88bec62b5a37b18ed689ec63e9a3bb192588aec62e1233b18fe488ec63e5a3db190d88b6c63c3635b18ba3896c6184e39b184098a6c63e2631b18b6e8220a43630c011f58c586c5d631f9b1b58c53ec4d631d871d58c97445563334116984cac6175a22b18ad78f2c612de2cb184778d2c652a20aee9258c3004716315f11458ca4c461632fd11058c75247e6314f11798c31246e630b5b1398c7d6c7663081b1598c786c66630b9b1198c7dec7a631d871698c8b046a631f951298c5dd4726316c104984a4c63ee23a309898cb0c41801213185d68f8c6167a2e31840f8d8c62fbe263194a8820fa74630c011518cbf44646308f11118cff4478631e1b1618c296c686314fb1218c761c706322c11418c5e54606317211018c783418e13fd18b6e897025fa325d11be8c786c4fa325c11de8c8b0457a3098719e8c5e1c47a3081b1ee8c2c6c5ba3165b1ae8c746c53a125d18b0d8e74612b629d199a0873c263a317ad10e8c221c7da30a871768c5a1c6da3081b1368c786c75a3151b1568c7fac65a309871168c53ec79a31f471668ccd0469a327111268c8b0471a31f031468c220c61a31f951068c5e547ea308dd17a8c7674692137518be289d46175a3b5185b28ad46183e33518e8f88d463e3e3d518f1c8b5463b2235518f59895462fa6395184d58a54613ba315185ee853b242a30c011f28c57c45ca317ad1b28c2e8c4ca33c911d28c739454a30ae51928c76bc44a30bef1e28c287c58a30b1f1a28cb64448a336911c28c786c50a31f5b1828c79ec40a30a871fc8c309c5f230c491bc8c56b44f231dad1dc8c2f345723174919c8c204c47231d530eb24f6462ef20cb896c8c96446b232e910543496462be239918ad68a6463b5a31918514886463e5a3e919d488ba463c3636918a7d89a462dba15949d48c2e8c55231e7b1948c309c45232c910eb24f2462dba3ce09648c324c102534918bd689246110e38918b438a246103630918a8d88246130e3f118fa38bc464e221e1c9b88c5904160127118bd68ec4617462b11855e8cc462d7a17029188c57c47a2317ad1688c2e8c6a23161b1288c256c7223177b1488c53ec62231d871088cba847c2333411708c7bc46c2323e11308ca04474231e1d1508c2af4642316bd1108c2f8c782317e31608c5c0c68230c491208c751c7023081b05ad4a0462be2301185d1880462bc63fe18ef18bf863ec637e19cf089f8618923be18ed68af8616b633e1840d8221a47c30c011ef0c29545bc30c311af0c7f444bc30a1511704e786180229e18af88c78614aa21e18ea48fb8618922ee185ad8db86103626e18a838eb863f9a2ae18bba8cb86146222e195b08765279c30c011670ce68469c333611270c786c71c3161b1470c256c61c314fb1070cba847ec3334117b0c7e546ec3179513b0c7bc476c316c115b0c5c84148133618af888d862f8a3d618bd68b58617463561852a895863eb639618f3d8a586150e316184a3885862e8e3e619b908b9862b5a36618ed6899863e063a6184418a9863e9a32618b5e889862afa3c618f898b1864b823461862489186182e38618fb78a18617be30618b76881862e923fa184be8be863c7237a18eb289e862b323ba18ec88ae86168a33a18f5988e862fa63da186058b6863e1635a1854c896863db23b209cd0c9a8453430a8718d0cea8443431e1b1f50c76c45d43161b1f904da86754226a18b96856b275430c011550c221c65430a871150c206c79431e1b1650c7fac6943095b1250c53ec714333411450c290461431ef11050c5b043f293f2184ad8bc86668216f09b90c57c44e43312105d14ec862be22b218bd68cc86174623218f3d8f4862e8e2d218f818d4862d7a25218b968e4867c42292192e08c486190a21218542875927c431dfd05674b8862be2362185d1898863eb63a218f3d8a886184e322186248888610263c2184a28b0863b8a1d649a10c200448431f171c10c295c1601282184008c0862ffe20218bfb8ff062c3e0b0097e0c20046f830c3713e0c2cdc16013bc18ed18af063e6a33c18faa88f0611aa3dc18eea8b7063c2635c18f1682d8a4b8315f11ce0c2e8c53831f5b18e0c2a1c438317471f60c309c5d830c491b60c56b44d831dad1d60c7c0c55830bcd1960c254c102522c18bd68f306147a2cc1849e87872698315f11260ced04174538c18af88a3062f5a30c185d1883063a0a3f418fd78bd063cde37418fb789d063c3a3b4184c38ad0652821d8699a0c3004468308611ea0c318414812d418af88d506174625418ff58e5062c362941840d8c5063c36214184438f9063eb62e4186138d9062b5a26418ed68e906165a2a418b968c9061026224185e683122788308011620c7ffc68831ef71220c5fbc1601384186008a1062f5a30418bca881063f2a3f818b8a8be063e2a3781934089e063c363b818b0d8ae063b0e3381852088e06182a1e1c9ec0c30045b0328811ac0c5e544b031f951cc0c7c545303268118c0c786c4303161b1f40c256c5d030a411b40c5b043de1268185d18ea06150e2a818ba38ca06184e22818ad68f2063b5a2c8185968d206186a248184098e2063e2615029440c57c461031f7b1040c53ec7e031cfb1780c206c6e031e1b1380c546c76030b5b1580c2a1c6603155b1180c56b47a031dad1680c7bc46a03172d1280c75241891390185848a4061602310185b98840614660c329f00c27c45c0317ff1b00c75bc4c031e5f05844e8063ba62a018f818c8063b5a22018fa38f0062a3616869600c2004680309f11200c2f4c700315731400c2c0460031eaf1000c27bc1611) (ReplayFast.packedGroup 6 0x36798a98899e617623a798bd88a9e62cee32798b91889e613f23c798f748b1e62e8a347984d1891e63c1e387984118a1e616f2307985c5881e62f163fb98be98bee6106637b98f2589ee63ae63bb984758aee6161233b985b188ee62a523db98bc28b6e63ea60aa49adcc5f144b730ba31cdcc295453730b1318dcc57344373172d1f5cc56b45d730c871b5cc2a1c4d730a1b1d5cc786c5573179b195cc56ec45730b7b1e5cc256c597314fb1a5cc771c497317b91c5cc2854517315a3185cc29dc417309311f9cc7e545e731e0f1b9cc77e44e7308691d9cc2bc456730ca1199cc54c446730bb11e9cc59dc5a7308231a9cc7ba44a7317451c9cc2de452731f19189cc2e2c427317d305f94f8e62be22e3985d18d8e66eb226399c1c8e8e63e262a3984418c8e63e8e22398a8d8f0e612f62c398b438d0e63aca24398514856b2707315f1141cc2e8c60730a55101cc76b47fb3088717ecc321c6fb30a8713ecc5a1c77b31e8715ecc206c67b30a1b11ecc786c7bb3151b16ecc2c6c6bb30afb12ecc57ec73b3080714ecc5e6c63b315bb10ecc781c7db3095b176cc7d1c6db3157b136cc315475b30883156cc759465b31d13116cc5f2479b30a29166cc20a469b317b9126cc2bc471b316f1146cc24c461b31535106cc5a547eb30b1517acc56d429e9375985d189d6619263b5984498ad663b5a335991008220a46b30c930ed64f56613662d5984198562a6ab31dad12accd66472b30c8714acc286c298d3159841985fca42b30ba31f2cc29545cb317111b2cc221c4cb30c871d2cc5a1c54b31e87192cc206c44b30a1b1e2cc546c58b30b1b1a2cc7f1c48b3169b1c2cc54ec50b31e47182cc7d1c40b3157b1fccc204c5f3309e1138c4de662be2279985d18ee663e5a2b9985148ce66102623998eb28f6663f8e2d99840d829ea6b3315f112ccc29547333171114ccc76b46333088710ccc321c7d33081b174cc286c6d330b5b134cc5a6c75330adb154cc789c65330c49114cc578479330a93164cc7d2469330831124cc30c42b853899853e8796251330ba3184cc754c41331d2d1f8cc794c5e3308f906384dc66146615b2938cc2e8c76330a55158cc759466331659118cc554c7a33097d0b814b46616f2351984ec894663f16391985198322a52330c01188cc5eb442333d711f0cc30e45c3315391b0cc74e44c330c651d0cc764454331eb3190cc26cc443317d31e0cc20cc583315731a0cc2bcc483309ab1c0cc53cc5033150b180cc562c4033156b1ff4ccda45fd31ce51bf4c2b944fd315671df4c315c57d309af19f4c76bc47d31def1ef4c2fbc5bd3094f1af4c223c4bd326911cf4c27c453d315f118f4c5f1443d31f7b1f74c53ec5dd31cfb1b74c206c4dd31e1b1d74c546c55d30b5b1974c2a1c45d3155b1e74c56b459d31dad1a74c733449d327691c74c2bc451d31f511874c752441d30c491fb4c23245ed30b091bb4c5e14129127698af88eda62a622b698fe48a3c266d30c0111b4c5eb47ad30ba316b4cbea46ad330a912b4c578c72d31de314b4c5bb462d31f6310b4c5b747cd324e11734c29546cd31f5b1334c2a1c74d309471534c5d1c64d315ad1134c76b478d3097d1634c57c468d315031234c5cb470d30c351434c312460d31dcd1034cfa247f5328810bca4bea62f5a37a985d189ea6157a3ba98b5e8aea617c633a98bf188ea611c63da98b6e8b6a62a0635a98ba3896a6635239a98f0d8ba82535315e90a764c6a62be221a98ea38faa62e8e2ea98fa38daa6103626a98f0d8eaa62a362aa98ff58caa612b622a98a7d8f2a62d0e2ca999a08d2a63de224a98ad68e2a63b5a28a98fe48e782615315f11054c2e8c7e530a551794c96246e5308491394c23bc76530c891594c738c6653170f1194c95247a5332f11694c786c6a530b071294c2a1c725309471494c5d1c625315ad1094c76b47c531fcd1714c76d46c5336c91314cb0a474531ef11514c596c6453081b1114c261c785322c119e44b0a62f8a34298fa8890a62c6238298ae78a0a63bf230298434880a62b0a3fc999588bf2614b237c98adc89f263e463bc985de8af262f7a1e4299e4c5eb447930a551ee4c7bc45b9336091ae4c556c4b931fe51ce4c546c5393097d18e4c787443931cfb1f64c540c5d9308dd0bca4db26668226c98bb88eb263fd62ac9848d8cb263a3622c9840d8f3262a362cc9858d8d3263ef624c98b038e326138e28c985038c3262f0e20c991608fd266e922f4985ba8c1226e9317ad13a4c565476931e0d15a4c56d466930c3511a4c5c547a9316f516a4c540c6a93159d0f0e4952614aa394997508a526791231498f0d8852645823e4985838b926150e364984a3899262e8e3a498ed68a9263f9a324990248892666823c498ff58b126103634498b2d89126138e384985788a1263eea30498ad18cac2409317ad1fc4c29545f1316f11bc4c556c4f13151b1dc4c73ec57131f9519c4c5e5447131fe51ec4c25f45b131e1d1ac4c23742a05258993848e6266112298997508c6263c362189854389a827d130a551744ccd046d130c611344c7fac7513081b1544c75ec65131f7b1144c28542b293c8984c38b2262f0e3489840d89226163638898b2d8a2263a362f209844c57c4411332f11f84c7f245e131e1b1b84c2a1c2b5927098af88ec2617462b0999048cc2665e223098f0d8f4263eb62d0985438d426184e25098ad68e4263b5a29098fa68c4261892210985e68f826165a08129704ccd043de136098f78898263f2a3a098aad8a8262a361cfa9904c57c4441317ad1e04c2e8c58130a551a04cba8448131e1b1c04c7d6c50130a871804c251c401317471ff8c309c5fe315ad1bf8c76b44fe31f4d1df8c312457e31d4919f8c2f3447e30af11ef8c204c5be3165b1af8c556c4be309531cf8c206c53e3151b18f8c7fac43e309871f78c73ec5de333411b78c8b044de31f951d78c540c55e31d9d04be4cbc6180222f18b0d8f3c612b62cf18a7d8d3c63b0e24f199a08e3c645822f609478c27c461e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2db5853b8d6d62b0a25b584348e6d63e3229b5852c8c6d62fe621b584198542a7d6b3315175acdc546d6b151b135ac7d1c63613ab58aaa82522556b17c5195ac30e4456b15391e5ac74e4596b09a51a5ac5e94496b0c771c5ac7edc516b16e1185ac2e84416b17f91f9ac5b7476692f358be9824aa6e6b080b139ac78cc3ce53b3593aa8ccd2566b16d104e64ccd62be22335852a8f4d62e222d35951a8d4d62b5a25358ed68e4d62e5a29358ae68c4d61892213585ad8f8d610362e35844d8d8d63af626358fbd8e8d614c22c84951ac57c4646b0a55111ac5c44786b0887161ac321c686b0a87121ac206c706b0a1b141ac786c606b085b101ac2d6c7fab1edb17eac2eec6fab0ac713eac2dec77ab0c9b15eac53ec67ab1dc711eac31247bab0a6116eac5cb46bab1f9512eac5e5473ab0a1514eac2c5463ab26d510eac21c47dab08f9176ac748c6dab0b430ad149b562f8a3ad58fbc8ab562c5232d58b3b88b562e463cd585f08b3562e8a34d58f7489356196238d584d18a3563b2230d58f07883563d663f5584118bd562fa6375585c582de24eab09f11daac7ffc56ab0a5519aac5c4446ab0a491eaac2f345aab1dad1aaac221c4aab0c871caac2a1c52ab081b18aac286c42ab1e1b1f2ac2eec5cab169b1b2ac2b6c4cab0b7b1d2ac789c54ab0c9b192ac53ec44ab15e11e2ac298458ab1f491a2ac7d4448ab2e951c2ac314450ab1d91182ac7cd440ab0c111fcac2c245f2b1f951bcac55cc4f2b17731dcac7b94572b0a1519cac23d4472b17d31ecac78cc5b2b1db51acac2a4c4b2b15cb1ccac22ac532b09cb18cac2734432b15bd1f4ac215439a92e9584f88da563d6626958ad98ea562fa62a9585198ca562ae622958b398f25616122c958f388d2562a62249585988e2563ef21676944ac3124612b241104414825610361d469f8ac57745e2b17dd0a764dc561746271584bd8ec562d0e2b1591ac87592662b0ba3118ac224c7a2b1f13168ac75946a2b1dad128ac55ec722b0b1b0f434a4562f2231158f598845613663e158be98b856106636158b65898563b963a15842a85352542b09b505fa4c8562de222158f788f0563f922500960ac2e8c682b1f03120acff14714938158b6e8a056658a3015971288056774a3fe58e9c8bf9651ca37e59b7289f967bca3be59932856b257cb1eb319f2c276447cb17d30f854f7962be22de585d18d79614aa25e58f968e79612a629e586248c79616b621e5840d8fb962c8e2ee58ea38a9926dcb15f11372c2e8c75cb08131572c7f1c65cb16271172c206c79cb0b1b1672c221c69cb14db1272c56b471cb172d06244a396174630e5852a8839664ca3f658ad68bd963b5a37658ee689d96165a3b6584098ad963f8e3365840d88d963af63d658fbd8b5962c8e35658ea389596142a396584be8b41252cb0c350a814c59614aa21658f2d8f99612b62e65850d8d9963c3626658f238e9962e8e2a6584be8540a64cb0ba31132c295478cb08871632c321c68cb16871232c206c70cb0a1b1432c546c60cb1fc71032c791c7f4b1f4717d2c204c6f4b097d13d2c27f42a053ba58af88ae96174633a59ce288e96524a3da592e08b696189235a58f0d8969614b639a584ad8a6963f7631a58bbd8869629f63ea594528ba96110e36a58b4389a963d0e3aa5840d8aa962a3632a5858d88a963f8e3ca58fa38b2962af634a58409892963e0638a58aa987592514b15f11852c2e8c414b0a551f92c56b45e4b1dad1b92c77344e4b1d491d92c2854564b0af11992c5654464b28991e92c204c5a4b1fc71a92c30d44a4b081b1c92c751c3e0529258af88c4962e1221259bcc8f89642b215ac9712c57c46c4b17a51312ce714744b3fc51512c3124644b26a11112c2e8c784b08871612c5a1c684b081b1212c546c704b1fc71412c7d1c604b08131012c27f43e053fc58af88bf1614aa37c58ba489f16128a3bc58ed68af16190e33c58b4388f1614363dc58a8d8b7163c8e35c58fa38971612fa08829ce2c2e8c538b0b5b18e2c536c438b081b1f62c2c6c5d8b08871b62c751c4d8b16271d62c56b4558b32c10f814cb16174622c58bb18f31618262cc592828d316718a24c58bd28dd62718b17c51462c2954618b17111062cd2147e8b0bcd17a2c76b46e8b088713a2c321c768b0a8715a2c5a1c668b081b11a2c286c7a8b1e1b16a2c546c6a8b0bbb12a2c2b1c728b169b14a2c2b6c628b153b10a2c2dec7c8b14fb1722c771c6c8b1f471322caa14748b1fb71522c5784648b16391122c5b84788b1f491622c7d44688b08311222c30c4708b32851422c29dc608b08f71022c28547f0b158517c2c56546f0b1df913c2c21a4770b258515c2c220c670b355911c2c26947b0b09a316c2c7de46b0b0b150b9149616174639858ade8a6163a263185852c886162b463e858e858ba163c1e3685851989a1614863a858ec5856e2550b1d391c4c4ca1614aa22858bb88f21618622c85850a87e52690b15f11242c2e8c710b0a551442c3124610b0b5b1042c206c7e0b1d7b1782c7dec6e0b08871382c751c760b15ad1582c76b4660b15cd1182c7c4c7a0b0a151682c540c6a0b0c350aca494162be239058be28a416119231058b84884167c723e05861c8b8162a7236058e9c89816134a3a058bd28a81618ee32058fdb888162dc23c059adc8b0163b5a3405844389016190e380585438a0162d0e3005840d8801614363ff98f0d8bfe62a3637f98f6d89fe617763bf985638afe62f3633f98add88fe616f63df984ad8b7e629f635f98ee3897e63e8e39f990bc8a7e63ef231f98578887e62de23ef98b3b8bbe6194236f984fc89be63dd23af9917c8abe62e5a1628997cc21a414b122f984f88f3e62f8a2cf985f08d3e646f224f98b188e3e614ee28f984348c3e63e3220f985f98fde63fe62f798be98dde6146627798ab98ede62b662b7985848cde62a521d9091bcc2e8c7af30a5516bcc28546af3093112bcc565472f317b914bcc58d462f31d130a81485e613e23e798be28b9e63b46) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3d119ec5af47a7b09bd169ec57dc6a7b1e6f129ec5f7c727b2711149ec233c627b083f109ec97747c7b1d47171ec2f846c7b081b131ec2cec2fb13a3d86008a8f62f5a323d96a0888f64dda3c3d91ae8b0f641ba343d8572890f62dca383d85bb8a0f6135e303d860f880f63a3e3fdd8ac08bf763bda37dd84a789f763bfa3bdd92ee8af7617c233dd8e9a88f7649ba3ddd85fd8b7763c3235dd8f0d830ea4bbb09f11ceec5f1453bb0bad18eecab7443bb09291f6ec54a45dbb0b091b6ec2dcc4dbb0a331d6ec76ac52a12add85d68cb7613ba22dd84288f3763d662cdd8be98d37613563150926ec7f6471bb1d35146ec7cec61bb0b1b0ffd4837663a23f5d99a08bd764582375d8ad689d7670823b5d8b968ad7629f6335d8f0d8970246bb1f1f1eaec5b3c5abb33411aaec8b044abb1dfd1caece10452bb1f0318aec53ec42bb1e1b0ba34f9762be22e5d85d18d9762e9a265d85738e97617de2a5d98e8876b264bb1ce1112ec314478bb0c69162ec26cc68bb399d122ec20cc3b95385d85808a1765802305d8fe9881762fa63f9d84198be763d66379d8b5989e763c2208509dcec7acc18a12b9d84f88ce7617e6239d8ff98f6762fa62d9d85198d6762ae6259d8ad98a2b2733b080114cec768c633b17ff10cec73847d3b1541174ec31446d3b1eb3134ec26cc753b17d3154ec20cc653b16cb114ec29ac793b0855164ec2354693b1f55124ec784c3f79389d84f88a2767c02309d90b682c22413b0bad1f8ec53b45e3b08551b8ec32744e3b1e9d046a4ec7613e22b1d8be28cc763b46231d85828f4762e0a0aa4968ec27c46a3b0bad128ec768c723b16e1148ec29a4623b14ed108ec5cf47c3b08bd170ec32f46c3b1563130ec5354743b0c59150ec79241611321d8b7e888762e2a3c1d856e8b0763e06341d904a8311a483b0a1b0a9d4e07665e22ea0940ec751c603b081b04c3480762a723fed8e9c8243a5fdb0c011bf6c5eb44fdb1fff1df6c310457db0ba919f6c5ea447db1ea71ef6c225c5bdb09f71af6c77dc4bdb0c811cf6c2fb453db0a3718f6c59dc43db16b51f76c31345ddb0a051c0a4dbb611820a149376c2e8c75db1d871576cd30465db1e1b1176c2b4c79db1ed31676c309c102534ed84f8893b62f8a38ed8fff8a3b63c5230ed8e94883b642da3f6d85848bdb63c9a376d8e7389db616ae3b6d857b8adb610de336d8ef788db62f3e3d6d862f8b5b63abe356d8e97895b648da08b69cb6c313452db2d4118b6cd3045f59216d8fff8f9b63a0a2e6d8b338d9b62f2e266d8abb8e9b6135e2a6d8fd78c9b618de226d8f378f1b63ede2c6d8a9b8d1b63c5e246d8ee98e1b6189a286d8f5a8c1b65a82206d9a608feb6140a2fad99a08deb645823d8093d6c738416013bad85808aeb639c20c5099d6c7ac42b9123ad8af88f6b63a8e2dad8fa38d6b6103625ad8a8d8e6b616b629ad84bd8c6b62d0e384c90d6c57c47d5b1f5b1756c82b4189136ad8bff89ab62f963aad8b358aab629fa1fd49956c748c15f122ad85f98f2b616122cad8be9855ca695b0ae10628492b617ea38ad8fe1853b2515b0c511856c2b84161120ad8af88fcb63cf62f2d85438dcb63aca272d8ba4876b2765b15f11596c2e8c665b0ae31196c7cb47a5b09531696ce7146a5b0c491296c7c0c725b174916264a4b61802312d8be2884b62f5a3e2d8bff8b8b63ffe362d8620898b62b523a2d8ed48a8b61752322d8bd4888b6154e3c2d8f538b0b62e2e342d844b890b62aee382d8ebb8a0b62eee302d857b880b62dee3fcd84fb8bf363bee37cd85fb89f363fee3bcd86078af36141e33cd864088f3613023dcd8f768b73617da35cd9c0a89736146e39cd8e948a736421a21cc98e6c786c150d21cd9ac68fb36669a2ecd8e9c8db36559a26cd8ad68eb362dba32649566c5b74459932cd860887642459b0b2d1e66c2e8c599b0a551a66c5c44499b08131c66cdb94519b1fc71866c206c419b32651fa6c226c5e9b1d7b1ba6c7dec4e9b1dad1da6c2984569b1dcd16424cd362be2234d85d18f536409a2d4d8b6e8d536738a254d9b268e5361026294d8fe38c5361036214d853d8f9363aca2e4d9fe28e3926c9b15f11326c2e8c749b1f2d1526c254c649b0c491126c7c0c789b3fc51626c7d1c689b1d651226c546c12f5384d8eb28a1363b5a304d8ba483122409b0ba31fc6c56b45f1b08871bc6c5a1c4f1b081b1dc6c546c571b1fc719c6c7d1c471b08131ec6c5b7440492d8d8f1c85f126b1b16a512c6c2694731b292514c6c57c4631b0ba310c6c29547d1b2f0d1746c754c6d1b08131346c7f1c751b16271546c206c651b0b1b1146c24ec791b08871646c591c691b1d471246c536c711b1dad1446c3124611b0b491046c59647e1b097d18d84bc361746370d8ad689c36110e3b0d8b438ac363d0e330d90ac88c3610363d0d8a8d8b4361636350d8fe3894363e8e390d8abd8a4361026310d8b6e8b052421b0ba31f06c5d8c5c1b0c131b06caad44c1b3eb51d06c2d14541b16a51906c2e84441b16dd16064f0366e3216729606c57c4681b20f51206c5f14701b1da31406c2e8c601b1dbb1006c771c7feb1e3917fac5fe46feb377513fac2f3477eb1dad15fac321c67eb168711fac286c7beb151b16fac54ec6beb1f4712facaa1473eb088314fac7edc63eb15bd10fac744c7deb16e1177ac568c6deb17b9137ac783c75eb0a77157ac561465eb0869117ac296479eb090b167ac542c69eb17d3127ac20cc71eb1f6b147ac252c61eb2db905b1483d63c363f7585438bdd6487225c09bbac57c44eeb0ba31dbaca5d456eb15ad19bac76b446eb172d1ebac7c4c5aeb0c491abac2d6c4aeb081b1cbac751c636129758af88c5d62f8a217585d18f9d6110e2e7586438d9d62d0e2675840d8e9d614362a758a8d8c9d616b622758a9d8f1d62b762c758fa38d1d61892247595428e1d6138a28758ae28c1d63f6e20758b3b8fed618ee2fb58b708ded62bf227b58b6e8eed611062bb58ade8ced63a2623b58f748f6d62f72) (ReplayFast.packedGroup 6 0x1f909619c27c4686715f11219c7d6c70670a871419c5d1c60671dad1019c56b47fa7170317e9c73346fa7082d13e9c5cb477a715bd15e9c312467a721ad11e9c53547ba70a4916e9c2d146ba71ec512e9c7a4473a71f1114e9c2c2463a715c910e9c7ac4155d3ed384f88bb4e2be236d38be289b4e140a3ad385578ab4e7aa632d38f0d88b4e3eb63cd385438b34e2e8e34d38ed68934e2b5a38d38b818a34e399a30d384168834e2e5a3f538ade8bd4e189237538a6a89d4e14923b538f488ad4e3e223353858488d4e3e8a33ac9ea9c30045aa715f11aa9c29544aa7161b1ca9c296c52a7177b18a9c53ec42a73b931f29c751c5ca71f471b29c206c4ca7151b1d29c2d6c54a70afb1929c57ec44a716871e29c315458a71dad1a29c56b448a72b931c29c5cb450a7152d1829c974440a70c491fc9c31c45f271dcd1bc9c5c044f271f1514b84ee4e2dba1f0295c9c3004672715f111c9c29547b273e9316c9c5cb46b270c4912c9c30c473271fd114c9c285463270a4110c9c7c543b293e9386008ba4e2be23693849a89a4e166a3a938f8a8aa4e3a223293852088a4e3fa20c489e49c200459270c011a49c5eb4492726231c49cef8c51270aa91849c76a441270ba91f89c2a9c5e2717171b89c55dc4e271d771d89c77dc56270bf71989c303c46270c771e89ca4b45a272a231a89c77f44a2715051c89c7a9452271e051889c783c42271dd91f09c29dc5c2716a11b09c56844c270b3b1d09c5cec54270b011909c206c44270a1b1e09c2f4c58270c331a09c221c48271d471c09c209c502717d31809c28cc40271dad1ff1c5c0c5fc716eb1bf1c53ac4fc71ccd18d14ef8e18022be38bd68cf8e174623e396718f78e2d7a2de384de8d78e17ce25e38b6b8e78e13da29e393888c78e119e21e39e618fb8e3a8e2ee385028db8e3d4a26e3840d8eb8e557a2ae38fed8cb8e167622e38b808f38e3c321dd89671c300469c715f11271cad8c71c708411471c554461c71d511071c2c9c7ec71e9717b1ca88c6ec71dfd13b1c328476c733830e784ad8e5ac633638b3088d8e14ce3d638ab38e6f25ac715f11ab1ca88c4ac70ca11cb1ca98c52c725a318b1c5e2442c70c011f31c57c45cc739bd1b31c5d844cc71f611d31c238440452a6386008c98e2f5a226385d18f18e39ca2c6385728d18e2dca24638ed78e18e129e28638eca8c18e3bfa20638fbd8fe8e29f62fa399218de8e103627a38f0d8ee8e126a2ba38fe38ce8e150e23a38ba38f68e165a2da38ed68d68e777a170292d1cc74473471dad14d1cb28c2b5931a38be28868e3b463ea385d18ba8e2b7a36a38f8989a8e10263aa38b498aa8e16c632a3846988a8e3f063ca385c28544a594715f11a51c2e8c49472c431c51c5cb451470a051851c7a9441471e051f91ce6f45e471e851b91c32244e47164f1d91c77f456473d7d1991c5f6446471dd91e91c54445a4736231a91c786c4a4717471c91c7c0c52470a3d1891c8b0442471e191f11c561c5c470a1b041d4d88e626221b09311c5d5c744716f71f2e4a88e180232238af88888e7d863c2385c08b08e2f0234238bb08908e3ec2382384708a08e2f12302385f38808e2d023fc385d38bf0e3bfa37c39ebe89f0e64863bc38bec8af0e17b233c38e9a88f0e3d8a3dc38b8a8b70e3c3235c3841d8970e187639c3850d8a70e3c3631c38ac38870e458226809f61ce60c5d87292d1b61ca10c4d873cc31d61cb10c55870c571961c2ddc458709af18614f30e2f5a2cc385d18d30e3fda24c38bf18e30e11c628c39ad489c4261870c011061c5eb47e870ba317a1cb10c6e871ce513a1c2b94768716e515a1c76bc6687094f11a1c77f47a87324316a1c74d46a870be112a1c7444728731bd14a1c5b846287088f10a1cda447c871e1b1721c2a1c6c8717471321cb88474871dad1521c7c4c2e05324385d18890e2bf63c43923e877ea5887296d1a21cdc8448871e7b1c21c786c7039284386008c10e2be2204384208fe0e2aa22f838ea88de0e2dae27838f4b8ee0e15e22b838efe8ce0e2cb6238384ad8f60e10362d838f0d8d60e130e25838ba38c5f273070c0114c1c2eb463071ef910c1c28147d0715051741c7a946d0732fd1341c7e04750708411541c294465071f171141c5e5c79070ad71641c5b5c69070bd71241c20dc71071e971441c77f461073d7d1041cabf47e073dfd1781c97746e070be11381c7f64760716e91581cc80c66070c511181c27747a070ae11681c840c6a0717e11281cd084720709331481c54cc620717ab18a84840e13e23e0385d68b80e1612360385b98980e17ba3a0385198a80e3b5614ec9901c27c4440717c51e01c24a4580715291a01c224448070b091c01c55cc50070b731801c5dcc400717d31ffec28cc5ffb1e331bfec2fcc4ffb15cb1dfec76ac57fb09cb19fec7c6447fb09dd104e4f7f610022dfd84f88d7f62f8a25fd85008e7f639c229fd8bc88c7f618a221fd84948fbf62a522efd8f088dbf6161226fd8b598ebf610661d72957ecd544175932fd8af888bf617463cfd90be8b3f63a0a34fd8f42893f6172e38fd84bb8a3f63aee30fd8ed7883f612de3f7d8ab78bdf611de377d8b2789df615de3b7d8efe8adf67afa337d8bec88df617c225dc9ebec2cec5afb173b1abec206c4afb0a1b1cbec751c52fb158718bec8b043e05217d86008f9f62f5a2e7d85d18d9f65b7a267d8ed48e9f617522a7d85fb8c9f618ee227d8efe8f1f63bb22c7d859d8d1f62e76247d840d8e1f61436287d84438c1f63a8e207d84138fef63b5a2fbd8ad68def62e0627bd85968eef63e26081295dec27c4677b17c511dec2c247b7b152915ce4b6f64e7a35bd862b896f639ae39bd96a08a6f64dda20dc98dec27c4437b17c51f5ecf5c45d7b17911b5ec24a44d7b15291d5ecf2b43d652abd86008caf62f5a22bd85d18f2f63fda2cbd8b5e8d2f6137a24bd93888e2f6119e28bd8ea38c2f6103620bd8ff58fcf616762f3d85208dcf62a2217d8939ec5eb4767b0ba3159ece8f4667b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35db8bc88976e64060c509cedc9b6c53b71e1b18edc761c43b722c11f6dc7c0c5db709fd1b6dc5bf471d526db85d18eb6e150e2adb86138cb6e3b5a22db8ad68f36e165a39b0966dc300469b715f1126dc760471b71781146dc598461b70b61106dc5d847eb71f6117adc23846eb7178913adc7e2476b7172715adc5a9c66b71d6711adc739c7ab71de716adc2f9c6ab70a1712adc585c72b71f0114adc5a0462b7088910adc5a247cb738ab172dc9c6c6cb72aeb132dc2e8c74b73243152dc74d464b70b35112dc5c5478b70b2d162dc9e6c68b71f03122dc5c0c70b7093d142dc8b0460b73491102dc761c7f371dad17cdc786c6f371f13167649e6e2f5a3b9b85d18ae6e3a8e339b85a388e6e2e8e3d9b8fa38b66e1036359b850d8966e3c36399b8a8d8a66e2d76319b84c38866e3f8e3e9b8bcd8ba6e2b76369b84ad89a6e29f63a9b8b438aa6e4582329b8f0e88a6e10263c9b8f788b26e2de2349b8ed68926e3f2a389b9b8a8a26e1926309b85898826e2b9a3f1b84988bc6e7b22371b842e85ee24e3708011d8dc2eb4563717ad198dc2e8c46370ca11e8dcabac5a3732431a8dc74d44a370b351c8dc5c5452370995188dc2cb442371f031f0dc9a045c373a011b0dc751c4c370b471d0dc786c54371ccd190dc206c44370a1b1e0dc761c58371dc71a0dc7f1c4837153b1c0dc787450370813180dc24744037087d1ff5c324c5fd70b131bf5c57344fd715591df5c568c57d71f6719f5c569c47d709171ef5c5b845bd709dd1af5c53b44bd709ab1cf5c5eac53d735ab18f5c5f4c43d715331f75c77945dd71eb31b75c24cc4dd70b011d75c7f842f212aeb85d18cbae13fa22eb8b7e8f3ae56d62ceb9c758d3ae3c3624eb85438b32a71d717ad1475c53ec61d71d871075c8b047ed71e1d17b5c220c6ed723cb13b5c767476d735050ad64adae175a336b8bd688dae17463d6b8ea38b5ae168e356b8ba3895ae3e8e396b840d8a5ae1436316b8f0d885ae2a363e6b84c38b9ae3f8e366b8a9d899ae29f63a6b8ee38a9ae2d0e326b9160889ae3c3a3c6b84098b1ae3b5a346b8ad6891ae123a386b86498a1ae10fa306b8589881ae399a3fab861a8beae2ab237ab8ad189eae2b2a3bab8ad38aeae122e33ab8f7288eae2dc23dab9ad58b6ae13ba14ec9ad5c26ac4b571dab1cd5c5f4c53570a3318d5c572c43571ecb1f55c21543ea92eab8be28daae175a26ab957e8eaae2f222aab86288caae182222ab8a948f2ae64062cab9a768d2ae2bd224ab9d0182dca71570bad1455c5eb461571ef91055c28147e5715051795c2e946e571e051395c219c765709171595c5e9c66571ee91195c932c7a5709fd1695c5bf46a5732cb1295c786c72571f9b1495c296c6257095b1095c53ec7c571d871715c8b046c571e1d1315c247474573ecb1515c3284645723cb1115c56b478570c351615c565468571d9d1215c220c70570b471415c286c6057153b1015c27747f97155917e5c53b46f9715a713e5c26ac7797086915e5c5f4c67970bf30f8c48f2e17463dcb84438b72e2d0e35cb840d8972e2a3639cb8fe38a72e3e8e31cb84098872e10fa08829f65c5e545d971f951b65c2c544d971fe51d65c31c4559709310e784cb2e174622cb85438f32e2e8e2ccb86138d32e73621dac9265c2e8c719732431465c74d461970b351065c5c547e970b2d17a5cd92c6e97234b13a5c786c76970a8715a5c5d1c66970c2716d148d2e2f5a3d4b8fcd8b52e12b6354b8a7d8952e3b0e394b98988a52e39e2314b91608852e3c3a3e4b84988b92e3fca1f949b25c5eb44c970ba31d25c2654549716951925ce804449726811e25c7c0c58971e1b1a25c751c48970b471c25c5f6c50971d871825c211c4097081b1fc5c286c5f171e1d1bc5c7f1c4f17153b1dc5c204c57171f1319c5c2c4c471715591ec5c53a418b92d8b86008d62e2be2258b98858e62e7916298b98458c62e7516218b8bc08fa2e2f122e8b8fc48da2e17ce268b8b0b8858a751717c51545c922c65170b651145c77bc52153c8b8be28b22e2eee348b857b8a42a4917308b1c45cbc2c5117230b1f2e4c22e2f8a208b852b8fc2e16ae290a9785c5f146e17350b1385c8c2c761739bd1585c207c66170c5f148548c2e2f8a3d0b8a8f8b42e3abe290a9a85c5f144a1715af1c85c21bc52171e391e054c42e2a72210b8e9c8f82e18ca2e0b8f4b8d82e174e260b8b278e82e159e2a0b84678c82e18ee220b84a789622781717ad1605c2e8c68173c931205c307470170a1d1405c320c601709e31005c578c7fe71de317f9c305c6fe7161713f9c775c77e717d715f9c203c67e71f6f11f9c2f7c7be716ed16f9c57b46be71f6312f9c2b3c73e73e2114f9ce2cc63e726b310f9cd3cc7de71e1b1779c5d1c772536f38f0289bce3f723af384dd8abce2b7632f3840d88bce14363cf38ff58b3ce3cb62e089a79c200449e7161b1c79c296c51e70c3b1879c53ec41e723111fb9ccd045ee70a051bb9c54144ee71ea51db9c24fc56e72afd19b9cf7f446e725dd1eb9c2f845ae736b31ab9c54b44ae72db31cb9c206c52e7150718b9c221c42e71d471f39c76b45ce717031b39c73344ce715bd1d39cbecc54e715c11939c7c5444e70b011e39c765458e70bd31a39c30cc48e71ee51c39c5f4c50e70a331839c572c40e71ecb1fd9c21542ea92fb386008dece2be227b3852a8eece14822bb386388cece4ba223b38ea48f6ce14621fcc96d9c30046b670a5512d9c2cec73670afb14d9c57ec63671fd910d9c31547d671d351759c7c843c3136b3852a8caca4d670a551d59c5cb455671d111959c56b4456708871e59c206c59670afb1a59c57ec49670c55059a4e2ce100228b384f88c2ce2f8a20b386508fcce2d422f338ad08dcce1602273385e98ecce3fa62b3386198ccce2fa6233384198f4ce14662d338f598d4ce2b9625338b598e4ce2de6293385b98c4ce3d962133842a8f8ce7da62e3396198d8ce3c36263391888e8ce11922a3385848c8ce3c2222338a948f0ce15c2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24d78ec18e35e13c628d78af18c35e3bc620d78beb8fd5e101e2f578a8f8dd5e17be27578b768ed5e2bda2b578fb18cd5e642e23578ed68f55e110e2d5786438d55e150e2557840d8e55e143629578f0d8c55e3fd62157842d8f95e16b62e578fed8d95e17762657857d8e95e2bf62a57856d8c95e16f622578f038f15e12b62c578a7d8d15e66822457862a8e15e6e2e28578b968c15e572e20578eca8fe5e2a6a2f9785e48de5e1222279792e88ee5e2d820a4095cbc3004672f17c511cbc7c547b2f0a4116cbc58646b2f3f1712cbc2abc732f1ee914cbc27e4632f174510cbc2eb47d2f2897174bc97446d2f1ef1134bc54c4752f1505154bc24fc652f0823114bc2de4792f09dd164bc2f74692f178b124bc53b4712f08330ad54a25e180230978b608825e2dba1f949f8bc28145e2f09c5047c4dc5e180227178af88ec5e18922b1791888cc5e140a231785d28f45e542e2d179f0b8d45e3b2a2517858a8e45e3e2a291786388c45e148221178fe8897427c2f0c01170bc29546c2f0a15130bc7f44742f0ac10fa44a85e18620af4990bc3004442f15f11e0bc2954582f3d271a0bc206c482f1feb1c0bc266c502f085b180bc2d6c402f0a3b1ff3c2bec5fcf15fb1bf3ccd044fcf09991df3c315457cf2fa719f3c5c2447cf17491ef3c75245bcf0b491af3cdbcc4bcf16dd1cf3c9d9c53cf179518f3cb19c43cf08fb1f73c53ec5dcf1cfb1b73ca2044dcf152d1d73c286c55cf1e1b1973c546c45cf0a051e73c2f6c59cf153b1a73c791c49cf17471c73c556c51cf08831873c73c441cf097d1fb3c31c45ecf16591bb3c5c0415d12767858a8ed9e3e2a2b679f338cd9e3e062367861a8f59e2b5a2d6786438d59e150e25679d508e59e143629678f0d8c59e140a21678e838beca7ccf0b471733c5d1c6ccf0a1b1333c786c74cf1d071533c8c4464cf0a0517d94899e11a60b629e33c7f8414412c6786008d19e2e2224678ad68e19e2a6a286785438c19e162220678f0d8fe9e3a4225d097d3c57c46f4f0a5513d3c3124774f172d15d3c56b4674f0c8711d3c2a1c7b4f168716d3c286c6b4f1e1b12d3c546c734f169b14d3c2f6c634f153b10d3c781c7d4f1d071753c791c6d4f14fb1353c7d1c754f1fcd1553cfc9c654f24a71153c54d4794f1d951653c2f24694f177512e84929e180238a7854a8a29e3e2a30a78b7a8829e14620a409f93c29545e4f08831b93c7e544e4f29a11d93c25f4564f08151993c2e94464f1e051ddd4f49e2be22d278fbd8d49e110e25278ea38e49e2b5a29278b968c49e2dba21278f818f89e186a2e278bca8d89e668226279f448e89e2c362a278ee68c5c2644f1f5b06244889e12523c27860882142584f17d305c54d09e180224278bd68e09e4c4628279fc38c09e39ca202785728ff1e2dca2fc78ab38df1e18ae27c78b2b8ef1e16ee2bc784d78cf1e3b5e23c78ef78f71e143e2dc79b238d71e458e25c78b968e71e548e29c78af88c71e174621c785ad8fb1e3f8e2ec786248db1e102626c785e68eb1e6b221dac9563c2fcc658f2cad15de48b1e17463cc78ad68b31e110e34c786438931e150e38c7840d8a31e143630c78f0d8831e14763f478afd8bd1e3f8e37478a9d89d1e29f63b4784cc8ad1e2a6a3347849a88d1e10263d478eca8b51e2b2a354785f08951e1806394786508a51e637a31478a708851e2dc23e4784478b91e2a8a15589b23c2cb44c8f09fd1d23cc90c12692a47840d8c91e3ef626909123c57c4788f0ba31623c751c688f1f471223c206c708f151b1423c2d6c608f1fc71023c5a1c6c813f8786008be1e2be237878bd689e1e17463b87852a8ae1e5e0e33878bf188e1e2dae3d8785768b61e11c6358793888961e7986398798e88a61e3a8e318785a38861e2e8e3e8785028ba1e3b5a36878ad689a1e10363a87850d8aa1e3c3632878a9688a1e2e5a3c878ff58b21e10b6348785ad8921e16f638878e838a21e29f6308797d98821e18923f0799a08be4a5e0f15f11b83c2e8c4e0f3abb1d83c3214560f1e851983c7e5c460f0c891e83c7a245a0f1ce31a83cc7444a0f2c431c83c76b4520f15ad1883c2814420f15051f03c78145c0f152d1b03cb01c4c0f1d471d03c5d1c540f081b1903c786c440f1feb1e03ccd046c452c078bd68d01e14aa24079edd8e01e3c3628078f4d8c01e3a76200785838ffee128e2ffb8fe68dfee636227fb933d8efee3e062bfb861a8cfee2dfa23fb8f1a8f7ee46f62dfb9b7d8d7ee668225fb8ff58e7ee3a3629fb840d8c7ee163621fb8fbd8fbee2f0e2efb935d856526df70c01137dc5eb475f71795157dc7dec65f708fb117dc206c79f70a1b167dc7fac69f71f1b127dc7f6c71f70807147dc261c61f71e07107dc29047ef70a1917bdc56d46ef71e1d13bdc228476f7159d15bdc767466f71f710b7a48dee18023d7b8b808b5ee18c2357b8518895ee2f2a397b8fbd8a5ee39f6317b840d885ee2a363e7b842d8b9ee2ab6367b8638873c24cf70a551d3dc24f454f722c1193dc25f444f709871e3dc2e1c58f7081b1a3dc546c48f71ddb1c3dc581c50f708c7183dc281c40f709c31fddc56d45f773bbb1bddc20544f770a310b7a4eeee14aa2bbb8b888ceee13c223bb8574859627b7717ad16ddc586c6b7714fb12ddc761c7377334114ddc8b046377179510ddc7e547d771f03175dc220c6d7708dd135dc76743c393abb86008aaee2be232bb85d188aee14aa3cbb8b888b2ee737a34bb8528892ee2aa238bb8ea88a2ee164e30bb8f8b882ee2f2e3f3b852b8bcee16ae373b856b89cee17ae3b3b84408acee3e12333b9ced88cee3a8e3d3b85a38b4ee2e8e353b8fa3894ee1036393b850d8a4ee3c36313b8a8d884ee14763e3b8fe38b8ee2d36363b8a9d898ee12b63a3b8b438a8ee1332323b84f0888ee15e23c3b8e788b0ee3b5a343b8ad6890ee3df2383b85028a0ee2a0a303b85d2880ee19423fdb85968bf6e3b2e37db841b89f6e10263bdb8f748af6e55fa33db8f8988f6e2ab23ddb854b8b76e2dc2) (ReplayFast.packedGroup 6 0x255f85d18e57e58be295f840d8c57e110e215f8ed68f97e2b5a2e5f85968d97e64be265f850d8e97e2eb62a5f84138c90264bf1711112fc566c78bf1dfb1c2f4b17e2e22345f84cd8917e2bf6385f8588874d250bf379f182fc2e8c40bf1fe31fcfc597c5f3f175f12c44de7e2be2279f8bd68ee7e17462b9f9ef78ce7e3d06239f8ec18f67e13c62d9f8ef18d67e2dda259f8fb18e67e583e299f94408c67e5d5e219f9a378fa7e4ade2e9f9d8f8da7e3cb6269f84ad8ea7e14362a9f8f0d8ca7e2e36229f85ed8f27e16f62c9f85438d27e5cd2249f9e378e27e3b5a289f84818c27e3fa2209f85a48fc7e6a3e2f1f9b798dc7e152a271f8e7482702763f15f1158fc7bc4663f16f1118fc75247a3f23e1168fcb5bc3b59351f86008947e14aa391f8b888a47e2cb6311f8f2d8847e10363e1f850d8b87e1336361f857d8987e2bf63a1f85bd8a87e18aa321f9e378887e3a6a3c1f8b8082c42583f0a551a0fc5c44483f08611c0fccd04503f0c1b180fc586c403f0a1b1ff7c786c5fdf159b1bf7c77ec4fdf1efb1df7cb9a457df0b1119f7c315447df090318774f7be2f5a2def85d18d7be2e2225ef92578e7be157a29ef8b5e8c7be3d7a21ef8bf18fbbe15da2eef84718dbbe41de26ef84308ebbe66822aef8ff58cbbe183622ef840d8f3be14362cef8ea38d3be2b3624ef8efd8e3be2a0628ef85888c3be132a1d349077c57c47edf288117b7cbabc6edf346f13b7c99bc76df256f15b7c752466df1fd111b7c76b47adf3c6f16b7c321c6adf0a1b05bd495be2be2396f852a8a5be1892316f85ad885be10363e6f8a838b9be110e366f8fe6876b24cdf1ef11d37c256c54df1e1b1937c5d1c44df16dd0a814f1be18022c6f852a8a64a68df15f11237caebc70df1ef11437c596c60df095b1037c206c7f5f1e1b17d7c2d6c6f5f0a8713d7c3124775f1dcd0ed64aebe180233af8af888ebe14623daf86188b6be148235af8624896be3e2a39af85ad8a6be3b2a31af840d886be2eea3eaf8443876b25d5f15f11b57c7fac4d5f161b1d57c206c555f1e1b1957c596c455f08871e57c7d6c595f1ef11a57c94043b5924af86008e2be2be228af85d18c2be14aa20af94b68fcbe703a2f2f8e828dcbe2d0a272f85338ecbe172e2b2f84bb8ccbe2b5e232f84378f4be12de2d2f84778d4be1912252f8e718e4be2e1e292f8f0d8c4be2dc2212f8ecd8f8be3df62e2f85fd8d8be160e262f85438e8be128e2a2f8ba38c8be18aa222f8ed68f0be2b5a2c2f8e668d0be3f9a242f9da78e0be539e282f84be8c0be5b9e202f84c38ff3e2f0e2fcf840d8df3e163627cf8b2d8ef3e3ef62bcf8e8d8cf3e3de223cf8bba8f73e1462319296e7c5eb46b9f22c112e7c7874739f16fd0a814a73e180231cf849e8873e3fca3ecf8fca8bb3e6c1236cf8fbd89b3e11f63acf8b188ab3e3eea32cf851888b3e10363ccf850d8b33e3fd634cf84c38933e17b638cf8fc38a33e148230cf90248833e29d23f4f8f8a8bd3e3a42374f862e89d3e3c061d349da7c5f14569f17ad19a7c5c44469f0ca11ea7c21845a9f33411aa7c2c444a9f1feb1ca7c746c529f081b18a7c2c6c429f09bb1f27c7dec5c9f09c71b27c5e1c4c9f22c11d27cb63c549f15951927c5c54449f0c351e27c7874589f15031a27c2474489f0b9d1c27c5674509f15bd1827c5ee4409f15a31fc7ca4545f1f15cf1bc7c2bbc4f1f0c111dc7c77e4571f086919c7cbaac471f2ac71ec7c7ba43e312d8f8bd68d63e3fca258f8b4a8e63e3c3a298f8b7e874d2631f080110c7c30047d1f17c51747c2eb46d1f17ad1347c875c751f0c411547c2aa4651f15a91147c76a4791f0ba91647c2a9c691f1ea71247c5c5c711f08971447c55dc611f1d771047c5ddc7e1f0af71787c5bdc6e1f1df71387c2fdc761f0c0f1587c283c661f0c811187c26047a1f1eed1687ca4b46a1f2fed1287c891c721f1ef91487c2814621f15051087c2e947c1f1e051707c5d146c1f1e0f1307c29dc741f1ee91507c5cfc641f2cb71107ccbdc781f0ca11607cabf4681f33f71207cab1c701f1f191407c79a4601f16691007c27747fef25dd17fbc53b46fef1fe113fbc5eac77ef0b0115fbc54cc126533f7911385f1247ef0ba31efbc29545bef1f031afbc97044bef09fd1cfbc786c53ef081318fbc5dec43ef14fb1f7bc7f1c5def0a151b7bc56544def081b1d7bc30d455ef08870ad64cbde2be222f785d18f3de60ee2cf78ed68d3de2b5a24f78a968e3de165a28f79b3b8c3de76ee20f786248fdde179a2f7784098ddde3f8e277799bb8209a76ef0b5b15bbc5d6c66ef081b11bbc286c7aef165b16bbc316c6cf535778af8895de174639778ee68a5de2b9a31778624885de10263e778a6d8b9de163616269b3bc57c44cef0ba31d3bc752454ef0c49193bc2d6c44ef14db1e3bc206c58ef0b1b1a3bc2e6c48ef16271c3bc24c450ef15cd04094c1de2be22077852a8fede2e222fb784438dede190e27b785438eede10362bb7850d8cede3c3623b784cd8f6de10b62db785ad8d6de15f625b78afd8e6de16f629b784ad8c6de29f621b785888fade18922eb7862a8dade456e26b786388eade39e22ab786188cade142a2096915bc54b4796f0b150a9a4b2de2be234b78be2892de14aa38b78b888a2de2e1230b78b96882de2b5a3f3784438bcde190e3737840d89cde14363b37857d8acde2d3633378a9d88cde18aa3d3784f08b4de2cb235378fdb894de2dc2393784348a4de2b0a31378a9f884de167e3e3784df8b8de2b7e363785df898de3f7e3a37863f8a8de2cfe32378f3f888de12fe3c378ebf8b0de2efe343792eb890de2fa6383785c58a0de2d963037842a880de117e3fd7847f8bf5e39fe37d78b7f89f5e13fe3bd78aff8af5e3bfe33d78b5f88f5e17fe3dd78f5f8b75e104635d784fa82de24baf090b1cebc296453af16dd18ebc56f4110521d786008fb5e2be22ed78bd68db5e174626d7852a8eb5e59b62ad79a138cb5e183a22d786418f35e3d062cd784c18d35e2b06))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16413450c2c0491431fe13850c27a4a14308b10510582862be240a18be29fc862f5a5f2185d19bc8614aa4f21ab109dc862b2a57218f7299c863b3a47218ff29ec862a065b2184419ac8613fa4b218e9c9cc86134a53218bd298c86102643218fe39f48610365d218a839b486110e4d218ed69d4862b5a55218e66994863f9a45218b969e486797e5921959f9a4863e124921b6a09c4862a6e51218e9483142c2430ba32090c7decfc4314fb2f10c206cdc431e1b2710c7f1cec430a873d6055886180266218af8918862f5a7a2185d19688614aa6a21858a928863e2a72219ae1948864d026221b560908863c367c218f81970862a066c218b0d930861936742184ad950863d7664218edd910863f7678218a7d96086180e68218483920863d8e70218ee394086134a60218bd2900863b3a7fc185ce97f062b3a6fc18b0c93f06f98277c18fca95f062b4667c18e6691f06de827bc18ed696f0614826bc18ada92f06110e73c1864394f062e8263c185a090f0615ea7dc1840d9770614366dc1863c9370615f675c18fe3957062a4e65c1856d91706117279c1862a96706102669c18fa492706b10271c185969470616a661c192b79070617927ec18fbc82c8abd830ba33760c751c9d831f473b60c206cad83151b3360c7f1c8d8316873d60c204cb5830b2d0ad65ab0617464ac184fe9cb06186a52c1840998b062b5a42c199f087f1af98308012e60c3004d98317ad2660c56f4e9831d9d2a60ca454c9831f952260c7f84f1836f412c60c2904d18316412460c2c04e1830bd32860c30ccc18317d32060c28ccfe8315cb2fa0c7b2c74296f41860093d062be277418b8895d062aa267418ea891d0611027b41857882982b683080135a0c3004968309f139a0c57c4a6830a4131a0c3124868316413ea0c292472015d41851982dcada830c0126a0c57c4ea8317c52aa0c5eb4ca830ba322a0c2954f28321df2ca0c5e04d283166124a0c5d84e28308e128a0c5e24c2831f8920a0c5c9cfc8316a72f20c599cdc831d672720c739cec831de72b20c2f9ccc830a172320c585cf4831f012d20c5a04d48308892520c569ce48316e12920cfffcc4830b152120c5c54f88335c32e20c5864d8835b012620d6204e8831dad2a20c56b4c8831ccd2220c2cb4f08379812c20c204cd0831fc72420c309ce083081b2820c786cc0831f7b2020c581cff0315072fc0c751cdf0309c727c0c301cef031d872bc0c7f34cf0315b523c0c8b04f7031e1d2dc0c7f94d703150325c0c7e54e703091d29c0c5674c7030ca121c0c5bd4fb0315a32ec0cd77cdb03163126c0c245ceb0317a72ac0c7fe4cb03213f22c0c7ba45d5579818400966062b9a69818fb392606a50271818650946062d4261818ad09060616027e8185e997a0618666e818be993a06146676818ae595a063d966681842a91a063eaa7a818f7296a062dba6a81934092a063f2a72818f0d853eaa50317ad3140cf2fc850315e53e40d5204b9031e1d3640c761c99031e1b3a40c5b744d015481849e992064d0244818f0d9e2063b8e4200ac40c5eb4d1030ba32440c221ce10316872840c206cc103151b2040c57ecfe0309872f80c7f1cde031f472780c2cd4ee0322c12b80c7874ce030b2d2380c540cf603087d040956c062f5a6b0185d192c0613fa7301848194c063c066301861a90c064d027d018ad6974063c366d01844393406190e75018fcd9540614b6650184ad914063d7679018fdd9640629f669018ec3924063d8e71018ee39440610366101850d904063c3a7e018fe3978063c4e6e01848e9380610267601ae0095806840266018549918063a867a018561968062d866a018e91928061172720184989480611f26201863882bc284030bad3e00c9f7c17455c0184009b0062f5a4c0186509d0062d4254018ad0990063f2a440185809e0063dca58018bce9a00617a6480186199c006152650018be998006146640018e668c6aa7fff080117ffc5f146fff0bad13ffc5eb477ff1da315ffc2e8c67ff3a7f11ffc55f47bff16fd16ffc27f46bff090312ffcdefc73ff0ca114ffc5a8463ff15a110ffc5e547dff0b01177fc7dec6dff14fb137fc73ec75ff1fd3157fc30cc65ff0933117fc206c79ff1e1b167fc546c69ff0833127fc28cc71ff1533147fc57ec61ff0987107fc7f1c7eff0a8717bfc2f1c6eff15eb13bfc53ac76ff17ab15bfc54d466ff1e1d11bfc204c7aff1dad16bfc20b46aff091d12bfc304c72ff0b1314bfc53b462ff0b6310bfc568c7cff1cc5173fc308c6cff0917133fc7d4c14a53a7f85d18a9fe3a6a327f8afd889fe3bf63c7f840d8b1fe1436347f8443891fe3a8e387f8ac38a1fe104e307f8ed6881fe2b5a3fbf91608befe165a24809bdfc5eb44f7f0ba31ddfc5bf4577f09fd19dfc240c477f1e031edfcd8fc5b7f15951adfc7b944b7f3cbf1cdfc7334537f1dad18dfc221c437f0c871f5fc206c5d7f0a1b1b5fc261c4d7f1fc71d5fc789c557f1e1d195fc204c457f179d05494f2fe13e22cbf8be28d2fe567e24bf99fb8e2fe18a228bf8a948c2fe161220bf8ab98fcfe2ee62f3f8be98dcfe3c66273f8ae58ecfe13963eaa959fc7acc667f09b3119fc5f4c7a7f0833169fc5b2c6a7f1dcb1f55494fe2f8a393f86088a4fe298a313f95f28cfda427f17c51f1fc77e45c7f08690f8c4d8fe175a263f8bd68e8fe17462a3f8fbd8c8fe29f6223f8e7d8f0fe10362c3f8f0d8d0fe2a36243f84c38e0fe3f8e283f85438c0fe178e203f8f0e8ff7e10262fdf8ed68df7e123a27df8ae68ef7e16262bdf8e668cf7e3ece23df8ad18f77e63be2ddf96d58245a6bbf1ff312efcab1c73bf0a3314efc56cc67ed31df92f58200243bf0c011f6fc57c45dbf17ad1b6fc2e8c4dbf285f1d6fc739455bf0ae5196fc5b9445bf1daf1e6fc2fbc59bf0a1f1a6fc2c7c49bf15811c6fcd57c51bf09fd186fc240c41bf15951fafc7dec5ebf14fb1bafc206c4ebf1e1b1dafc2d6c56bf1fc719afc2a1c46bf0c491eafc204c5abf0bcd0ed64d57e2be2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb33398c56cc8e6317d33d98c28ccb6630bd33598c59cc966328213998c22c43ae1533185d198cc62ffe43318ed69f4c62b5a5d3185969b4c6146a4d3184099d4c66aee55318413994c6133e4531850d9e4c63a1a5931841d9a4c62e7649318fec9c4c63c3251318b02984c6180a41318b1f9f8c6185e5e31957e9b8c63da24e3184289d8c616e256318639998c62fa6463185e99e8c62ae65a3194109a8c62fc23e00a518c2e8ce4631ffd3960548c61802623184f8908c62f8a7c318bd6970c617466c318bff930c62f2a74318aca950c6668264318460910c6136e78318520960c63a5268318ae0920c6124270318b10940c65042603185e9900c63fa67fd1861997f462c666fd18bfc93f462fa677d1841995f46146667d18f1991f463d667bd1863996f4611966bd18a9592f4616e673d1861594f4610a263d19f0090f4611927dd18608977463d926dd18a6493746299e75d18eb895746127265d1ad68917463d4a79d185d2967469da269d18bfe927463ffa71d18f0e94746102661d18ece9074610ba7ed18fe397b4616b26ed1840d824ea9da30a553b68c9374ada31fd93368c31548da3173b3d68c286c2df55ad18bd69ab4614aa4ad197109cb463c3652d18bbd98b46148e42d18ee39f346d1a25cd18f0e9b346142a4cd1852e9d3462ffa54d18eda993463a2a44d1856e9e346136a58d18ee182832d1a317ad2468c5ffce1a31fe52868c5e74c1a3099f2068c568cfea3088d0b1f57d462f8a6f518ed193d46174677518bff95d4682a267518bca91d462b2a7b5199a096d463dca6b5184db92d463a527351862894d463d66635184d990d46567e7d518be99754610666d518e66935462d9675518fb5955463b9665518ed69154610aa7951846a96546110e69518f09925461036715185b1945463f8e61518b498204a82a30c013f28c27c4bca317c53728c2eb49ca317ad3b28c5ffcaca316153328c7c548ca317153d28c2904b4a31e1d3528c590494a30c153928c2474a4a31f953128ccd0484a309b73e28c74a4b8a317f93628c314498a31eb33a28c26cca8a315b33228c5f4c88a308333c28c28ccb0a30bd33428c7ccc90a315733828c26aca0a3174b3028c59cc80a328213fc8c53b4bf2308b137c8c5fa49f231d713bc8c79c4af230a2133c8c74348f2317e13dc8c5f94b7233e0135c8c5924567d4b9191609ce46aec253918a9c98e463a7243918bd29f64618ca5d91b1089b646b2224d91b2c89d64614a25591a1f087a5acb23080122c8c27c4f32317c52cc8cb504d323296d24c8ce104e323669128c8c5944c3231e5120c8c545cfd230c972f48c74a4dd2317f92748c5b84ed230c512b48cf0343ce16691840091a4618027a918be296a4687c26a91843b92a46149e72918fa794a46121e62918f1b90a462dc27c918e949724618a26c918f5993246136674918be9952461066649185e991246181678918599962462a1668918b4c922468e2270918aca942463dca6091846090246f7427f11852097c463fca6f118ae093c462a9e7711858095c4618d267118b68875028e230c013d88c5eb4b6231f153588c5c54962326813988dab04a6230a413188c787486231e1b3e88c540cba231f413688c5d049a231dbb3a88c56f4aa23159d3288c31e48a2308593c88c21a4109d591184f89a4462f8a49118ed19c446129a511185a69844616ae411185479f84652da5e118b709b846116e4e118e949d84618a2561184d999846106646118ee59e8463eaa5a118a6a9a8463dca4a118ade9c8462b2a5211b5608540ac42308012108c5f14f8230bad2e08c2e8cd82317652608c2394e8230a572a08c7c3cc823296d2208c5b84f0230b372c08c74a4d0230c512408c26cce02308332808c772cc02308d52008c7d54ffc315bd2ff0c7334dfc3150327f0c76b4efc309fd2bf0c221ccfc3081323f0c206c3f8d7be185d196f86130e6be18ec392f86103673e18f0d94f86110e63e186139eb0287c30c013ef0c27c4bbc317c536f0c5eb49bc371613af0d1984abc31ce132f0c2b848bc316e13cf0d5d84b3c31d3934f0c5e9493c30a9738f0c263ca3c30b8f30f0c2c3c83c373613f70c9bb4bdc3296d3770ce1049dc308c13b70c7d04adc317413370c58dc8dc315953d70c74a4b5c317f93570c2c5495c317153970c9a04a5c36ac13170c787485c31e1b3e70c540cb9c3159d3670c76ec99c30c073a70c241ca9c31dc73270c31e489c315b53c70c568cb1c3150f3470c5bd491c31f8f3870cabf4a1c30c8f3070c223481c333f73fb0c7b44bec30b0937b0c2dc49ec315733bb0c5f4c18e5576185d199d863e0647618b7e9ed8613fa5b6184099ad8671d64b618f0d8309ae6c3080129b0c3004c6c309f121b0c2a5cfac30b0f2eb0cb504dac30a4126b0c5704eac30b012ab0c2f4ccac30c3322b0c5f4cf2c30a332cb0c7accd2c30b7324b0ccfdc16117161840094586175a61618b54905863d527e618f8b979863cee6e6194b6939866bbe7661861b959862f8a66618bfc87c628cc30c013d30c5eb4b4c341a13530d668494c317953930c5654a4c31ee53130c230484c35c613e30c73b4c1415c6186009b1862be24c61852a9d1862e225461bdd0991862f2e44618f409e186151258619e5f9a186399a48618ed69c186110e506186439818610364061850d9fe8613365fa1857d9be862bf64fa184c39de8616f657a1858899e8618aa47a196c782852f7430c012dd0c5eb4d7430a5525d0c9bb4e7432d4129d0c2904c7431e1d21d0cb73cfb4316212ed0c5bf4db431f0326d0ce9fceb431d392ad0c3154cb43097d22d0c2becf343081b0b23566862f5a69a18b8a926864d0271a1ab10946863c3661a18ec387872834308013f50c3004bd4317c53750c2eb49d431da33b50c5cf4ad4308bd3350c2b5c8d432d413d50ca5b4b54316b73550c74a495430c513950c7acca54309b33150c5f4c854308333e50c2f4cb9431f333650c772c994308d53a50c7b94a94315953250c585489431f153c50c2904b143) (ReplayFast.packedGroup 6 0x14fb2c94c7d1cd25308832494c25f4e25376292894c2e94c25316a52094cff14fc533aa12f14d7f24dc530c492714c21c42c5176298600958a6b45266298fca918a63d827a29856085962b4530c013514c7d0494530b410b2c5c8a6110e52298ea3988a62b5a4229861a87c0af8530a552e14c54e4d8531d392614c2694e85317a52a14c3194c8530acf2214c5e3cf05335df2c14d2f24d05377c92414c2abce0535fc92814c206cc05308872014c591cff931d4726e457f263fb66fc985dd93f262c3208f8bbe4c5f14af9309f933e4c7ba48f931f193de4c84fcb7931fa935e4c5ee4145d4bc9852a9cf262b7653c98edd98f26143643c98f0d9f726190e5dc985a39b726128e4dc98ad69d72612fa2964aae4d2b24cb9349c922e4c7c0cf39315392ce4c2b3cd39343093e4452726180271c9852a947263a8e61c98ba39072610367ec98f0d97b263fd66ec9857d93b262bf676c98a7d95b2618aa66c98e9a91b262f2a7ac98aca96b262c426ac9846082902959308013964c57c4a5930bad3164c29548593157d3e64cf884b9931dfd3664d0c24999335df3a64df224a9935e493264c7dec899308fb3c64c53ecb1931cfb3464c206c91930a1b3864c786ca193151b3064c2d6c81930a3b3fa4c54ecbe931e4737a4c2a1c9e9317473ba4c2f1cae93099933a4c76b48e9315ad3da4c220cb6930aa335a4c73349693321739a4c5cb4a693097d31a4c24fc86931db73ea4c3124ba933fc536a4c77349a930b493aa4c5964aa931d9f32a4c7ea48a9356613ca4c57a4b29309e934a4c2f74929314ed38a4c5eaca29331df30a4c54cc82931ce13f24c24cc16015e4984009b92618024e498be29d9262e2256498bca999262b2a46498f729e92611825a49b8249a92610364a49844d9c926110e52498ed698926399a4249990b9f126797e5c498edb9b12614c24c498e709d12615c254498e94991262b82444985809e12617a658498be99a1263d664849b88482142e09308012824c3004c09309f12024c57c4ff1317c52fc4c2eb4df130a5527c4c7facef130b5b2bc4c2eeccf130c7b23c4c2becf71315fb2dc4ccd04d7130a4125c4c3154e7131db729c4c5704c713162121c4c7884fb1309212ec4c54d4db131d2926c4c5fe4eb13172d2ac4c3124cb130a4922c4cff14f31356892cc4c7a94d31316f924c4c2abce3131ee928c4c94fcc3131f1920c4c2c24fd13171d2f44c2dccdd13325d2744c28cced130c33058055a2614aa66898e7c91a26178a7a8990d696a263aca6a898f0d92a262af672898bbd94a2616366289850a90a263d0e3baebe44c5f14b9131d393644c31949913178f3a44c5b84a9134f093244c5e54891315953c44c7b94b1133cbf3444c733491131dad3844c221ca1130a873044c206c81131e1b3f84c7facbe131dc73784ccd04d6114f098be29dc2629f657098e7d99c263c3647098a8d9ec265cd25b0985e39ac263b6e4b0985519cc263a525309849f98c2655fa0c50a184c3284fa130ba12e84c5e54da131db72684ca204ea130c6518c755426148665098f689142616e279098eba9642614e669098419858aa9213162105205c4261002510984f89842667ee41098ff08e402fc130c012f04c5f14dc1317ad2704c5ffcec135ec12b04d8484cc137be12304d57c4f4130aa92d04c56a4d4130ba92504c5ddce4131df72904c7fdcc4130c0f2104c3204f81309812e04ca4b4d8130c652604c2e94e8136df12a04c29c4c8131d292204c2e8cf01317112c04c2e84d0135ff12404c5b74e01317952804c7c0cc0130a612004c27f4ffe367e1044d57fc6d5826ff18f8193fc63a7a77f18f0795fc655fa67f185d191fc610a27bf1862896fc617c26bf18a7092fc62dc273f19b5994fc63f6e63f1859690fc62cb27df18409977c68fc2093ab6f8c28dc9be32d8b3af8c5d64631d55f18bd6997c6d9e245f186509e7c6fde259f191609a7c63f2a49f18bca9c7c62e2a51f1b560987c63c3a41f18ece8540afde317ff2f78c275cdde32d412778c5b7495e176f185d195bc614aa66f1857d91bc62bf67af18fe396bc618aa6af19f04824d295e30c013978c5eb4a5e31f953178c5e5485e31f153e78c5c5467015cf1b07885eb2d9e317ff2678d2e44e9e30c3f2a78c7b5cc9e309d72278c5fdcf1e31d6f2c78c587cd1e31e5f2478c577ce1e32d412878c5b74e6e160f18b1e903c62a7a1e1cbfb8c2004bee31da337b8c5ffc9ee31ce13bb8c5504aee3096933b8c31a45939477185969edc63ffa36b2adb8c7f44d6e30a0525b8c31c44ba17371860094dc62be263718be290dc62f5a7d718bff975c6bea26d718a70935c639c275718570955c62dc265718ec7915c6a46279718b0a965c63e2a69718b8a925c6148271718f0e945c6182a6171848e905c63ed27e718fca979c666826e718ba0939c6136e76718e94959c62ff26671b0d8919c6299e7a71849c969c694626a719359929c6e36272719710949c63c3662718ee3909c690e27c718596971c63b8a6c718ad6931c6110e74718f43951c610366471858d911c616b678718abd961c61892687184a28759290e315f13838c2eb4a0e317ad3038c2e8c80e317ff3fd8c204cbf631fc737d8c589c9f63081b3bd8c2c6caf63093b33d8c29ec8f6308873dd8c536cb7631dad35d8c31249763357739d8c2514a763099f31d8c759487630b593ed8c7434bb631ec536d8c56749b630caf3ad8c568cab630cb132d8c58fc8b631d713cd8c2774b3630c7334d8c53b4936317d304d55c6c63d4a51b185d298ac2c36366b120d8c5f4cfd631eb32f58c2144dd6333f72758c7f84ed633e012b58cc404504166b185d691ac617a67ab18f9996ac613566ab1941092ac629da72b1845894ac62fd23c66b158c57c485630ba33e58c5ffcb9634a313658c9acc996353313a58c221ca9630c873258c206c89630a1b3c58c2d6cb1631fc73458c2b6c91630c493858c204ca1631f493058c773481630b2d3f98c267cbe6336b33798c74349e630be13b98c2144ae63))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46398e679e8e6121e5a398f1b9a8e62dc24a398e949c8e618a252398f59988e6136642398be99f0e610665c398b659b0e613564c398ee59d0e610aa5439b32c990e62b2a44398f8a9e0e62e2a583993409a0e6148248398f0e9c0e63c3650398fa0980e6123a4039843e9ff66108e5fd98a769bf6618ba4fd984ee9df663a8616ceabecc2004cfb30c0123ecd1764f7b36cd92decc56dcd7b30b8f25ecc5b84e7b30c5129ecc7accc7b309b321ecc5f4cfbb308332eecc2f4cdbb31f3326ecc5b2cebb31dcb2aecc2154cbb366592a505176613e279d98be296766125269d98a94927663a5271d98a92947662e4a61d98a9b907662c6e7ed99aef97b6616126ed98b7093b662ae676d98bb995b662fa666d98f1991b663d667ad9848596b662b966ad9863592b66139672d98bc894b6610aa62d9b88490b66fee27cd98f8c973663eb21f98b66cc300499b357593a6cc7384a9b30ae1326cc5b8489b373613c6cc2c3cb1b31637346cc230491b35d99386cc5654a1b31fe1306cc27a481b316153facc2144beb31eb337acc22c49eb317d33bacc7ccc14415759840099d661802475984f89ed662f8a5b598bd69ad663b464b5986289cd663d66535984d998d662fa6435984199f56617a65d598f859b5662d964d598fb59d5663b965559842a99566ccb245598aca9e5663e2a59598b8a9a566148249598f0e9c5662c825159843e98566160241598a819f9663fc25e5984f49b9662afa4e5984ec9d9662e0a56598e6282d8accb317ad232cc7b94f4b32b3f2d2cc2354d4b31ccd252cc56f4e4b31dad292ccb73cc4b30c87212cc5e74fa317c598600971662f8a6c5985d6931662ffe7459861f951663dae64598eb7911663cbe78598aef96166136e68598e9492166e33270598ec794166127260598a6790166eb327f998aca97e663dca6f99846093e66148277998ae095e66bb326799862891e663d667b9984d996e662fa66b99841992e662d9673998ee594e6614d66399842a90e6611aa7d998a8e87ef2bb33080136ccc73849b330ae122245d6662f5a55998b0a996662e2a4599a0a89e6663c3a59998e709a66615c24999848e986c2e333080128ccc3004c3330bad20ccc5b84fd3341512f4cc3144dd331595274cc7acced3309b32b4cc56cccd331ee5234cc2304f53317d32d4cc20ccd5330a33254cc2904e5330bd3294cc5b2cc53309ab214cc772cf9331ff32e4cc5704d9330855264cc2354e9330b012a4cc2ef4c9330c69224cc53b4f133155d2b30562662be268998fbd9226629f67099840d942663c36609985ad90266150e7f198ed697c662b5a6f1985e68e3929e330c013b8cc2954ae330887338cc2a1c8e33081b3d8cc786cb6330afb358cc57ec963314fb398cc3154a6331d35318cd2bc4863316211aaf5f46614365d198f1382a4ada330801268cc27c4ea331da32a8cc5ffcca331501228cc7404f2331e612c8cc2584d2331561248cc7584e2330909288cc5424c2330b27208cc2a9cfc3309e72f0cc5f9cdc330817270cc5e44ec3326ed2b0cc891ccc331eb3230cc26ccf43322c12d0cc5f4cd4330833250cc7c2ce43309ab290cc7dacc433150b210cc772cf8330b632e0cd1064d83317ad260cc7c0ce83308832a0cc5bf4c833087d0f0e510662f8a78198a9c960663a7268198ed392066134e7019b27494066398a60198ade900663db27fe98abe8540abfd3080137f4c27c49fd317c53bf4c2eb4afd31da333f4c5ffc8fd340e93df4c5404b7d31d0135f4c798497d3096139f4c5584a7d31d6131f4c242487d315093ef4c2c9cbbd30aa736f4c279c9bd317e73af4c205cabd30c1732f4d7b048bd361213cf4def84b3d32d4134f4c8b0493d3576138f4d2bc4a3d3153930f4c74e483d30ca13f74c769cbdd309a73774c5e449dd31eb33b74c26ccadd317d33374c20cc8dd31f0b3d74c26acb5d31f6b3574c542c95d31dcb3974d93a4a5d315bd3174c2ef485d317bd3e74c540cb9d314ed3674c2d8c99d3157d3a74c57a4a9d31cc5056c593a62f8a44e985d69e3a611aa58e9842c9a3a618b248e98f4e9c3a63f8a50e98a76983a62bd21cd8a074c5eb4fed30ba32fb4c5ffcded37e0927b4c2874eed30c832bb4c7a0cced3098323b4c560cf6d31d832db4c775cd6d317d725b4c203ce6d31f6f29b4c547cc6d31d5f21b4c2f7cfad316ed2eb4c57b4dad30ae326b4c28fcead316dd2334555a617c217d8b2b4c56cc10a145698f62853e2f2d308232cb4c32c4d2d30c0d24b4d02a43ae1716985e9945a62ce66169b99882c0282d30a553f34c56b4bcd308873734c206c9cd30afb3b34c57ecacd30c55049a599a693621eb2a334d5724f4d316152d34c2c54d4d31f152534d51a4e4d30ba12934c76dcc4d32d8b2134c5d64f8d3318f2e34c74e4d8d317a52634c3194e8d336a1142f551a6100264698600911a613e278698af8961a62f8a6869be14921a6e4527069840d941a63fd66069842d901a616b67fa98f6d97ea63fb66fa9851d93ea6148277a98b2095ea6b65267a98f8191ea674027ba985a396ea62e8e6ba98fa392ea6399a73a9850d94ea63c3663a98a8d90ea62a767da98add976a629f66da98ee3936a62d0e75a98551956a62b5a65a9849f916a6105a79a98b96966a6146a69a98ffc926a6189271a99f33946a6149261a99fe2906a63b9a7ea98ea497aa63b6e6ea98ecf93aa63a5276a98b8695aa6fe5266a9aa5491aa63d4a7aa996d996aa6180a6aa9851792aa63da272a9957e94aa616e262a9842890aa618e67ca98be9972a617a66ca98ab9932a6160274a98bf082c22a95323ad3254c7ee489531ec53c54c28bcb1530aaf3454c7b44915308233854c32c4a1530b713054c303481532f3506395fca6175a5f2985679bca613324f29bb149dca62f1e57298b7099ca6797e472998ef9eca62bca2daaad94c57c4d6530a552594c77f4e6530c352994c58d4c65309992194c56b4fa530c872e94c2a1cda5316872694c286cea531e1b2a94c546cca53153b2294c791cf253) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d393a12ccd04a84b1f0f3212c2cdc884b16e13c12c5fe4b04b1d293412c3144904b09b33812c56cca04b08333012c28cc804b1dcb3fe2c59ccbf8b08d537e2c7d549f8b15bd3be2c7334af8b2dcf33e2c76b48f8b0c873de2c286cb78b1e2735e2c2a4c978b0ac339e2c750ca78b16c331e2c5bbc878b171f3ee2c773cbb8b088d36e2c7b4416e14dc586009d7162f8a55c58bff99716f3f245c5aefc9e716e18a59c5844b9a71615ee49c58efb9c7163fee51c5864098716130241c5b6f89fb16448e5ec5ac4c9bb1614e24ec58e949db162dba56c585d199b162e2246c584419eb162b7a5ac58f899ab1614fa4ac58ed69cb163f6e52c5854398b162dc242c58f0d9f31618a25cc5864d9b3163d664cc584d99d3162fa654c58419993162d9644c58ee59e31610aa58c5846a9a3163dca48c5853087e52e18b0c012862c57c4c18b17ff2062d7614fe8b0a512fa2c5e5cde8b0b5727a2c2b5cee8b09d72ba2c2204ce8b1e8123a2c7c24aa897b458bd696d1614aa6b45850a92d163c3a73458b8a85652a68b080131a2c3144868b1eb33ea2c56ccba8b2b3f36a2c5f4c9a8b0a333aa2c7794e2d155458be2995162f5a454585d19e51614aa59458b889a5162dba49459bac9c516e70a5145840d985163fb6414584c39f916d8325e4585a39b9162e8e4e458fa39d916143656458f0d999162a3646458b4d9e9162a765a4585bd9a91619364a4584ad9c91629f652458b439891613c242458ed69f1162b5a5c458e669b1163e264c458ae69d116ff0a54458f7299116142a4445842e9e11616b25845854b9a1162dc24845959f9c116797e50458628981163a52404598458745aff0b17112fc2c5654df0b1f9527c2c5c54ef0b0c352bc2c28d4cf0b6f4123c2c2984f70b1ea52dc2c2814d70b398325c2cb6cc5e0d738585d194e16110e63858ea390e163b5a7d858f898220abb0b26ed36c2cb5049b0b22473ac2d6264ab0b16dd32c2c5f148b0b17ff3cc2d2bc4b30b6c1934c2ccd04930b0c3f38c2c7b5ca30b1d6f30c2c797c830b15df3f42c26dcbd0b1d293742c30049d0b09f13b42c5f14ad0b17ad3342c768c8d0b17ff3d42c5fe4b50b71993542c763c950b15453942d8fe4a50b14cf3142d9fe4850b14e13e42c7384b90b0ae13642d6014990b17d33a42c7acca90b0c733242c572c890b0c6b3c42c2144b10b0be13442d9814910b15953842c7b94a10b08c13042c2904810b15c13f82c2484be0b28213782c7f4c9e0b0c333b82c58ccae0b08333382c28cc8e0b1e333d82c5accb60b08cb3582c54ac960b1ecb3982c53aca60b0c2b3182c7844860b08553e82c2d8cba0b14c93682c7b249a0b1d713a82c79c4aa0b71053282c78748a0b091d3c82c7f94b20b1fbd3482c267c920b08750baa5c4162ffe5105852e984162ffa41058e8a9f8169da25e058f629b816195e4e0585119d816141a56058e86826d2cc0b0c012302c5eb4f40b0ba32d02c7c54d40b17152502c5a54e40b0a412902c7874c40b1f412102c59f4f80b0b592e02c54ecd80b1d3b2602c286ce80b1e1b2a02c321cc80b08472202c76b4f00b0b13062e560162f8a68058ed19201617a670058ab99401615e660058fb59001650427ff99f0097fe616c66ff98e9893fe62fc277f9856295fe62c5a15c8b3fcc2eb48ff317ff3dfcd0544b7f30c5135fcc565497f31eb339fcc26cca7f31ee52dcc58fe6180243f985d69f7e62ffe4058aefcc5ffcdbf30aa926fcc7c5cebf317f72afcc9bb4cbf3224722fcc8b04d83179f98bff967e6134a69f98bd2927e618ca71f99496947e69df261f9858b907e629ee7ef98bfb97be62a726ef9b8b0821da9df30c013b7cc57c4adf317c5337cc768c8df317ff3d7cd8ae4b5f30a51357cc554495f31d51397cc2d44a5f31797317cc2d5c85f30ad73e7cc275cb9f30bd7367cc220499f31e813a7cc2a24a9f31539327cc74e489f31e973c7cc2a5cb1f335df347cc5b8491f35c79387cc7acca1f309b3307cc5f4c81f308333fbcc2e2cbef316cb37bcc26ac9ef31f6b3bbcc772caef3085533bcc2d8c8ef31cc53dbcc5b74b6f34d7935bcc261c96f31d8739bcc206ca6f31e1b31bcc226c86f3165b3ebcc7decbaf3268136bcdbd042f294d798bd69d5e617465579852a995e62e224579bfdc9e5e68b7259798fbd9a5e611f649798a7d9c5e610365179850d985e63c36417984cd9f9e615f65e798afd9b9e617b64e798add9d9e63f0e56798543999e62e8e467985889e9e618aa5a798e9a9a9e63b5a4a79b32c9c9e62dfa52798f01989e6162642798f0e9f1e63f723d8aae3cc27c4d8f317c5263cc3144e8f333f72a3cc5e44c8f31529223cc5494f0f317252c3cc2c24d0f37109243cc55cce0f30c69283cc5f4cc0f31f19203cc242cb9b17fb98be297ee63b466fb98f5993ee6136677b98be995ee6106667b985c591ee62d967bb984d596ee63ed66bb98ee592ee610aa73b985b194ee6398a63b9a2dc90ee62b2a7db98f72976e6ccb26db9959f936e63e8e75b98e66956e62a3665b98b43876b28b7317c53cdcc2eb4b37317ad34dcc5c549373268138dccd70ca3731e1d30dcc786c837316193f5cc2474bd730c9b375cc256c9d731fbb3b5cc53b4ad736f41335cc7bc48d731f793d5cc57a4b5730c23355cc745c95731d97395cc5fe4a5730cb105bc58ae6100242b984f89f2e62f8a5cb993769b2e65a824cb991239d2e6b13254b98b6e992e695e244b999a09e2e6f8b258b98a9c9a2e63a7248b9a8c8942e2e1733c0d0628542e6be7260b98fa7902e683427f398b708263abe7309f1379cc5f149e730bad3b9cc768cae736e39339cc25348e730b4d3d9cc557cb6730a8f359cc22dc967316e1399cc74a4a6730c51319cc7acc867309b33e9cc5f4cba730833369cc26ac9a731dcb3a9cc7d54aa7314d5329cc7b948a730b1d3c9cc56f4b2731595349cc53b492732dcf389cc9a04a27309dd309cc786c82731f5f3f1cc771cbc731d430ad15b8e618024e398be29d8e6175a56398bd6998e6afb2) (ReplayFast.packedGroup 6 0x77d5848287ee2afab1d3733eac32a443ad47d586009ef562ffe5bd5a8729af563c524bd58fd29cf5614ca53d58f3298f562e5243d586549f75611525dd5a1ca9b7563f024dd584209d75614a255d58593997563e2e45d5852b9e75616ae59d5856b9a7562dae49d584eb9c7562fae51d58440987563d0241d58e8b9fb56ceaa5ed5a76a9bb562dba5f54a76ac7decedab7b550a7d55b562f5a66d585d191b562e2a7ad58f0e96b5669226ad584c392b56103672d58ea394b563e0662d5844190b56186a7cd58f8985ab2b9ab17ad366ad635499ab1f033a6ac751ca9ab081b326ac261c89ab76f13c6ac5c543c3958d58bd69a356174648d584fe9c3562dfa50d58409983563c3a40d586139fd563c361d86afaac5f14deab171127aac2984eeab0ba12baac5fe4a6a96755844d91d5619367b55840d96d563c366b5584c392d563f8e73558ba39e392a6ab17ad31aac2e8c86ab1f953eaac5e54baab171536aad49549aab49553aaac7874aaab098732aac761c8aab081b3caac786cb2ab1d4734aac309c604949558bd69c55617465155852a985563b3a41558ff29f95611065e558ea39b956168e4e558fa39d95610365655850d999562a3646558fe39e9563a0e5a558b439a95610264a558fe69c956165a16aca92ac5eb4c4ab0a55212ac5c44f8ab4f952e2ac7674d8ab1fe5262ac5e74e8ab085d2a2ac220cc8ab0957222ac2d1cf0ab1d0d2c2ac286cd0ab169b242ac54ece0ab1e27282ac2784c0ab0b59202ac2a4cff2b0a972fcac7334df2b16e129a253e562f5a7795852a95e56692267958f0e91e56130e7b95840d96e563af66b958ea392e56142a73958f8194e562b9a6395861a85ab2872b0c013ecac57c4bb2b17ad36cac5ffc9b2b0a553acac5c44ab2b0c4932cac2d6c8b2b175b3ccac7d6cb32b08db34cac536c932b081b38cac286ca32b1e1b30cac546c832b0b1b3f4ac226cbd2b093b374ac75ec9d2b1f7b3b4ac581cad2b1507334ac221c8d2b16473d4ac751cb52b09c7354ac77ec952b161b394ac301ca52b1d87314ac78ec852b09fb3e4ac589cb92b6f15364adac54992b0bf73a4ac7fdca92b0a0f324ac3204892b09813c4ac7bb4b12b0a61344ac5b74912b1f95384ac5e54a12b1f03304ac8094812b0a153f8ac30d4be2b35770b565bc5618024f158bd69dc562e2257158e7299c5615ca471585409ec562b025b15853087652d62b17ff258ac2954e62b5de5298ac30fcc62b0a3f218ac5f9cfa2b1ed72e8ac5fdcda2b1d6f268ac587cea2b1e5f2a8ac577cca2b1ddf228ac26dcf22b0c552c8ac2e84d22b16dd248ac5eb4e22b17ff288ad2bc4c22b7199208ac763cfc2b58152f0ac304cdc2b63f9270ad9fe4ec2b14cf2b0ac5384cc2b1ce1230ac2b84f42b58052d0ac5f4cd42b1eb3250ac2144e42b0be1290ad7054c42b1e1d210ac5c54f82b17fd0e9a5705618026c158bd6930562cfa741585ac950563ed26415842e91056148278158f8a85652b02b0c01340ac5eb4902b0ba3380ac2954a02b0813300ac2cb4802b16ad3ff2c7f34bfcb43e537f2c78749fcb1fe53bf2c5654afcb0b1533f2c7c548fcb41513df2c56d4b7cb0a4135f2c538497cb174139f2c7d04a7cb16f531f2c567416b143e58b8a9f79617fa0934aef2c5eb4dbcb0ba326f2c9c44ebcb78e52af2c320ccbcb1e8322f2c260cf3cb0c172cf2c775cd3cb080f24f2c7dbce3cb151f28f2c757cc3cb0bdf20f2c5bb4fdcb1f632f72c76dcddcb1ea32772c24fcedcb0ba12b72c5b74cdcb0c012372c2eb4f5cb0a552d72c7c0cd5cb08832572c77f4e5cb3e212972c25f4c5cb09992172dd8a4f9cb09dd2e72c2f74d9cb0a412672c53b4e9cb15c12a72c26acc9cb5d992272c5f4c773978e585d196396458268e58f8192396d83270e584fe8204aa1cb15f13072c5f1481cb17ad3fb2c2e8cbecb17ff37b2d2a949ecb1fed3bb2c2074aecb0b3d33b2c2af48ecb16bd3db2c26f4b6cb15e735b2c735c96cb16d739b2c57dca6cb081f31b2c317c86cb1ddf3eb2c2bb4bacb5c6536b2c7dec9acb14fb3ab2c206caacb1e1b32b2c2d6c8acb0a873cb2c5d1cb2cb1dad34b2c56b492cb271138b2c540ca2cb1ccd30b2c5cb482cb17a53f32c3194bccb15393732c74e49ccb1d3d3b32c3124accb08cf3332c877c8ccb158f3d32c20fcb4cb1dcd3532c7adc94cb16e13932c7fe4a4cb170d3132c7a7c84cb1d293e32c2e84a6895c658af89b1962f8a4c658b6e9d1962a0654658ea399196168e44658ba39e1963e8e5865840d9a196143648658f0d9c1962a3650658ff59819610b6406585ad9fe962a765fa585bd9be9612b64fa58b439de963b5a57a58ad699e96399a47a58a969ee962e5a5ba586249ae962e924ba585a49ce963a9253a58ee698e963d3e43a5b4d29f69619425da599a09b6963d6e4da58e949d6963a1a55a58bfc99696a68a45a58b709e6962b1e59a58e9c85562d34b0c0124d2c5f14e34b1f9528d2c5e54c34b3c6f20d2c7b94fd4b1ec12f52c7c54dd4b1d592752c563ced4b16e12b52cacfccd4b6aa52352c7adcf54b1d292d52c2e8418a16aa5adb887bc2954b0c013952c5eb4a54b54a53152c7394854b0ae53e52c595cb94b0b1f3652c9a44994b589930905d2963f8e0812aa52c2e8cc94b17ff2252d7fa4f14b1f632c52c304cd14b7e252452c3284e14b6f252852c275cc14b1ff72052c9bb4fe4b2d412f92d62649de16f25ae9293c969a4a7725a59295c968e4a6725ac4c8e1028e4b0c013d92c57c4b64b15513592c7544c2494b2584ad9cc962ab653258f0d98c962a36432593409f49639f61794ae92d9494da4b22c12692ca4b4ea4b0c652a92c2e84dbe165258600914962be2792584c3964964dda6925840d924962aa271258ea8944962cb661258e789049617421d16bf12c2004bc4b17c53712c2eb49c4b17ff3b12db464ac4b4dc53312c5d948c4b08e53d12c295cb44b17773512c587c944b26ed3912cb504a44b22473112d6264844b22c13e12db064b84b4af13612c5e94984b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45cd8f8c9e7362e3a59cd8a769a7362bba49cd8b2e9c73613b251cd929f987362e0a41cd8fe29fb36ad9a0b08af66c5c7416d16ecd85d693b362bd276cd848c9fd32ad9b17c53366c2eb48d9b1da33d66c7c64b59b0c693566c29a4959b2d1d3966c5974a59b09d93166c5b64859b16253e66c7314b99b0b993666c2d8c999b1ecd3a66c2b54a99b15133266c2524899b16750bf25e336100258cd84f49a336123248cd85809c33614b250cd8468983363a8240cd85aa82522fe9b14ed2fa6c2ef414b16f4d84f893d362f8a774d85d695d363efa674d84ec91d362bd27b4d848c96d3629da6b4d85de92d3614b2734d8bc294d363a4a634d858490d363c5a7d4d8fea9753614a66d4d8efa857229a9b0bbd0a765d5362be2554d97509953666822214a2a6c5f14f29b0bad2ca6c768cd29b1cd924a6c7b64e29b1d5d28a6c7df4c29b14ed20a6c2d8cfc9b0b1d2f26c5474dc9b0ad52726c584cec9b091305525593613e2664d8be29193615c27a4daecc9693616126a4d84f492936298a1cd8b926c5c3ca49b0a973126c96242c6d424d84009f1362b425c4d8b5082c02d89b1e652626c31945259744d85d19513614aa644d8f89825f2889b15f13c26c2954b09b17113426c2d2413c1484d84349c1362d321f98a826c53143db1604d8f81901363bb27f8d8ea397e3610360b3ab7c6c7d4c44cd4f8d8be29de362daa578d8f1c9c632cf1b15f123c6c7decf71b798d265256e36fb1a15f0b5c6c5eb4971b0ba339c6c7ff4a71b17fd286a58e3614fa438d863e96352fb1b1d872ec6c9bb4db1b1e1b26c6c5ca4eb1b08a91913556362be2658d8ea391636448e798d840d966362e52698d84549263616b60c48b8c6c57c4a31b17c530c6c5eb4831b0ba33f46c5ffcbd1b4e0d3746c79349d1b174d3b46c7d34ad1b14e73346c755c8d1b17573d46c73dcb51b16f73546c7ebc951b15ef3946c2fbca51b0a5f3146c597c851b095f3e46c2d7cb91b175f3646c538c991b16ad3a46c221ca91b0c873246c2a1c891b16873c46c206cb11b0a1b3446c786c911b151b3846c7faca11b09873046c791c811b14fb3f86c7d1cbe1b22c13786d2bc49e1b0ca13b86ccd04ae1b0cb73386c5fe48e1b4d0d3d86c220cb61b1f033586c56f4961b157d3986c77f4a61b16fd3186c2d3c861b1e1d3e86c2474ba1b0c7d3686d56d42d1d4d0d852a9d4362a72550d8e9c99436169e450d8b479e4366bbe590d8b709a436b8f2490d8f599c4362fa6510d8f85984361356410d8fb59f836d3ea5e0d848e9b83612fa2dcea706c57c4ec1b17c52b06c2eb4cc1b0ba32306c5ffcf41b47d52d06c7414d41b0c852506c2a14e41b16852906c7a14c41b0a672106c2e5cf81b1f972e06c25dcd81b1d772606c56bce81b1daf2a06c21bcc81b096f2206c55bcf01b0b6f2c06c23bcd01b14ef2406c3224e01b1e892806c738cc01b56f52006c7994ffeb0c652ffac54e4dfeb1d3927fac593cefeb170f2bfadb504cfeb16e123fac74dcf7eb1d292dfac2e84d7eb17f925facd77ce7eb0c5129fac7accc7eb09b321fac5f4cfbeb08332efac7c2cdbeb16cb26fac26acebeb1f6b2afac772ccbeb085522fada7d4f3eb0b1d2cfac2ef411a969f58be2927d6175a71f58ed1947d629da61f58b2e907d62bd27ef5b2da97bd63e326ef58bde93bd6173276f5aa7482d8aadeb16dd237a59bd6399a14d4a37ac3004f5eb17c52d7ac5eb4d5eb0a55257ac5c44e5eb4d35297ac55f4c5eb1dfd217ac5bf4f9eb164f2e7ad5f54d9eb0a71267ac74a4e9eb0ba12a7ac5fe4c9eb35df227ad15d4f1eb1e1d2c7ac261cd1eb1587247ac5e1ce1eb081b287ac286cc1eb0b1b207ac2a6cfeeb1ddb2fbac24ecdeeb1f7b27bac591ceeeb1d472bbac5eecceeb1d1b23bac220cf6eb097d2dbadd8a4d6eb0a4125bac2784e6eb3bbb29bac7c54c6eb165921bac5e54faeb1fa92ebac7884daeb092126bac7c64eaeb1ee92abac24bccaeb0c050fbc515d6100279758600965d62f5a6975852a925d62e227175848e945d6db6a61758441905d63a8e7e7585a3979d62e8e6e75840d939d6143676758f0d959d63fd6667584cd919d615f67a758afd969d62d366a758bcd929d62a7672758add949d629f66275862a909d6d76a7c758ae0971d62e026c758f8a931d6bb32747584f0951d62b2a64758628911d62ab278758f72961d63fca68758bce921d610ba70758f59941d6136660758b87901d63c627fb58bd797ed610f26fb58be993ed6106677b58ae795ed617a667b5859991ed610d27bb58f6896ed63a820b00b5dac3004976b171139dac2904a76b0b1131dac3054876b22b73edac5654bb6b0c352e5a5b6d62b7a4db5863e9d6d62e1e55b58b70996d613e245b58be29e6d6175a59b59aef9a6d6b8f249b58f599c6d6136651b58be9986d6106641b58ab99fad62d965eb584d59bad62a164eb58ba59dad63b9656b5842a99ad629da46b58a6a9ead611aa5ab58af49aad64a7e4ab585849cad62a5252b58bc298ad62d9a42b5852c9f2d664ba17e4ae5ac3004d96b0a55265ac751ce96b0b472a5ac5d1cc96b1f47225ac206cf16b0a1b2c5ac786cd16b151b245ac7face16b0807285ac261cc16b153b205ac781cfe6b1d072f9ac53ecde6b1687279ac2904ee6b15b52b9ad2bc4ce6b16ad239add8a4f66b0c152d9ac3284d66b1741259ac7f34e66b170f299acd77cc66b16f5219ac5b84fa6b5c792e9ac7d0cda6b2afd0577534d6100275358600954d62f8a653585d6914d62f5a79358f81964d6939269358ea3924d6168e71358ba3944d63e2a61358b8a904d610367e35850d978d63c366e358ff5938d6130e76358a9d958d62b7666358a7d918d614827a358f0e968d695e26a358b20928d6ec527235848e948d61942623599a0908d62e827c358b87970d63a6e6c358b70930d63a5274358628950d63d6664358ad9910d62fa678358519960d617a6683584d5920d63fe670358580940d629da603584ee900d62fd27fd5857797f56427e6fd58ae793f561186) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c41356ec2c2495bb0c69396ec5e14f9b152dd8fac87c62c5bb0ba3216ec5414f9bb09a32e6ec568cd9bb381d266ec786ce9bb1f5b2a6ec5b6cc9bb0947226ec5d1cf1bb0c272c6ed4374d1bb0813246eddd74e1bb1d131ce7543762f5a60dd85d19037614aa7f5d8bb197d7613fa6f5d8a8193d762b3a097cbbaec57c4aebb17ad33aec2e8c8ebb08133daede574b6bb1d4335aec5c4c96bb0b1339aec2d0ca6bb0c4931aec787486bb09873eaec5e1cbabb081b36aec2c6c9abb1d7b3aaec7decaabb1d1b32aecf85c8abb33410fca5e5762f5a595d85d19a5761026495d8ea19c5763c3a515d8ac3985767912415d850d9f97617625e5d8bd89b9762d8e1722a72ec5f14ecbb0ba32b2ec7ffcccbb1ef9232ec7fe4f4bb09f92d2ec77e4d4bb381d252ec277ce4bb172f292ec7f3cc4bb1e1b212ec268cf8bb15a32e2ec309cd8bb0923262ec5d0c1025745d84e395176178e645d840d911762a36785d8ff596176130e685d8e7d9217666824af0b82ec27c4a0bb15f1302ec5f1480bb0bad3fcec768cbf3b17ff37cec7ffc9f3b6b1d3bced6c74af3b1ef933cec5fe48f3b1f253dcec2094b73b1e2535cec7fe4973b09f939cec5c64a73b151931cec7464873b0c513ecec7accbb3b09b336cec5f4c9b3b08333acec55ccab3b1f0b32cec26ac8b3b1f6b3ccec27acb33b150b34cec2964933b1f9938cec5cf4a33b15bd30cec5ef4833b0bbd3f4ec3264bd3b14ed374ec57749d3b165d3b4ec7974ad3b796d334ec27648d3b253f3d4ec2f84b53b1611354ed62b4953b0b63394ec294ca53b082d314ed73b4853b1cdf3e4ec2b7cb93b1edf364ec7b9c993b1f573a4ec235ca93b09f7324ec29bc893b1fef3c4ec7e7cb13b0ab7344ec277c913b172f384ec2c24a13b0ab5304ec274c813b0a493f8edec74be3b381d378ec786c9e3b1f5b3b8ec276cae3b0c49338ec27148e3b0bb10b145ec763cca726cad8ed1874cfd96b1d840092c7613e2731d8be294c76175a631d8ed190c7612c27d1d8ab0974763ac26d1d8484934762a12751d84f3954763f22651d8f59914761366791d8be9964761066691d8f85924761356711d8fb5944762a16611d8ee590476c9d27e1d8bde97876177a6e1d85b19387629da761d8e62958762cba661d8af4827628c3b08013d0ec27c4b43b0bad350ec5ffc943b1fff390ec5944a43b1e51310ec5c9c843b1f573e0ec535cb83b1ed7360ec774c983b581d3a0ec7e84a83b17dd320ec5774883b0c513c0ed99a429d9581d8f5a9a076197e481da80e93e32e03b0ba10f3854076175a601d848690076109a7fed862697fb63fae6fed8a8b93fb617ba77ed84ee95fb6b3621570b3f6c2eb48fdb1da33df6d2cb4b7db0ca135f6c7e8497db0ba139f6d0934a7db0b1931f6c2f4c87db0c333ef6c24ccbbdb17d336f6c28cc9bdb15333af6c7accabdb08f332f6c242c8bdb15cb3cf6c2dccb3db1ecb34f6c53ac93db17ab38f6c7e44a3db0be130f6c304483db16113f76d3bb4bddb173d3776c32f410b14eed85d69dbb6d5da56ed85de99bb6163a46ed85ee9ebb611aa5aedac5682152d5db0bad2576c53b4e5db09dd2976d62b4c5db08552176de5b4f9db576d2e76c32d4d9db0cbf2676d93b4e9db6ead2a76c32a4b1d964ed8bff913b63ba678ed8ae9858fab1db17ff3476d06b491db318f3876c2694a1db17a53076c319481db292d3fb6dc634bedb0c0137b6c57c49edb1d813bb6c5a24da81576d84f899db62f8a476d8ed19edb62ffe5b6d8fff9adb615be4b6d86379cdb613be536d858498db613a6436d85249f5b62f0a5d6d852c9b5b63f324d6d8ade9d5b62f7a556d844c995b6c2da456d8b4982d8af2db1fff2cb6dc5b4d2db0ab724b6c593413bd716d8626945b6109a0bb6b0b6c5ffc82db446d3f36c7e94bcdb0a653736c79949cdb726d3b36c5ca4acdb0ca93336c229c8cdb1d173d36c74dcb4db09b73536c32dc94db16b521ca5c9b62be2526d8bff989b63ffe426d856f9f1b63dce5c6d846b9b1b614de4c6d8fcf9d1b6156e546d8594991b6156a2894a236c2e8cf0db17ff2c36c7ffcd0db69ad2436c737ce0db0adf2836c7b7cc0db1ee72036c235cff5b09f72fd6c29bcdf5b1fef27d6c7e7cef5b0ab72bd6c277ccf5b0ab523d6c5414f75b381d2dd6c786cd75b174725d6c309ce75b092729d6c220cc75b081321d6c5e94fb5b55ad2ed6c7d54db5b094926d6c7b94eb5b1f511b04556b63ffe65ad8e66916b62d9a79ad8549966b616860a9eb4d6c32d4935b17ff38d6c32fca35b6ead30d6d5ab4835b1fe73f56c2dbcbd5b095f23ea5bab6114e4ead8e9b9dab6196e47d4ab56c3004cd5b15f12356d3e34f55b1d812d56c2e04d55b17812556c2d84e55b08e12956c5e24c55b1f892156c2f9cf95b16172e56c7c04d95b16812656c5a24e95b3e5b2a56c2694c95b17a52256c3194da8178ad8ee38568ab15b17ff3456c7ffc915b1ce73856c2d5ca15b0af73056c21bc815b1def3f96c5e7cbe5b0c5f3796c797c9e5b1d5f3b96c22dcae5b1f5f3396c774c8e5b0ab53d96c32a4b65b0c4d3596c54144b114b2d84009ccb6175a532d8ed198cb618a2432d8f599f4b613665d2d8ad99b4b62fa64d2d84199d4b61466552d85e9994b62ae6452d85799e4b63e16592d8b659a4b62f96492d84d59c4b63ed6512d84f5984b629e6412d8a859f8b62e965e2d8ee59b8b63dd64e2d8ff99d8b6a45a562d8ff0998b61602462d86349e8b63e325a2d8af49a8b63eb24a2d842c9c8b62e7a4d4ca916c27c4c45b0bad2116c768cf85b482d2e16d3f34d85b094d2616c2d34e85b14d52a16c2ef4c85b14ed2216c5974f05b15e92c16c7c64d05b0b990b6c520b62f8a702d85d6940b63b46602d8b9e900b63e7a7fcd865e97f363db26fcd8fe2831629f9b09f13be6c5f14af9b0bad33e6c768c8f9b4dcd3de6c57a4b79b6ecd35e6c53b4979b0b0539e6c7f14a79b1f8531e6c2ef4879b0b1d3ee6c2d8cbb9b08d536e6dbd3410a94dcd84f89d7362f8a55cd85d6997363b46) (ReplayFast.packedGroup 6 0x58c3bc729a30e18ca15a2a461c5734e1870ba32861cd5dcc18708132061c5ca4fe87172d316057d0e110e6f43864393d0e10367743850d95d0e100e67438f038bd628e87081b04dd5ed0e18025b438bd69ad0e39ca4b4385729cd0e16ce534385f798d0ecf1a1594a1a1c57c4fa870ba32ea1c3214da87168526a1c573cea870aef2aa1c5ebcca87090522a1c330cf28717b92ca1c568cd28715bb24a1c286c2b8d71438b029450e120a1eceb0a1c3004828715f13f21c5544bc8717513721c255c9c8709973b21c330cac8715a33321c2bd48c8715c73d21c286c3c0d5a438af89a90e2f5a4a43aac69c90eb71a52438f0e9890e988642438f329f10e2e525c43bc729b10e7cee0c48a621c57c4e8871dad2a21c221cc88723cb2221c206cf08709a52c21c2d6cd0871edb2421cabe41891704384009410e13e260438be29010e175a7f838ed197e0efd066f838be993e0e3d667783863995e0e17e66783848591e0e16967b838ae596e0e3b226b8385b892e0e3fc273838b2494e0e11a263838e6890e0e16027d838bf29760e3fa66d8386199360e1266758384199560e146665838a999160e111679838f659660e29d669838bd59260e10aa71838a769460edd9a61838e6a9060e2cba5ef4bf41c2004bd0717c53741c2eb49d071da33b41c2f4cad071f0b3341c5b2c8d0709ab3d41c7dacb50708553541d5cf4950714ed3941c5974a50715e93141d5c0c85070b013e41c7f84b9071d913641c2764990709b33a41c56cca90716253241c7314890708333c41c28ccb1070b633441c772c9107156b3841c7baca10716733041c7fcc810717bd3f81c7b34be0715133781c2dc49e07213f3b81dbef439a95703863499c0e11a24703ab309ec0e6e6a0b70ad81c5f14d6070bad2581c5ffce6071fff2981c537cc6071cdf2181c2b7cfa071edf2e81c5b9cda071ee72681c7d5cea0708d72a81c27dcca070c6f2281c29bcf2071fef2c81c5e7cd2071f9f2481d44f4e2070ba12881c5fe4c207673d2081d5cf4fc0709df2f01c274cdc076c032701c53b4ec075cfd2b01c2574cc0715e92301c2434f407178d2d01d9df4d4070a9f2501c5e14e4071cd12901c5b34c4070b712101c2524f8070a732e01c20cc29e56c0385d69300e14d2740385de9500e163a6403b4fe9100e800678038be99600e3d66680385f99200e121670038ec89400e3e3260038fac82162800708013ffec27c4bffb17c537fec7ffc9ffb0bd33bfec55ccaffb16cb33fec2c248ffb08553dfec3044b7fb1d9135fec26cc97fb15b339fec20cca7fb0a3331fec2ccc87fb150b3efec772cbbfb0cab36fec7fcc9bfb0a593afec7354abfb1f1932fec7e148bfb09cd3cfec27a4b3fb671105805a7f6100249fd84f89c7f62f8a51fd8bc2987f614b241fd84859fbf62a165efd8e859bbf62e164efd8be99dbf6106656fd851999bf62a6646fd85e99ebf62d965afd84d99abf62e664afd85e59cbf610aa52fd8ec898bf639aa42fd8ff09f3f62c925bb4ae7ec5f14d9fb0bad267ec7ffce9fb14ed2a7ec2974c9fb095d227ec5974f1fb15e92c7ed9df4d1fb1785247ed79f4e1fb1605287ec2414c1fb172f207ec7f3cfefb08692fbec84fcdefb68bd27bec2fcceefb1fe12bbec7cc49eb1677d84f891df6bafa7b7d863496df6acc26b7d85f992df63fe6737d8be994df61466637d8ab990df62b667d7d996682c22bafb080136bec27c49afb597d3abec5f4caafb1eb332bec76448afb1fe13cbec30447201597d84f89a5f617a6497d8f999c5f62ae6517d9e20985f61612417d8ff09f9f63a620a20af3ec5f14dcfb1da3273ec5e14ecfb4fbd2b3ec7f84ccfb1d91233ec7accf4fb09b32d3ec56ccd4fb17d3253ec20cce4fb0a33293ec7c2cc4fb16cb213ec7dacf8fb14f32e3ec772cd8fb156b263ec7bace8fb1ff32a3ec2764c8fb16d9223ec2154f0fb1f192c3ec84fcd0fb1625243ec7314e0fb0b99283ec2d8cc0fb1ecd203ec544cff7b1cd52fdec2524df7b167504a153ef6100277bd8ed195ef6174667bd8fff91ef6d17a7bbd8fd496ef610d26bbd863492ef63f9e73bd858094ef617a663bd861990ef62fa67dbd8519976f611e66dbd85a5936f62b9675bd8f65956f629d665bd842a916f6b97a79bdaf5e966f6102669bd8b49926f616c671bd8bde946f63d9a61bd8e6a906f612927ebd8e6885f92bd7b17ad375ec5d0c9d7b1e453b5ec568cad7b09c7335ec571c8d7b081b3d5ec286cb57b0987355ec56ec957b1e27395ec7874a57b0c79315ec21f4857b1f513e5ed56b412915cbd8bd69b2f63f8e4cbd86139d2f6103654bd8f0d992f6138e44bd8ec39e2f62b4658bd846187872d17b5661245ec2fcce17b17f3285ec5f4cc17b0833205ec2f4cfe7b14f32f9ec542cde7b3c41279ec2964ee7b08d11d5a55cf652a20bacb39ec27c48e7b17c53d9ec26acb67b1dab359ec5eac967b17d3399ec28cca67b1533319ec74cc867b1eb33e9ec23ccba7b0bf3369ec242c9a7b0b733a9ec24ccaa7b1d91329ec7f848a7b0c113c9ecf104b27b0b09349ec31a4927b1785389ede334acc1513d85d1984f63ffe413d855b9f8f6f47a5e3dbbee9b8f62cca4e3d8ab29d8f639a6563d8b69998f6703a463da5b08204af47b09f12d1ec2eb4d47b1fff251ede5b4e47b1f8d291ec2f74c47b09dd211ec2a7cf87b14ed2e1ec26acd87b1dab261ec5eace87b17d32a1ec28ccc87b1533221ec74ccf07b1eb32c1ec2dccd07b0933241ed0934e07b1d91281ec7f84c07b0c11201ecf104ffbb0b092feec31a4dfbb1de527eec57443a8177dd8af895f76e8ba67ddbeee91f763cca7bdd8f9496f7616526bdd862492f7616b673dd8fad94f76103663dd8f0d90f763a8e3dbabeeec27c4bbbb17c536eec2eb49bbb1fff3aeed3974abbb62dd32eec277c8bbb0bdd3ceec2774b3bb14ed34eec26ac93bb1dab38eec5eaca3bb17d330eec28cc83bb15333f6ec7accbdbb0bf3376ec242c9dbb0b733b6ec24ccadbb424d336ec76448dbb1fe13d6ec3044b5bb)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d5384f89754e175a6d538ed19354e14b2755384859554e2e1665538be99154e2a6679538b659654e179669538e6a9254e11ca715385a69454e117a0854b0a9c57c482a70ba33f29d994cbca70bcd3729c75249ca708133b29c31e4aca747430fe35994e2be2465386249e94e16b65a53840d9a94e17364a5384dd9c94e3c620c78a929c271cc4a715c72129c206cf8a70a1b2e29c2d6cd8a715fb2629c7f1ce8a71f872a29c789cedc564538af89114e2f8a785385d19614e3ff268538efc9214e2ff2705385db9414e126e60538ad19014eb97a7f9384e397e4e10266f93840d93e4e179a498cbbc9c3004af2715f133c9c5eb48f270ba33dc9c540cb7271f0335c9c56f497271f1339c9c30e4a72709a531c9c5e94872715393ec9c74e4bb27081336c9c95bc9b271fc73ac9c209cab270c2732c9c29248b271d493cc9c206cb3270a1b34c9c786c932709bb38c9c591ca32709c730c9c316c8327083b3f49c5eecbd271ebb3749dd1349d2715a33b49c73b4ad2764e33349c76748d270c793d49c5654b52708b93549c5854952715213949c2904a5271fb13149c5864852716413e49c7de4b92744933649c7f5c99271e173a49c7e3ca927162f3249d428cfa2544938be29e24e3ff258938be29a24ea4264893a0499c24e2ece50938f939824e9a261fa6a049c5f14fe2755f12f89d1c4cde271d292789c5494ee2709912b89dc934ce2715173a8951c4ee6267b13be8996c4e2a2e6b138f2b92c4e86261596b989dc934a6270c8f3189c743c8627088d3cb45f44e2f8a5d138b709b44e2b0a7512a689c2234b825751384009544e2f8a651385d69144e10d27913852c9644e121669138a859244e2fa6711384199444e17a6611385399044e2fe67e138f8c9784e3d526e13a5099384e1602761396009584e5f8266138a979184e2dde7a1384949684e3d626a138f689c072942709e93909c77a4189d52138be29884e3d9e4213849b9f04e2e1a5c138e949e5a2d8270c012609c57c4e82717ad2a09c2e8cc8270a552209c5c44f02708872c09c321cd0274cc32409c206ce0270a1b2809c266cc0270b5b2009c7f6cffc716bb2ff1c2eecdfc70afb27f1c57ecefc70ac72bf1c7f1ccfc7152723f1c56ecf7c71f872df1c789cd7c70c5525f1de394e7c709a529f1c5e94c7c7153921f1ddb8cfbc715032ef1d098cdbc7162126f1c2c44ebc70bc92af1c2904cbc7172d22f1c7d04f3c717412cf1d05a4d3c70c7924f1c2c54e3c7171528f1c22e4c3c71e1d20f1c5864fdc71f792f71c21f4ddc70b232771c2d4c102576e3860095b8e2be266e38bd691b8e17467ae384fe96b8e2dfa6ae38f0192b8e102672e38f0e94b8ed0c662e385e690b8e18927ce38b969738ec9c66ce3862e9338e2d2a74e3860a9538e92121534b271c300489c717ad3c71c7d04c82958e385d19a38e96c648e384439c38e190e50e3840d9838e143640e38fe39fd8e3c4e5f63bc729bd8e2f4a4f638a9c9dd8e3a725763b5b199d8e13fa47638f019ed8e10265b63a46182a4ad6c763630a8152d8e3b5a73638ad694d8e165a48c2b1b1c300486c717ad3eb1c2954bac7088736b1c321c9ac75c633ab1c206caac70a1b32b1c57348ac708073cb1c781cb2c71e4734b1c25f492c776f138b1c7674a2c7152130b1c2c5482c70a413f31c56d4bcc717410b7a5b98e2be24e638bd69d98e17465663b60c9998e3c3a466384099e98e47965a638b139a98e3b5a4a63858d9c98e2e52526384549898e29b60c48a131c74d4f8c717152c405718ee8c66c638b969318ec8c64168ba31ce104a8c74f193231c2c5488c716952fa15e18e52da1536ac31ca5b4116d686385d19218e2a06706385499c392a0c71dab2b9e5818e180240638bd69fe8e17465fa38b889be8e81464fa3b1619de8e3cca57a384d299e8e2f4a47a386329ee8e2a725ba38e9c9ae8e3b5a4ba384439ce8e190e53a3854398e8e103643a3850d9f68e3c365da3842d9b68e2d764da385639d68e3f8e55a3856d9968e3c8e45a3864d9e68ea1ba59a384099a68e3a2649a38a819c68e2dfa51a38f0e9868e2d8641a38bce9fa8e11725ea394b69ba8e70824ea38aca9da8e3e2a56a3853099a8e2c6a46a3858a9ea8e16825aa38ba09aa8e3a464aa38fa49ca8ebf9252a384389690ac54709f12151c5f14f9472afd2e51dd28cd9470b092651c24a4659974a38ab99528e16e664a38be99128e146678a385f99628e121668a38ed59228edd9a213eb851cd77cb8f150a38efc85f12c14717d30f595028ede467f2384fe97c8ed89a1f02b791d2c8c17454f2386009dc8e2f5a572385d199c8edf864723a1e19ec8e2b525b2385d49ac8e92464b23a6919cc8e525a53238ed698c8e18ca432384439f48e11065d23840d9b48e3a2674a4a691c57c4ea470ba32a91c7994ca4717292291c22a4f24708832c91c3124d2471d1310bb5248e2be27123b6e19448e2f8a612385d19048e110e7e2386439788e150e6e23840d9388e143676238f0d9588e3f8e66238a9d9188e3b8e7a2384099688e2b466a2386329288e174a72238a829488e2c0a622384829088e3e067c2384419708e71326c23851b9308e2cee7423853b9508e3bfa64238ade9108e3f6e78238ac29608e10d268238f1c9208e17427023863b9408e2dc26023852c9008e3dd27fc38a8597f0e62b2213eb7e1c27f49f870b2d3be1c7c0caf8716ad33e1c31948f871d393de1c321cb7870a8735e1c286c97871e1b39e1c791ca7871dc731e1d43742b4543c38af89f70e9d865dc3ace19b70e3b5a4dc385329d70e2e5255c384549970e2b4645c386249e70e702209c6ace1c2e8cd387088724e1c2a1ce387081b28e1c786cc3871fc720e1c771cfd8708132f61c568cdd870c65360c53b0e2f5a76c385d195b0ec58666c38f3291b0e3b5a7ac3844396b0e10366ac38fe392b0e102672c38e8994b0e3a8625ceb161c5eb485871f033e61c220cb9876c193661c5674b1a94cc384439d30e150e54c3840d9930e3c3644c38fe39e30e3b8e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f150e9a5b12e13e24c4b8f599d12e2fa6544b8ab99912e15e6444b85849e12e1822584b8b9885722d0975f8b2425c7adce0970a051e615412e2be2604b8b789012e3de27f8b85d889402bf170ba137c5c57c49f17172d3bc5c3124af170a492dd959e2e3e6a478b8b0882142f71715f12dc5c7b14d71717d925c5da62ce7170c2929c5c7be4c7170c0521c5c5814fb170a052ec5c3124db17082f26c5c20fceb171eb72ac5c7734cb170ba122c5c7a7cf317553326995662eb91615f0b4c5c57c4931723ad38c5c30a42b59518b851b9862e1952292ca0c5c74c43ae17e8b848a853b2bd17573d04ef5ba2e2f8a4e8b8ff99da2e558e568b851999a2e12526568a345c57c4f5170ba32d45c2514d51715452545c3124e51708132945c248cc51715fd2145c2d4cf9171fc922b45722e2e527c0ab645c7ffc99171eb50ff75d22e3ffe548b8fcf9922e2e9e448b8f479e22e13be588b8b979a22e3f9e488b8e9e9c22ee286508b8f629822e148a408ba7859fc2e3aca5f0b8ee39bc2e3c361e7aa785c2e8cee1709a32b85c568cce1709232385c548cf6175cbd262e56c2e13e26b0b8be292c2e17a6730b861994c2e2fa6630b851990c2e3d667d0b85b99742e16126d0b84949342e14220850ba85c2004aa1715733285c2dcc8a1717d33c85c28ccb2171eb33485c30cc921708513885c20441601510b84009842e13e2410b8be29f82e13565e0b8ed59b82e2f564e0b8be99d82e1466560b8a999982e3d66460b85b99e82e12665a0b85849a82e16024a0b84949c82e2fc20850a905c3174c41715c72105c286c3f0d7c0b845483122b8170c7d3605c78f411054c0b8af89d02e1746540b8ba69902e3e9a16aca205cfc541759780b84f89602e2f8a680b84d59202e3b56700b8be99402e1466600b8f599002e16e67ff3862897fce12526ff38a9482c229fe733e13b785dfce3e0657f3844199fce13fa47f38b7e9efce2b7a5bf3b37a9b98ad7e70c3d25f9c78f43c3973f3840094fce13e263f38be290fce17a67df38ab9977ce15e66df38605937ce3e1675f38b35957ce160265f38584917ce3fc279f38494967ce298a51f2b4f9c2eb493e71edd38f9c777429d951f38400987ce3b4641f38bff9fbce2dc25ef3aecc9bbce15324ef38e6c9dbce3db256f38ff499bce3f8246f3847e9ebce3f2615c8ad79c2144d5e72bad388452bcefee672f3863294bce458262f3b60c95d8285e755330eb85f3ce14fa0812ae79c590414816cf384f8933ce17e674f38ff9953ce2fa664f38519913ce2ae678f38605963ce3e1668f38ad9923ce161270f38608943ce3b2260f38e6c903ce2dc20a98bfb9de4ccbee717ad37b9c2e8c9ee722c13bb9d65ccaee762c333b9d3c8c8ee76d733db9c74e4b6e70b1335b9c56b496e70b2d39b9c204ca6e71fc731b9c206c86e716473eb9d69ccbae7744d16e75b5ce17464d73b1619d5ce9e4655738e9c995ce16264a72a2b9c76acf2e75d4129d9565ce2f5a697385d1925ce45827173b031945cec58661738589905ce3a727e73a539979ce2b5a6e73a5b1939ce165a76738409959ce3f8e6673840d919ce118e7a738f61969ce2b3a6a738bce9c84294e70ba33939c221ca4e70c873139c206c84e70a1b3e39c7f1cb8e71e473639d437410254c73a1269d1ce126654738a99991ce2f56573ca239c57c4f0e708872c39c2a1cd0e7081b2439c786ce0e70b5b2839c256cc0e70c492039c5bc4ff67172d2fd9c2f246d656fb384f893ece2f8a77b38ed195ece3d9a67b38f2491ece16c67bb38e6282a92b76709f135d9c5f1497674db339d9c24a4de6553b384f898ece2f8a43b385849f6ce125275b2aed9c5f14db676f8d0ed1536ceae7a75b38400956ce13e265b38be2916ce135679b38ad5966ce3b5669b38bd5926ce2fa671b38419946ce146661b38a99906ce3d667eb3844597ace16e66eb38b0593ace12665732bb59c27c4ad6717c53359c2eb48d671da33d59c5ffcb56708433559c5e0c956714ed3959c26aca56715ab3159c76ac856717d33e59c20ccb9670a333659c7acc99671e6b3a59c57aca9670b733259c53ac89671d913c59c73f4b1670b093459c2d8c916716c93859c7d4ca1670bc30529582ce13e240b38be29fcce12525f338a949bcce16124f3385b99dcce14665062ab99c2c24ce670c112399c5314f6671d912d99c7384d66716e12599c2c04e6670a992999c27a439b163338be290cce15c27d338ec2974ce2d9a6d338ee8825229a6717c53a99c74a4bb8955338639994ce2fa6453384d595cf2f2670c012c99c5f14d26717ad2499ca5b4e26722c12899ce104c2670ca12099d638cfc676c132f19c76b4dc6715ad2719c7334ec67082d2b19c2cb4cc67152d2319c5cb4f46777932d19c5bf4d4671dfd2519c20d4e4670c352919c7874c46715952119c2474f86764e32e19c7b94d8671d9d2619c3054e86708832a19c2904c8670c392219c2694f06717a52c19c74e4d0671e212419c2484e06764532819d494cc06715a32019d854cffa765d32fe9c286cdfa779d327e9d0f4cefa716cf2be9c7e3ccfa7162f23e9c2edcf7a70b9f2de9c5abcd7a71ed125e9c21a4e7a71d2929e9c7434c7a71ee9238150f4e2f8a7dd3ab699774e109e6dd3849b9374e3d9e75d38b869574e3a5269d2b2e9c57c48ba73a5f05d15e74e2f7659d38b638cab2d3a717c524e9c5d14e3a71ee928e9c32c4c3a7082320e9c75c4fda70b792f69cb09c18e56ed38be293b4e2f0a76d38e689880aada717c53369d434c8da7724d3d69c30dcb5a716b73569c7c9c95a70b373969c545ca5a758633169c7cdc85a778633e69c78dcb9a715b73669c5b8499a708693a69c5614a9a70a433269d8a8c89a715293c69c7744b1a715b93469c252491a71d8b3869c28cc39e550d38be29834e3a5240d3b1a99fd4e2dde5f5385d79bd4e2d3e4f538acf9dd4e113e57538fbb99d4e3cae47538bb39ed4e191e5b538aa79ad4e2dc24b538ac29cd4e2e1a5353b82198a8ac6a7088d2a8450d4e1002) (ReplayFast.packedGroup 6 0x7d9bbab59766e3a826d9b8e6a9366e3aea759b84229566e2d3a1fbcb2cdc27c48b370ae13ccdc5b84b3370c9134cdc2c2493370a993d4d5c66e2f5a519b8e9a9866e3fb2419b8e6e8b6cafd3709b32f4dda1acdd370833274dc53ccead5769b840095a6e13e2669b8e7091a6e15c23900bd4dc5f14b5370bad354dc5ffc953714c5394dc7b64a53715c9314dc73648537162d278d5f26e2f8a5c9b86399b26e11e64c9b85b89d26e3c4a756aaa4dc27c4c93717c5224dc2eb4f13717ff2c4dc7c44d1370c11244dc2c24e13716cd284ddd5acc13714d5204dc7d54fe3717852f8dc2114de37089d0fde53c6e3aba08fcbb8dc213439dd571b8be299c6e109a471b8b079ec6e2b1a5b1b85cf9ac6eb2364b1bbc8d9cc6eca36531b842898c6eb5e6431bb6f59f46e9fd65d1bba8d9b46e2fa64d1b8639977aaea3708012a8dd72a413e1651b8be29146e2ff2686abc8ddc86c1001591b84f89a46e2f8a491b8e709c46e2da2511b86289846e3d66411b84d99f86e2b665e1b8be99b86e10664e1b85199d86e2ae6561b8a799986e2ce6461b84b89e86e16e25a1b8b989a86e3c4a4a1bbab582c22e4370ae1290dc7344c4370c51210dc7accf83715b32e0dc5f4cd8370a33260dc2f4ce83716732a0dc2c04c83708b104b85106e13e2781b8be29606e1612681bb6f59206e2e62701b85169406e10a2601b8f599006ed0d67feb8be997fae104a6feb8579857229fd708013bf5c27c4afd7173133f5c77045df947eb8bff9efae109a163eadf5c5f4cd7d709ab220552fae2ffe73eb8fff94fae3c9663eb85f590fae29a63b1cbef5c257429d95deb8bfc875c2dbd7080126f5d6c2ce21575eb8e70957ae15c265eba8859102a8bd70afb3cf5c57ecd3d559eb8a8e82352d3d70c550e9a527ae13e271ebaff985f12a3d70bad30f5d454c3b4541eb8bd69fbae17465eeb8ff69bbae103a4eeb859e9dbae157a56eb8b5e99bae3d7a46eb84de9ebae17c65aeb8bf19abae2bce4aeb85f39cbae39ae52eb8b6b98bae2bee42eb8f379f3ae103e5ceb862f9b3ae2fbe4ceb85769d3ae13da54eb8471993ae2dc644eb93889e3ae692258eb8ea39a3ae168e48eb8ba39c3ae3e8e50eb840d983ae143640eb8f0d9fdae2a365f6b8ff59bdae10b64f6b85ad9ddae3fb6576b859d99dae18f6476b8afd9edae2d365b6b85ed9adae2a764b6b843d9cdae3a0e536b84ad98dae12f6436bacc59f5aea6565d6b84869b5aef5564d6bb995915aaead70ae12ab5c5b34cad71cd104a4515ae2f8a796b96c6965aed756696b8b52925aede56716ba3d5945ae189a616b8f5b905ae3a527e6b8ac6979ae3d3e6e6bbb35939aeb4d67daabb35c57c4acd70a553335c5c248cd70a293d35c7f3413595a6b8af89a9ae18924a6b85249c9aed0d6526b8ec8989ae17c2426b8e9a9f1ae166a5c6b8f8a9b1ae2c2a4c6b84169d1aef2d2546b8457991ae3d8a446b84679e1ae1822586b8ff096d02d0d708012435c27c4e0d71eb32835c56ccc0d717d32035c28ccff570bd32fd5c55ccdf57167327d5c2c24ef571d712bd5c2dc4cf571d312dd551eaef9567baba1d585f12b75716d105805aeae2f8a4bab8eb29ceaebb5653ab862698eae3d6e43ab84029f6ae109a083eaed5dd6acf9556dab8be9936ae135669f2bad5c57c4ab5717c532d5c74a48b57158d3cd5c7a7cb3574eab34d5c312493570a4938d5c5914a357094530d5c20bc8357158f3f55c7b44bd5716e13755dbf2c16e14eab8af89daae14aa56ab8b8499aae3f9a46ab8b96826b2f55717c52d55c7be4d5571ea52555c2e94e557732b2955dbcacc5571e392155d72acf9570c4d0f5b572ae2f8a6cab8e94932aee15674ab8457952ae180a64ab8b02912ae105e78ab841f962aeaa6668aba699922ae2b1a1e9eb855c57c4a157572b3055c312481570a493f95dbf2cbe570cb10eb85bcae29c24f2b8b709dcae2ab2158eab95c57c4ce570a552395c5c24f657172d2d95c26b4d657158d0fe652cae781a1d70b995c31349295532b8ed698cae2b5a432b84169f4aeba965d2b84579b4aec7964d2b8f7c9d4ae3d4a552b85d2994aed256452ba4a59e4ae2a0a592ba639820fad25715f12495c5f14e257522b2895c7adcc25715052095c7814fc57083f2f15c20bcdc571e392715c5cb4ec570c492b15c2924cc570b492315c5564f457602b2d15c563cd45708cf2515c5b84e45715853151548ae2f8a622b8e94908ae2e5a7c2b8af8970ae2f8a6c2b8624930ae1492742b85a4950ae3b9a642b8aac910ae3d3e782b8ac7960ae2c72682b8b70920aedf96702b8658940ae3a1a1d70b015c300480571dd93fe5c5f64bf970b210f0c5bf2e13e24fcb86399df2e2ce657cb8be999f2e146647cb8ab99ef2e2b665bcb85849af2e3b224bcb85f09cf2e182253cb8bec8233ac797080121e5c3004fb9709f12ee5c57c4db9717c526e5d4d2ceb9744cb2ae5c7adccb971d2922e5c57e4f397172d2ce5c3124d39723ad24e5c2924e3970b4928e5c5d24c3971dcd20e5c2f14fd9715592f65c7a7cdd97158f2765c58e4ed9716e12b65c32c4cd971d0d2365c75c4f5970c732d65c59ccd59717d32565c28cce5970bd32965c55ccc59715b32165c2c24f9971d912e65c2f84d99717e12665c2f64e9971d352a65c2c04c9971f212e795132e2be278cb852a9632eae9668cb8b849232e145270cb8fe49432e3f9a60cb8eb29032e15e27f4b8b1897d2e14626f4b8ea293d2e889a774b857482562ae970c0133a5c57c48e970c493da5c7524b6971ef135a5c2bc496971e2139a5c54b418e1534b8af898d2e1942434b85d09f52e642a1eb6aea5c5f14da977b8b26a5c233cea970a392aa5da12cca97083f22a5c5814f297714b2ca5c3284d297504b24a5c2e843d6d714b8af89452e2e5a614b86249052e475a7e4b85249792e16926e4b8ba49392e168a764b8aac9592e2b1e664b8b709192eb4967a4b9e6187adab49717c53525c74a494976c4b3925c7644a4970be13125c7f8484970c113e25d6d04b897))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a878bfc9c41ad50f0a552543c77f4e50f1f032943cf5f4c50f17d92143c2d1cf90f1f472e43d2724d90f0a352643c286ce90f151b2a43c741cc90f16872243c7f342d5978878be29621e3e6a6887bddd9221e124a708785929421e8bf660878b989021e116241babf83c5f14be0f73fb3783dcc1c9e0f1f353b83d6c1cae0f5ffb3383c7c5c8e0f0a573d83d1eec3d2d5b078be29ac1e174e4b07851c957eae60f17c52983d381cc60f16a72183c759cfa0f1de72e83c2e9cda0f1d3d2683c28e4ea0f71072a83c57e4ca0f0bf92283c219cf20f17a72c83d3c2cd20f09c72483ded543b8d7107af039441ee4b66107ac8d9041ef2367e07b43596bcabc0f08013703dad6c13e14e0786009d81e13e256078be29981ebff646078f8b9e81e14ae5a07856b9a81e11024a078f409c81e3d2e52078e9e9881eceaa4207a76a9f01e14725c078bfc9b01ebeaa4c07b92d9d01e2e62540784589901eed364407b2ad9e01e161258078ab99a01e16e648078be99c01e1466500786399801e1866400785b89ffee2da23420affdd662cdff70b5b27fdc206ceff71d472bfdc271ccff71d3d23fdc2e8cf7f71f032dfdc568cd7f709a325fdc594c9a4573fba1fd9f3eaa7f70c0131fdd39ec2be143fb8bd69f7ee3eb65dfbab7d9b7ee3c364dfb8f1e9d7ee187a61a0aafdc5a9ccbf71d673ddd517ee13e279fb8be2967ee184a69fb8492927ee164a71fb8eb8947ee18e661fb8539907ee2fa67efb841997bee2ae66efb857993bee29e676fbacdd9286aadf70b5b337dc7d6c8df714db3d7dc206cb5f71e1b357dc2c6c95f71d47397dc761ca5f71627317dc7c0c85f74bbb04415f3ee18025cfb8af89b3eee9f64cfba73d9662ae9f70c012a7dc5eb4c9f71711227dc2204f1f71e812c7dc74f4d1f71dfd247dd9d54e1f74ed5287dc7c0cc1f70a61207dc751cfef70b472fbdc5d1cdef71f9527bdc206ceef70a1b2bbdc786ccef7098723bdc2decf6f71dc72dbdded14d6f7179d0ad152dee16b6737b8fad94dee29b6637b840d90dee3c367d7b858d975ee3a8e6d7b8ec3935ee2c4e7c7ababdc27c4aaf717c532bdc78e48af717f93cbdc75c4b2f70c7334bdc59cc92f717d338bdc28cca2f7157330bdc56cc82f70c513f3dc2144bcf70ae1373dc284416114e7b8bb09d9ee3ec2567b8efe999ee7afa17d8a33dc2d6cf4f71f5b2d3dc536cd4f7081b253dc786ce4f70b1b293dc751cc4f71d87213dc589cf1c97c7b8bd6971ee17466c7bae05931ee3c3a747b8e9e951ee3e06647b8441911ee15fa7cf2bc3dc5b84b0f77fbb343dc75c490f71673383dc28cca0f715b3303dc314480f71f35392d5feee10025fbb84f89beee2f8a4fbb8b989deee116257bba0dd99eee2f0a635aa3ddc28e4f777591b2ddddd42cd777791b220d52eee2f5a73bb85d194eee2bfa63bb8f7e90eeec8320812beddc5f14bb771e39265d5b6ee16124dbb8b669d6ee2ba20948aaddc5cb4cb771d11059a516ee109a1f1ebcddc2134127d59bb85089a6ee145a15c8a4ddc2134e377158d05cf546ee39de61bb8ec682eba837708013f5dc27c4bd7772bb375dc2c049d7709a13b5dc5b44ad770b71335dc31cc8d770a733d5dc5f4cb5770833355dc55cc957714f3250d5caee13e252bb85e998aee186642bb8be99f2ee14665cbb84799b2ee16e64a1aa65dc5f14e977796d2a5dc74a4c97747eb225dddc6cf177084d2c5dc237cd1770aef245dc20dce1770917285dc24fcc1771fd7205dc583cfe771fdf2f9dc7c7cde771e3f279dc5634ee770b9f2b9dc2e84ce770801239dc27c4f6770bad2d9dd5c6cd6771f35259dd7d6ce67762db299dd4b6cc677725b219dc75c4fa7716cf2e9dc31ccda770a73269dc59ccea771e732a9dc77f4ca7717d3229dc20ccf2770a332c9dc78ccd2773d7d249dc2f4ce2771f33289dc55ccc2770af3209dc2a2cfc770b8b2f1dc26acdc770b33271dc53ccec7709f32b1dc58accc7715b3231dc202cf47753db2d1dc7384d4770ae1251dc5b84e4770955291dc7554c4770c91211dc2c04f8770b092e1dc7e3cd87747db261dc5abce8771ec52a1dd5f6cc87714ed221dd3f6cf077162f2c1dc2914d0770c05241dc7594e0770a7b281dc25ecc077081b201dc546cffb709872fedc7f1cdfb71f473c7253f6e3da277db8b21875d2afb7151533edc5fa4144147db8be29ef6e3e8a5bdb8ef49af6e2b924bdb85bc9cf6e2bea0a20a9edc3004c7b709f121edc7644fbb70be12eedddb6cdbb70b0926eddd46cebb716c92aedc5904cbb71de522edc5b44f3b70a412cedc7504d3b76edb24edc5abce3b70bad28edc59a4c3b7096920edc5ce4fdb714ed2f6dc588c2af16edb8f6293b6e18321fd8bb6dc2004adb70bad336dc5b348db7655b3d6ddbb4cb5b76333356dc280495b70bc1396dd7b343e3152db8bfc85f12c5b709f1216dc5f14f9b717312e6dc22c4d9b7769b266dd936ce9b70b092a6dc5fe4cab564db84009136e2f8a78db8ab99636e16e668db8be99236e146670db86399436e186660db85809036e2da27f5b8bfc82dc2beb71feb37adc586c9eb71d1b3badc206caeb71e1b33adc2c6c8eb71d473dadc309cb6b717873c725ad6e2e624b5b84589cd6eed36535bb2ad98d6e1612435b8ab99f56e16e65d5b8be99b56e14664d5b86399d56e1866555badd582dc2cab7080122adc5f14f2b70bad2cadc5ffcd2b716cd24adc7344e2b77c9b28addbb4cc2b70b7120adc5f4cfcb70a732f2dc2f4cdcb716cb272dc20ccecb70b012b2dd47acccb70b33232dc53ccf4b71dcb2d2dc58acd4b70a6b252dc7794fb35725b84009496e13e2625b8be29096e175a7c5b8bff9716e3ae26c5b86399316e14e6745b8b399516e2fa6645b84199116e1466785b85e99616e2ae6685b85799216e1816705b8f859416e2d96605b8b359016e16667f9b8a7997e6e3b966f9b8b1593e6e14d6779b8ad995e6ea3d6679bb2cd91e6e3b227b9b8ff096e6e18226b9b858092e6e1612739b8ef294e6e2da2639b8b6690e6edda6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b1784bd9ac5e10364b178a8d9cc5e130e53178fe398c5e3e8e4317916098beafa2f0bad2e8bc7accda2f09b3268bc5f4cea2f08332a8bc26acca2f2c01228bc2cccf22f14ed2c8bc7384d22f16d1248bc5c743a81711786289445e10a261178e709045e10222c00bf0bc5cc416115e17a0bd827c2dc2f0c51270bc2144ec2f0ae12b0bc28445801661785e99185eeec21d70bd0bc3004b42f17ad350bc2d94942f1ce5390bc2b94a42f1567310bc595c842f1def3e0bc2fbcb82f5417360bc2434982f16b53edd5d05eebd66726aa0bc2e8cc82f6c8b220bc74f4f02f15952c0bc7decd02f14fb240bc206ce02f1e1b280bc7f1cc02f0a87200bc5d1cffcf25c12ff3c56b4dfcf1dad27f3c220cefcf1f2d1dde55f9e2e6a67e78e9e9ed0a8fcf0ae13df3c5344b7cf094935f3c53cc97cf083339f3c26cca7cf0a7331f3c2e4487cf1e713ef3c2f84bbcf15310b145b79e2d6a4de7aac68220aebcf0ba32af3c271ccbcf1dc722f3c206cf3cf1e1b2cf3c7f1cd3cf1e7b19c85279e2b4a71e78fd29479e14ca61e784549079ecdce7ee785b397b9e2cae6ee78ed793b9e17de76e7842695b9ed9165ffab373c27c48dcf1da33d73d959cb5cf1e4d3573c253495cf0b4d3973c739ca5cf0b573173c53dc85cf086f3e73c27bcb9cf085f3673c557c99cf598b3a73c7d6ca9cf1e1b3273c761c89cf084d3c73dc39cb1cf0a8f3473d3d9c91cf17352ffd5c39efece50e7861e9839ef94e40e785569a19afecf17ad2fb3c7874decf1e3d22b353d9e2f8a776785d695d9e2f5a67678b1c91d9e2dc27b67862896d9e3d666b6784d992d9e2fa67367841994d9e135663678ee590d9e29aa7d678ade9759e177a6d678a769359e14ba75678f0e9559e3c7a6166b2b3c7ad4b84d45678bd69e59eb31659678fad9a59e3c3649678ec39c59e3c3a5167863e9059ac2cf598b20b3c2e8cfccf0b5b2f33c536cdccf081b2733c2c6ceccf1d472b33c271ccccf16272333c740cf4cf15a32d33c268cd4cf16532533c750c102572678ee582b52a4cf169b3133c54ece8cd42678f869f19e13ca0c94ae33c7b94d8cf09e52633c53d4193d746786009519e14aa64678b889119e2ab278678f2c9619e198209e0b433c5eb490cf0b5b3833c5d6ca0cf14db3033c206c80cf0a1b3fd3c2c6cbf4f1d4737d3c271c9f4f1d273bd3c589caf4f09a333d3dee9c8f4f1f5d0e815ee9e17465ba78b019ae9e14fa4ba784099ce9e3c460b52a9d3c5eb4c74f0ba321d3c2954fb4f1e1d2ed3c261cdb4f081b26d3c591ceb4f09c72ad3c25f4cb4f1d130ad15169e2f5a79a78ea39669e168e69a7840d9269e143671a784c39469e2a7661a78f0e9069e2cb27ea785ce85562bd4f1e2304095ba9e2f5a4ea785d19da9e3e0656a7844199a9e15fa46a78fae9ea9e14fa5aa784d19aa9e848e0812a553d0fecb31572a785d194a9e14aa62a78a7190a9e578a4c0abe53d662cb94f0b5b3653c206c994f1d473a53c271c8ff554a78bd69929e150e44a78b439e29e3c3658a78a8d9a29e3b8e48a78fa39489ae14f47272853c2954c14f17112053d702cfe4f0c7d2f93c2d1cde4f0a1b2793c5a6cee4f153b2b93c27842ab16727bc059102a8e4f5c0b3d93c31f4b64f1f693593c2d1c964f241d0f2c5cc9eb7d61eb2a993c5eb4c64f0ba32193c2954fa4f41272e93c751cda4f0b472693c5d1cea4f5c472a93c206cca4f0a1b2293c786cf24f09872c93c7f1cd24f1d072493c771ce24f1e1d2893c568cc24f1d43352a5049ec28e0ba2bf13c5eb4bc4f08873713c2a1c9c4f16873b13c206cac4f1e1b3313c546c8c4f09873d13c771cb44f1f473513d089c944f1e1d3913c78f4a44f15a33113c567411054227861e9f09e2dfa1f02ae13d109cd84f16612613c2c9ce84f0a672a13c539cc84f084d2ffd5109e109a7827a3c39609e9b8e68278b939209e2cce7027b8e39409e3a1a4f86b013c5eb4804f0ba33fe3c2954bf8f1d4737e3c2d1c9f8f17473be3c206caf8f0a1b33e3c786c8f8f1fc73de3c2decb78f14fb35e3c771c978f15a339e3c268ca78f1e2331e3c5374878f08133ee3c5654bb8f0b43050a5b71e427e15cea6e3dc71ceb8f1db52ae3c7434cb8f69c722e3d7fecf38f1d052ce3c2e5cb30d69c785289271e2f2e4f86b8e3d351ca38f1d3d30e3c57c4838f0ba33f63d2d1cbd8f1e853763c7e5c9d8f1ce33b63c5ebcad8f5ac73363d711c8d8f16fd3d63c5c5493915ac7852a9ab1e3e064ac784419cb1e2dfa52c7b46398b1e103642c7854d9f31e3bb65cc7849d9b31e3ef64cc78b239d31e138e54c78ad19931e3e8644c786619e31e12fa58c7bb148eeead18f0c012463c5eb4e18f1feb2863c201cc18f09872063c7874fe8f1fe52fa3c7d0cde8f15a327a3c571cee8f0bc72ba3c286cce8f151b23a3c781cf68f1cfb2da3c7e54d68f51630aca52d1e180273478b8894d1ebff66347844090d1e3d027d4784ab9751e9daa6d47b3aa9451a9a8f0c013aa3c57c4aa8f171132a3c5e248a8f1f013ca3c5a04b28f1f6734a3d3b54928f675538a3c74f4a28f0a6134235851e11064147b3239f91ed8325e478e899b91e130e4e47be238568aec8f16fd2b23c5c543a6966478bd69191e17467a478f819691e11066a4784fe9291eb1aa72478ace9491e102662478ad19091e3f8e7c47840d8271ab88f17ad3623c751c988f17473a23c206ca88f1e1b3223c261c888f1dc73c23c7874b08f1f430ad15a11e2f5a48478fca9c11e2f2a50478ff29811e2e2a4047ab6a9fe1e3c3a5f87ac6a9be1e4a4a0986a7c3c76d4b30d7787852a95e1e2a0e678784439121a8f0f17ad3dc3d302cb70f1d3d35c3c221c970f0a8739c3c5a1ca70f081b31c3c786c870f151b3ec3c261cbb0f1dc736c3c7d1c9b0f15a33ac3c268cab0f1f0332c3c220c8b0f159d3cc3c7d743c3959878af89a61e2f8a498785d19c61efe0e51878f429861e3cce41878fcb9fa1e12ee5e878ad79ba1e12de4e878e719da1e3a7a5687bc4399a1ed50e46878b279ea1e1472) (ReplayFast.packedGroup 6 0x660f86328e5b28c1f0c4d3d07d283cb41f0a053507c781460e14a0f8af89c83ec41e520faffb8e072c41f15f12107c2e8cf81f381d2e07cc744d81f22c12607cf224e81f1e1b2a07c76b4c81f15ad2207c7f24f01f1f5b2c07c309cd01f21ad2407c754c6481700f9d489403e3e5a21acb007c57c4801f381d3ffbc74f4bfef31d137fbc786c9fef1dad3bfbc56b4afef25c133fbc28a48fef1f2d1d485efde2f8a5bf785389afdeb8ee4bf78b5a9cfde2ff253f7a37b98fde116a43f7a0fb9f7de121a5df7bb8d9b7de2b1a4df785d79d7deecee55f7aa99997de100245f785b89e7de2da259f7ba3982c02d3ef0c4924fbc7b84148171f7853e947de3c3a61f7940e8220a83ef5b8d3f7bd9e34bdef558d377bd9bdc9def1e653b7bd662cadef3e773c7259bde5a824af2a37bc5f14f5ef7bb72d7bdd5dcd5ef1cef257bd279ce5ef58f7297bdf6ecc5ef558d217bd089cf9ef38c12e7bc78f4d9ef5c0b267bc7c0ce9ef0b0f2a7bc77f4c9ef1639227bc5b84f1ef705d0527563de121a68f7adc6923decf1a70f7aac6943de5a8260f7a113903de95e67f779c6097dde3e1a6f778f1e93dde175e7777a79195dde3e06677784fe9230a8eef0c733dbbc59ccb6ef17d335bbc28cc96ef2c0139bbc56cc57595377840098dde135643778bd59f5de2fa65d778a999b5de3d664d7784998eeb2eaef17c52abbc78e4caef667722bbc293cf2ef1dfd2cbbd25dcd2ef558d1dc9525de121a71778ac6945de175e6177bb3b905deacee7e778e70979de3bca6e778628939de13ba7d16bb3bc22c485e556779c2e82002ccef0801233bd5cf4f4ef09ab2d3bc5eacd4ef17d3253bc54cce4ef1eb3293bc24ccc4ef0851213bc3144f8ef1fe113d6571de3e6a6c77bbdb931de2f8a74778f1c911daa8ef0887323bdac5c2d0d4477a96d9e1de2e1a58778be29a1de2ffe48778fff9c1de97d650778be9981dee22e40778ed99fede3c665fb78ea59bede2fd64fb78a6982a92ef6f79972bdbc2ebccf6f52db23dbd8edcf76f0c392ddbc54e4d76f1d3925dbc293ce76f0b0f29dbc5b84965963b7840090ede2f8a7db7b45b976de39de6db7a8dd936de93ce75b7b15b956de140265b78e70916de836e79b78482966de139e69b78f1c926de2cd271b78568946de18a261b79eac87ae2836f1eb53f5bc74f4bd6f7d97375bc2dc49d6f0ad13b5bd755cad6f09cf335bc2c3c8d6f0cc33d5bc2914b56f4cb7355bc568c956f15ad395bc76b4a56f15cd3af358adef16e42b78be29f2decd2e5cb78be99b2de3c724beaa65bc5a1ce96f54a72a5bcd244c96f151b225bc7d1cdd4d78b78be2962debb2e1d70b45bdf65c916f1d71385bc2dc4a16f7c37305bdfcdc816f7b97279b5fcde2f8a5f378e709bcde3c726308a79bc2004ee6f0bad2b9bc7ffcce6f6237239bd8e5cf66f08112d9bd755cd66f2c01259bc2c04e66f17d3299bc7f4cc66f1633219bc24ccfa6f098b2e9bc2d2cda6f15cb269bc22acea6f0c6b2a9bc20ccca6f1e33229bc54ccf26f09cd2c9bc54acd26f0c2b249bc5eace26f09b5289bd68dcc26f5637209bc5d54fc6f1ed52f1bc2754dc6f48571256538de479676378ae6876b2ac6f0bad331bc5f948c6f1e9d3d1bc2a7413715a3785d69a8de2ffe4a378fde9c8de3e3a5237864e826e2c46f09cf211bd1a5cc6ad7c378be2970dea2ae6c37855c930de2b1a7437afeb950de2fa26437b1ab910de2f6678378408960de1066683784d9920de3d6a70378428940def3ae6037851c900deb3167fd7bb8b8293abfaf17c537ebc73849faf1eb53bebde75cafaf598b33ebc2d6c8faf1f5b3debddc5cb7af081b35ebc786c97af0a4f39ebc751ca7af1d8731ebc28e487af16113eebc8b04bbaf0c5136ebc7c0c9baf1eb33aebc55f4abaf17d332ebc7c2c3db145d7b6d587acaf3af4cd72cebc5f14d3af4ed724ebc5f44e3af17b328ebc20ccc3af09b320ebc2144fdaf0a392f6bc58e4ddaf44d7052753b5e100276d785d695b5e2ffe66d78fff91b5e14027ad78e7096b5e12826ad7aeab92b5e172272d784d994b5e106662d78ee590b5e19567cd785359735e139a6cd7becc82b5299af16113a6bc2044a9af0a4f326bd755c89af0b0f3c6bc2914a1ad58d78fff9a35e3b9648d786559c35e139a1f54a86bc2e8cc1af7b17206bc7594feaf15c52fabc7714deaf357727abc76b4eeaf08872babc5a1cceaf081b23abc546cf6af09872dabc7f1cd6af1f4725abc8b04e6af081329abc29f4110563578be890d5e58027d578be982ecabaaf080136abc5f149aaf16393aabc5b84aaaf0c5132abc7acc8aaf09b33cabc5f4cb2af083334abcb00492af150b38abc79043f31515784009855e175a41578fff9f95e139e5e5785689b95ecd2e4e578be99d95e1316565785a59995e2b96465784559e95e18d65a5784e69a95ef72e4a57b1cb9c95e1022525785809895e3fa642578b199f15e12665c5784199b15e3c664c578a999d15e2a56545786159915e2f56445784da9e15e90ae58578a769a15e3c2a5056a42bc310ce0af1e6904dc5415e175a60578bff9015e3f5a7f978bf297e5e3f866f9785fa93e5e13aa77978faa95e5e2eaa67978b7087ef28f2f23cb1a485ee5e10025b97b4f99ae5e2f564b978a999ce5e12665397845882c02c72f17c521cbc78e455b97d978be29765e18e66d978b399365e2fa6759785199565e2b6665978f1c9c45a8b2f08b90fbc5e65e2f8a59978f1c9a65e3d6a4997ad4b9c65e3d6651978ad99865e2fa6419785199fa5e2ce65e978be29ba5e2ff24e978eb89da5e16e256978b6899a5e11622c00a34bc3014f52f1f310f1756a5e18a26a97842892a5e39c272978b7094a5e2c226297840890a5e58027c9785879725e403a6c9785279325e2fa6749786399525ef62e6497bb8b9125eb3167897a96d9625e97d668978be29225e100a7097a6999425e3ae2609784e79025e19627f17852297c5e3c5e6f178f6293c5e180a1d64bb8bc7d6cae2f56fb338bc786c8e2f1d8711605ec5e14f6)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49ef862a9c7bef5de51ef853e987be18fa41ef84099fbbe3c3a5eefa1f29bbbe3ca64eef8b8a9dbbeec8e56ef856e99bbe115a46ef85908b17af5df0c012d77c57c4d5df17ad2577c2e8ce5df0a552977d499cc5df1e592177c5564f9df17092e77c3304d9df15492677c2904e9df1d652a77c7c54c9df49c92277c24d4f1df1d352c77c754cd1df0cad2477c5884e1df168d2877c2e54c1df085d050a503be2be27f6f8be297dbe3ffe6f6f8ffc93dbe2ff2776f8efc95dbe13f2676f84ef91dbe156e7b6f8fe796dbe2e5e6b6f8ea192dbe2ed2736f84e294dbe3cb2636f862490dbe3a767d6f8418975be3c366d6f8edd831e29adf0ab532375d5be13e2556f8be2995be175a456f8ed19e5be2c22596faa479a5be3d66496f84d99c5be2fa6516f8419985be2ae6416f86059f9be3e165e6f8fb59b9be3b964e6f854c9d9beac9a566f8f6c999be2db2466f8a629e9be398a5a6f8af49a9be13d24a6f85849c9be16c6526f8a76989be931e426f8f669f1be2a3a0ad4ae37c751cd8df0ab50441531be2be2746f8594951be3e520c48b237c5eb488df16fd3c37dc7dcb1a9586f904a8220ad0df5db30552521bec49e706fbfaa941be2f5a606f8f81901be11067faf863e97ebe3dfa1e1cb7d7d9b9c15dd4faf8fff9debe3f3e57af846f99ebe195247afa4f3832daf75f084d382756ebe3ffe6bafb8478537a975f09f139d7c26cca75f7e9b31d7da1ac875f08333ed7c2b84bb5f1e4939335b6be175a4daf8f999d6be135655afbf4582882cb5f080122d7c7accf35f15b32cd7c5f4cd35f0a3324d7c2f4ce35f167328d7d062c160161af8eb8906be815217f4bf57c5cc496555eaf859987502dd5f1e4104a453abe15c276af85b895abe2c921f54b357c7acc8d5f15b33d57c5f4cb55f0a333557c2f4c955f15733957c59cca55f0b0d22e758abe844e1e1ca157c5ad4f95f15a52e57c7e94d95f08a92657c32a4e95f66e72a57da2bcc95f0cb72257c229cf15f1d172c57d2a9c3c6d68af8654922becdce1d36b857c5ad483d550afb227982beed1e0aa2a057ddc5c2d9d7f2faac697cbe4dda6f2fa65299bda9e5f16b53b97d5634ae5f26ed3397d32948e5f440b337b5ecbe9f1a0cbead97c2eb4d65f0be92597c797416f1732f858e82eb2a65f17ff3197c7ffc865f0c3f3e97c5f9cba5f1fe73697c7b5c9a5f1d6f3a97c2dbcaa5f161f3297c797c8a5f095f3c97c577cb25f0adf3497c5f14925f1e393897dfd3ca25f47eb2f17584be18d21f98a097c7f1cfc5f1dc73d17578be88166e2f8b6a938be196a762fa3ea832faac5f0ba33317c2d0c8c5f5ea731675e8be2f5a5a2f85d19a8be2ffe4a2f8ad19c8be1346522fa617988be1026422f8f119f0be3c3a5c2fb1679b0be1186642ea617c5ffce85f0b432a17c5d0cc85f099f2217c30bcf05f1de52c17c2f44d05f16690ea0520be2be2702fafe782e8aa05f17ff3017c7ffc805f64ed3fe7d9f3c15bd5fcf8ed69bf3e2b5a4fcfb8079df3e2b8a57cf8ee28c902cf9f1fff23e7c774cf79f09d304ef56f3e3ae26bcf851092f3e18e673cf8be987ccaa79f0cc30ad158f3e135643cf8ed59f73e2f565dcf8be99b73e14664dcf8a999d73e18e655cf85b99973e126645cf8eb89e73e16e259cf84009a73e13e249cf8b989c73e116251cf85849873e11a20b00a0e7c27c4fd9f17c52f67c7424dd9f15372767c74a4ee1d76cf85d082cdaad9f45d73e6759b3e180246cf8b109eb3e3a4216f0ad67cab1cd59f0a11374552b3e3d6a72cf9c0e94b3e3c36728eb167c5eb4859f1d8722235f33e2f8a5ccf8bc89b33e114a0b90a667c2f4ce99f0c332a67c5f4cc99f0a332267c7accf19f0b732c67d27ac3f2168cf8bc287e62919f69f33867c5eaca19f780b3067c54cc819f093327a75fd3ef0165f4f8e709bd3e15c2510aa7a7c2004ee9f1ea12ba7c76841601674f8b7091d3e3e1e769abda7de93c70395b4f85d69ad3e2ae64b4f85b99cd3e2ee6534f8be998d3e1466434f8f199f53e12165d4f8ed59b53e3c164d4fa727853b2ea9f17c52aa7c7e14ca9f17bd062c5153e2f8a794f8bc2936eab29f09f134a7db93c929f1f5538a7c5b341611514f85d69853e18d2414f8aae87c62fc9f0bbd2f27c9c7410b16e4f85088ef029c9f16993b27c2ef4ac9f1d69042c5993e3d6a620ea327c31343a2d7a4f8f0d9893ab49f08013527c7384949f769b3927c2c04a49f1731330b5893e1746424f8ba39f13e184e5c4f8f819b13e11064c4f8afe9f3cae89f17c52a27d8e3c1759644f8efe9113e2d6a1f02bc27c2eb4b09f1fff3427c537c909f16df0a765c13e1746504f8efe9813e2d6a404fbf139fe3e3b5a5f8f8f819be3e2e8e4f8faf609de3e3c36578f85899e2b2cf1f0b13040951e3e2f8a7b8f8b1c96e3e2dc26b8f85de92e3e18a2738f8f5994e3ecb1e09b2b1c7c58e4871f16e13ec7de02cbb1f0c5136c7c53b49b1f1eb33ac7c26ccab1f0bbd32c7c5f4c8b1f08333cc7c302cb31f150b34c7c5a64ec1d498f84009c63e175a518f85e99863e1356418f85809fa3e17ca14ecaf47c2d9ca82d6e8f8fff93a3e982e09debb47c85743b8d568f8fff99a3e17de468f8fcf9ea3e11be5a8f8f5a91e1ad51f0b672547d505c3e3d728f854398a3aa51f7f0f058058a3e2b5a428f8ed69f23e4b825c8f8ae29c03ad91f3afd05845323e3b7a748f8f6682b52a91f5e173247c3144891f1ce13a855e23e3bfa588f8b5a824d2d11f083305995223e14a60b62b847c5ad4a11f1dfd3047d56343e05408f84e685d52fe1f08330fe957c3e3b466f0f846a93c3e3c261f54bb87c27c4ae1f1da33387c5ffc8e1f1fff3d87c7414b61f0b053587c5c14961f1f053987c2214a61f16673187c5e5c861f1e773e87c55dcba1f1eaf3687c26bc9a1f1faf3a87c31bcaa1f166f3287c79bc8a1f1d6f3c87c5dbcb21f1f6f3487c2fc4921f08093887c318ca21f1e633087c774c821f7bf73f07c54dcbc1f0ca93707c7ad4ac1d4e0f8ade82352ec1f16e1062c5583e8c1e) (ReplayFast.packedGroup 6 0x52ff85b198bfe3f7a42ff8b499f3fe15aa5cff8b669b3fe3c924cffaa7f82a7ae9ff155d05d6553fe174664ff8bc6913feb97a78ffaf5e8204ab1ff09f1347fc2eb491ff732f387fc25a4a1ff1d41307fc547481ff1649056a5fdfe175a5f7fa1df9bdfe3f5a4f7fb9979ddfecefe577f8b8e87c62ceff080123bfc27c4f6ff17c52dbfc768cd6ff457f25bfc5e8ce6ff1dbd29bfc2b54c6ff1ecd21bfc244cfaff16132ebfc2c24daff0aa526bfc2724eaff1f452abfcdab4caff0c21040c515fe1002797f84f8965fe2f8a697f8ed1925fe16c6717fa73f945fe1612617f8f16905fe158a7e7f8ae4979fe3f826e7f8f58820629cff08013b3fc27c4acff0bad333fc7ffc8cff507f3d3fd5cf4b4ff1d1d353fc547494ff09df393fc2b54a4ff16cd313fc592484ff1e493e3fc2a7cb8ff1d41363fc56e498ff178d3a3fcf104a8ff1fcf323fc7f0488ff1de93c3fc330cb0ff701d343fdd22c90ff15a3383fda77c156d507f8400981fe13e2407f8be29fefe175a5fbf8ed19befe193a4fbf84b49defe15aa57bf9e2099efe3c9247bf86109eefee77e5bbf85529aefe10a64bbf862987f52e77f1da329dfc264cc77f15930fea50efe13e27dbf8be2976fe175a6dbf8ed1936fe2ffe75bf8a76956fead7e65bf85b1916fe3f7a79bf8ebe966feed7e69bf8fea926fe3c5a71bf8629946fe2b2661bf8584906fe154a7ebf8f2497afe15aa6ebf8aae93afebe7e1f18bb5fc2574175956bf8ed199afe2f466abea35fc5f14f57f1ecd2d5fc211412916abf840092afe13e272bf8be294afe175a62bf8ed190afe2aba7cbf8b2e972fe12ba6cbf8f8c932fe3faa74bfaf9f952fe145a64bf8584912fe3d9a78bf8422962fe129268bf856a922fe3c8270bf8509942fe788260bf8552902fedb5e7f3f84d885b12be7f0801379fc27c49e7f15413b9fcf104ae7f0b69339fc5f948e7f6daf3d9fd8cccb67f0ac905845acfe18024b3f85d69ccfe2f5a533f8ed198cfe1746433f8fff9f4fe10aa5d3f8efe9b4fe156a4d3fafad9d4feae7a553fb127994fe3e06453f84ef9e4fe3c36593f8ea39a4fe3b0e493f84239c4fe1036513f8fe3984fea87e413f8a769f8fe14ba5e3f8aae9b8fe3c3a4e3f8f8c9d8fe18fa563f8fd4998fe64ba463f9e209e8fe16d25a3f8ae09a8fe14824a3f860a9c8fe18ba523f8fa1988fe3a86423f854f9f0fe10265c3fb1999b0fe2d264c3fba8d9d0fe887e0b62aa1fc2eb4c87f732f2cf5510fe13e2783f8be2960fe175a683f8ed1920febe1e703fb997940fe29da603f8aae900fe12ba7fdf8f8c97f7e64ba6fdf9e2093f7e16d277df8bf295f7e144267df85c291f7e159a7bdfb19996f7e522a6bdf858492f7e142673df8e6482a92a7bf17c531efc7ffc87bf1df93eefc5fe4bbbf09f936efc7fe49bbf1fcf3aefc2adcabbf172f32efc277c8bbf796d3cefd3c2cb3bf748b34efc271c93bf381126375c77e2eb27edea8efc557429d961df85d69077e153a44ccbf6fc3004bdbf15f1376fc5eb49dbf0ba33b6fc2954adbf4a9f336fc5a948dbf09453d6fc2914b5bf1545356fd657c95bf1735396fd5e7ca5bf1f03316fd3b5485bf5f5b3e6fc751cb9bf0b47366fc206c99bf0a1b3a6fc2d6ca9bf1fdb326fc28ec89bf16bb3c6fc2eecb1bf0afb346fc57ec91bf0987386fc2b1ca1bf1fc7306fc549c81bf153b3fafc7e1cbebf0c4937afc26649ebf08b93bafc3154aebf081333afc22b48ebf0b353dafc2d4cb6bf093535afd0f9496bf091139afc2f24a6bf0b1531afc787486bf0a413eafc31f4babf1f6936afc30549abf09593aafc3174aabf0b4132afd2bc48abf16193cafc328cfd81595f86009a57e2be2495f8bd69c57e1746515f8fff9857e14aa415fbfa79f97e156a5e5fa76a9b97ebeb64e5fabcf9d97e3e06565f8ea39997e168e465f840d9e97e14365a5f85ad9a97e14764a5f857d9c97e2bf6525f84c39897e3f8e425f8a939f17e2a765c5f8fc39b17e18924c5f84cc9d17e18aa545f84099917e115a445f859a9e17e16a6585fa1f29a17e1222485f8f0e9c17e1482505f863e9817e3ed2405f860a9fe7e12b25f9f862e9be7e16824f9fa5789de7e19465e8aabcfc2e8ccf3f09fd23cfd6354f73f08132dcfc31f4d73f586f0fe352e7e13e2739f8af894e7e3b46639f85d190e7e3ffe7d9f852a9767e3e066d9f8ea39367e2e8e759f840d9567e3c36659f85ad9167e3db6799f857d9667e2bf6699f8fe39267e1892719f862a9467e1026619f84649067e115a7e9f8b4997a7e16126e9f859a93a7e16c6769f8f6695a7ec666669fa3f391a7e17927a9f854f96a7e156e6a9f8fc68ba82953f6a1f394fcd77ca53f7f4f314fd027cb93d429f846a9f27ebe1e7d98ae4fc2ad4d93f4ed5264fd7d6cafdd749f9a5696bcaa93f1eb3324fc26cc893f17d33c4fc20ccb13f16cb344fc772c913f0855384fc2354a13f1ce1304fc2b84e7e5409f84fe9fc7e2dfa5f1fb1c69bc7e9ade4f1f85d69dc7e1746571f848e99c7e29da471fa28f9ec7eb8de5b1f840d9ac7e16b64b1f851d9cc7e3f8e531f84cc98c7e1026431fba8f9f47e3cb25d1f8a9d9b47e14364d1f85a39b1baea3f1fa92a8fc57a4ca3f40ef0f8c5147e2be2791f8fff9647eb8de691f840d9247e1476711f84c39447e3f8e611f84cc9047eae7a7e1f84ef9787e156a6e1fbe3d9387e8e4e761f8fa39587e8b4e661fa8539187e2a367a1f8aa49687e12f61d64b50fc57c4943f17ad390fc2e8ca43f1735310fd3b54843f5f5b3e0fd5fbcb83f09fd360fd91bc983f0c7d3a0fc220ca83f1d47320fc2d1c883f081b3c0fc286cb03f0a3b340fc7f1c903f169b380fc54eca03f1e27300fc2664803f08133ff7c7964bfdf746737f7c55649fdf1f9d3bf7c2d24152557ef860099fbe2f5a47ef85d19efbe14aa5bef8f819afbe3a8e4bef85a39cfbe3e8e53ef840d98fbe143643ef8a8d9f7be14765def857d9b7be2bf64def8b839d7be130e55ef8623997be3f8e45ef8a9d9e7be16f659ef84bd9a7be1332)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1c1aab48764303830a3b7f60c58ed7d831e3b6f60c206d3d831e1b7760c546d5d831d476760c761d1d830a273c727db0655fa1d90db60c5f443ce1d6c1ab9ea5b06a05ec6c0f360c294d4d831df50fea71b06100286c185d6beb063b46bac18fffb6b062dba9ac1dba0bab062dc2aac18628b2b063d668ac184d9bcb062b66b2c18be9b4b06106692c18519b8b0617a6a2c18605b0b063ed682c18a85bf3063fe6bcc18b4cb7306ea9e9cc185b1bb3062d26acc1f7a0b3306f09e8cc1852ebd3062abab4c1a8a7b5306427e94c18f8cb93061602a4c18fe7b13063f5284c18ae0be3061802b8c18bd6b6306174698c18efeba306156aa8c1afadb23063e0688c18520bc3063a8eb0c185a3b4306103690c1850db8306130ea0c18fe3b03063f0e80c18f0ebfd061026bf41843eb7d06182a9f418b6183173de830bad57a0c54759e83171d042c63d0639a6f7418b698204b6e831fff6ba0c7a3d2e83e18173a0c7be54e831ea563a0c2e95f68187418f9a9523bf68308015da0c5f15b6831fff4da0c2ad5d683f78155a0c5d3d9683be4145a0c26ade68315ab59a0c76ada68317ab49a0d15cdc68317d351a0c20cd86830a3341a0c54cdfa8315295ea0c2b85ba831eb34ea0c23cdda830bf356a0c792d9a83088b46a0c582dea8314eb5aa0c24cdaa831d914aa0c2a65ca831fe152a0d7d6d8a830b0142a0ec505f2831ee95ca0c5365b283172f4ca0c5815d2830c0554a0c277d92831fcf44a0d76cde2831d8505526c5061002d1418be2a45063e32e141f320a85063c82c1418fe2a05062c4afe41b7d9825237c8317c56f20c7ffd3c83b6417720d5cf55c8392416720c277d1c831d297b20c5414156db6418fffb59063dd29641ccc085cbbcc8308015320c30058c830a554320c7365f4830ad95d20c2f85b4831fe14d20c55f5d4830b015520c7c0d948316414520c751de4830a415920c206da4831f1522f5649062f8ae24185d6a89063ffec241ab9ea090613befc418a82af106120adc418b02a7106156eec418fe7ab1062e5ecc418ba2a31079082f4418f8cad1062fe6d441b679a51061066e4418570a910629a2c4418ec2a110629e6f8418ac5ae1062ad6d841a35fa61062b72e841bab5aa1063a3a1e42e420c200510830bad7820c5c75608316696820c53b52083165d7020c79754083cf816020c2c0500831fd37fc0c30cd7f0308336fc0c28cd3f03088b77c0c582d5f030a99056c73e063e628f818ff08b463ef030c015bc0c7ffdaf030a554bc0d893dcf0356fb53c0c786d8f03161b43c0c30edf70314fb5dc0c761db703506f4dc0c751dd7030b4755c0c206d97030a1b45c0c2cede7030afb59c0c57eda703170749c0c54edc7030c5551c0f960587031dab41c0c28cdfb030b735ec0d27adbb031dfd4ec0e0205db030a4156c0fa6059b03719b46c0c5815eb030a055ac0c277dab030ab74ac0c5c34c79de5818600a96063ffec5818efea16070102f9818520ae607d302d981b8cda66062c0a5e8af4c0c3005530315f164c0c5eb513031d1178c0c312563031ee168c0e32052303bc810f0e786061802a1818af8b06062f5a81818fffbfa0614aabe81b8efb7a062e9e9e81df80bba062e6aae81b127b3a06adf68e818f0dbda063bfab681a76ab5a06beb69681bd8bb9a063b0ea6818f81b1a063a8e868185a3bea061036ba81850db6a0615f69a818afdbaa062e0eaa818fe3b2a062a768a81862abca070102b2818520b4a0789029281da40b8a061892a2818f70b0a07190282818f0ebf206ec8ebc818b8ab720791029c818aecbb2062cb2ac81ad14b32063d820b94c640c31f5e9031f6905ac6d2062be2d4818ae2a52063a22e4818eb2a92063b920b34e240c57c509030ba37c40c2515710315456c40c3125310308137440c7445510308ad059a7220617468881bb23bc2062e2ab081990eb42063a229081a4e4b8206126aa0818f29b02062c1a0cacc040c7c55fe0315110e9a6fc062f8adf018fffa7c06fe9eef01a205abc06a7becf01d380a3c063c52f7018e94adc06156ed701f380a5c06156a7b4ef380d5cf4f2d9a70184f8b1c062be2870185d6bec062f5abb01852ab6c07e0029b018a70bac0639c2ab018570b2c06156a8b01b127bcc06adf6b301bd8bb4c063c3693018b0db8c061876a3018f5db0c063f7683018ec3bf406a0debd018ea3b7406168e9d01840dbb4061436ad01859db340615f68d018afdbd4063f8eb5018a93b54062a769501862ab9407ec02a501848eb14063c3a85018f7ebe4071c02b901b745b640610a299018f59ba4062fa6a90185e9b24062ae689019e20bc4061612b1018464b44061892910184a2b8406aefea1018fffb04063bd281018b97bf8063d8abe018eb2b780698de9e018b8abb806156eae01a4e4b3806121a65aec700c2f84ec8df60185d6ad8062f5ad6018a76a580614bae6018f0ea980618fac6018efea18062abafa018600ae8063ffeda01d600a680617c2ea01ba8daa8063a6aca018be9a28063e2af2018f79ac80617e6d2018520a48063e32e2018fb4a8806ae7ac20185b4a080616b2fc0184efaf0061572dc018b52a70061172ec01a3459c66b58036e8b6600c214518031f197a00c7acd680309b36a00c7ea5280317d37200c20cd48030b596200c55cd08031f6b7c00c53cd700309f36c00c261530031fa57400c5a95500309456400c551510034b9f05b47c0061002b00184f8b4006175a90018ed1b80062ffea0018fffb000618a280018f599fffe13665fff8ad99bffe3b664fff8be99dffe106657ff851999ffe3c6647ff85e99effe3e665bff8ab99affe15e64bff8af99cffe149653ff8b6598ffe2f9643ff8fb59f7fe16665dff8a799b7fe13e64dff8ac59d7fe2e9655ff8ee5997fe14d645ff8b399e7fe3fe659ff8ea59a7fed67e49ffbfbf9c7fe142251ff8408987fe161241ff85809fbfeb1fe5eff8a769bbfe14ba4effba7f9dbfe3e3256ffab9e99bfe3f5246ff8b349ebfe3c825aff8aa09abfe13be4aff8fe79cbfe8d7e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaae18efeb2b869f5e3a00c570c3005e5c315f15970e7385a5c31d894970c2205c5c31f095170c7a5d85c308374170c54e5f9c3cb615e70c2415b9c3086904cb6738683eeece18af8ab3861746cce18542a33863d0af4e18644ad38639c6d4e18b27a53862a72e4e18efea9386d50ec4e1b026a13863b6af8e18b74ae386427e4342ec70c243531c30c4d7470c213551c3b0e16470c2edd11c349bb7870d4b6cfd35b0e18be2b4386bb6690e18ffc82a93c1c31d3720fb68386ae7a502ee070d1fad01c30c4d7fb0e8d84136dbf6185d6b7d8726c2b760cfb0c5ffddec3160557b0c24159ec30caf47b0c30bdeec31ee9109f6dd8629dad761ab0e82eb32ec3796d73b0d26ed4ec352db3c3d71d861746876184d1bed862b46bb618f2999e3bb6c30c4d4db0c2135d6c30a3755b0e8d843c1dcb618bd6a2d86fc4ef361a093acd86a64ed3618e769809b26c30bbd71b0c29a414b1a3618be2b0d86100a686ec1b0c5ffdfac31fff5eb0c737dbac30adf4eb0c7b7ddac31ee756b0c235d9ac309f746b0c29bdeac31fef5ab0c7e7daac3d6614ab0c7be5cac316dd42b0695871e820ba2e2b0c5df413b185618be2be5863ffeb9618efcb65862ff2996184fcba5863ff2a9618fe7b2586156e89618b97bc586a05eb16184efb45862be29161bcb6b85869e16a16184e3b05862f8e8161840dbf9861636be618ff5b798616b69e618eadbb9866682ae61a637b39862de28e618f78bd9861762b661841883123acc308014b30c5f15ccc31fff5330f82858cc309ab4330c56adf4c31dab5d30c5eadb4c37f4f4d30c5f4dd4c308335530c28cd94c315334530c5cd5e4c31f355930c22d5a4c31eb34930c23cdc4c30bf35130c242d84c31e4b4130c7eadf8c316b35e30c77cdb8c31e6b4e30c57add8c30b735630c582d98c314eb4630c24cde8c3a1a15a30c7a3da8c31d394a30e7685c8c317595230d15cd88c30a494230c2b85f0c31d915c30c2f85b0c31fe14c30cf105d0c316415430e0e8590c36fb34430f8185e0c30aa55830c2525a0c314d94830c79043e31e0618600a81862f8ac0618ed1a01861746ffa1852aafe862e22dfa184c2a7e86108aefa185b1abe862d26cfa18b6ea3e872e82f7a18b69ade861026d7a18fe3a5e86104ee7a18613a9e86144ec7a1840da1e861436fba18f0daee862a36dba1854da6e861276eba18efdaae862c36cba18f1da2e8613f6f3a184f0ace861482d3a184cca4e8618aae3a18f8aa8e862ab2c3a18501874d307431fff7ed0c5d4d7b435db36ed0f2c856e819da18fffbb6862e9eada18efeb36862f5a8da185d1bd68614aab5a18b6eb56872e8295a18e69b96862da6a5a18409b16863f8e85a18413be686184eb9a18513b6686103699a1850dba6863c36a9a18a8db26863a8e89a18efdbc6863e0eb1a18ec3b468613f691a18581b868618aaed20d0d0c2005834309f140d0c57c5fd4317c55f50c768dbd431fff4f50c5665dd4316e15750c76459d43f8a14750c5d3ded4316995b50c54e5ad431dfd4b50dd53dcd430b635350c5b758d43ef414350ef285f5431f195d50c31a5b5430b014d50c5f85d5430b095550c2925954317854550c3165e54315bd5950c2c0da5431d474950c206dc5430b5b5150c28ed85430b3b4150c3125f94315c548e06f2861002dca184f8a72862f8aeca185d6ab2862ffecca185e0a32862abaf4a1840cad2863c22d4a18e7ea5286107ae4a18fa2a92862f86c4a18f64a1286bb660a52fc50c27c5714317c56c50c7ffd31430c117450edc8551430b096450c5e1511430aa57850d76cd614309df6850c74f5ce4190a1fd9082003c143e3215050e2c85814315994050c5b85fe4316dd4b906fc8613e2df218608a7c862c22ef218facabc86d3facf21f7a0a3c861612f72196568242b6e4317c56b90e6c843b459721a596b9c862e6aa7218f9ab1c86116a5b02c390dd174c5b9fb21862caec863f32db218aaa9babb36431cc57590c23655643754f05b172c863a7a09dec590c7ffde6431e8f5990c74e5a64316dd4990e74852e81e3218fffa8c862e9ec3218a9ca0c87ad82fd218b9aaf4863bfadd21ca90a7486ae7a67cef690c31f55a431e1d6690dd91d1a4317157a90c74456a4309356a90c7bd419599521afadb9486ee2ea5219ebeb148703828521fde0be4861802b92185d6b64862f5a99218fffba48614aaa9218b6eb24876e8289218f81bc4862b32b1218b70b44863a8e91218ba3b84863d32a121840db04863c368121ab9ebf8863fb6be21857db78862bf69e218b83bb886130eae218563b38863f8e8e218ee3bd88613beb621862ab5887010296218520b98862c82a621cd10b18862dd286218aaebe8879102ba218a76b6886123a1e1ccd10ff085d443784f5510c29759443d4214510cf105e4430bd35910c5f4da4431eb34910e4705c4431d915110c7b1584430be14110c786417b1fc218bd6af086123adc218534a70863c3aec218f8cab086ec8ecc218ff9a308617c2f4218519ad0862b661d90ea10c2eb5284317ad7210c2e8d48430a5d6210c257508431e1d7c10fc08570431ec56c10c7715304308137410c750d504315a36410c5a8d1043098d0b917c08613e2b0218af8b40863ffe9021c8e0b80863bb2a0218becb00863d6680218ad9bff063c32bfc185f0b7f063a229fc18be9bbf061466afc18624b3f063e668fc18ab9bdf063fe6b7c18524b5f06144297c1909fb9f061612a7c18e98b1f063f9e87c1bcb693c2bf78308015de0c3005b78309f14de0c57c5d7830bad55e0c7ffd97831ea545e0c5b75e783b74159e0c5665a78316e149e0e4705c7831e9951e0c7acd878309b341e0c7765fb8317d95ee0c5f4dbb8308334ee0c5ba5db830be156e0c74459b83151146e0c2f4deb831f335ae0c55cdab830c0b4ae0c542dcb830c4952e0c29058b83169942e0c2925f38316415ce0fbd05b3830b094ce0c2c05d383784f54e0c257593830a2144e0c74c5e3830ab158e0c2adda3830a050b97647062b32e1c18b70a87063d32) (ReplayFast.packedGroup 6 0x8014668c27c5e9a315f15a68c2e8da9a31e654a68c5e95c9a30c655268c54e589a3af514268c5625f1a31d895c68db8bdb1a31e974c68ede45d1a315e95468c7f8591a30c114468c84fde1a30b015868c2c25a1a309974868c31a5c1a3454f5068d72f581a30a594068d850dfea309575fa8c56f5bea315cd4fa8d711ddea370e50a816bd461002cf5184f8a3d462be2f75185d1add4746a2d7518b42a5d463ccee7518b27a9d47f4a2c7518af4a1d477ec2fb51909faed463fc2db518608a6d462b9eeb518580aad461612cb518634a2d468a9ef351ab30acd462f5ed3518e9ba4d462c62e35186618dbcb46a3080161a8c27c506a317c57ea8c2eb57aa31fff6ea8d07dd3aa30ba776a8fe9455aa315e966a8efd851aa31fe17aa8c30456aa30b016aa8c2c252aa30c6972a8d153d4aa31f1962a8d59850aa309b57ca8c2a3572a309f96ca8c257532a31e5d74a8c56c41019a9518bd6b254611be8951a605bc5463a7ab1518443b4546150e91518b43b85461036a1518f0db05462a36815184c3bf9463b8ebe518fa3b79463c3a9e51cb28bb94618caae518a9cb39462b468e5185a7bd9461186b6518af4b5946427e17cecb28d5a3dcca308835328c24158ca315bd4328ccbe42f9dfa518be2ae9462c4aa310ed28c243534a3084d7528de5b554a349bb6528c7d7de1c18a518b08bc9462bd2c560d928c2005a4a317c54928c2eb5c4a31da35128d2cb584a3514f4128ddafdf8a3165d5e28c5a65b8a30b014e28dd53dd8a308115628c2d8d98a31fd54628dcefde8a30c5305526d1463b22d4518f59a51461366e4518ad9a91463b66c4518be9a11461066f8518519ae1463c66d85185e9a61463e66e8518ab9aa1461816c8518f85a21462d96f0518415ac1461256d05184d5a41463ed6e0518a79a81462a16c0518ba5a01463b96ff918f75afe462ce6df918ff9a7e463a96ef91842aabe462dbab790e7c8c5fe48b9d8f918577bde46122e41f6dbc8c2005af2309f14bc8c5f15cf230bad53c8c768d8f2317ff43c8ea445f7230b455dc8c2095b72316254dc8e8c45d723169955c8dd53d97230c5945c8c7e65e7230b6359c8c56f5a7230bbd49c8c5555c7231fa951c8c2b15872308c541c8c53b5fb230b095ec8c2975bb230a494ec8e4285db23094956c8c2c059b231f5146c8c5705eb23e5915ac8efa45ab231ddf4ac8c774d57c1e5918af8a96461746c5918bffa16462bc6f9918ef1ae6462c2ed9918beba6646147ee9918567aa6463ba6c9918a9ca2646c89ef191e588ac6463a8ed1918fa3a46461036e1918a8da864616b6c1918b43a06461892fe91acc589a837d23a0e16f48f94453d230c017748c5eb55d2317ff6748f2c451d23a2917b48c7f9d6d2309d76b48c7fdd2d230b6f7348c257d4d2314cf6348c32bd0d23f0117d48d6e3575231e1d6d48c799535230c657548cb505552308696548d5cf515230a417948c30bd6523163f6948c3055252308c37148d482c9e15a291ab9eb0a46180282918af8bf247a922bc918fc0b72463b129c9185c4bb2461102ac918f4bb3246106e8c918ecbbd2462a72b4918b02b2d83a923f8914a48c7a9dc9231d775248c5bdd89230c774248c54e4e11df891cc48ae246174ed8918a9c94feb312388917448c54e55123164f6448c2d3c83ed88918600bc2462f5ab091852ab42462e2290918441b82463a8ea09185a3b02463e8e8091840dbfc461436bf118a8db7c463fd69f1184c3bbc462e36af118b4db3c463f0e8f118b43bdc461482b7118f0eb5c463bc29711a605b9c46182aa71184e0b1c4618ba871199a0bec4610d2bb11f588b6c46176e9b118461824dbd62341f75588dd5ac8685cb118486a2c46189af3118426acc462b1ad311ab9ea4c46176ee311bf4d82e7b462308016188c27c5062317c57e88c768d7a2314c56e88c73153a230b097688c2d8d5a231ecd6688c5ef51a2315137a88d1afd6a230a596a88c73552a231e4130ef794462caea5118ed7b1446f68685118486be446189ab9118ac6b64462e6e99118f77ba446ff761d70d488c5ffd9223de114488c595de2231daf5888c287da2231e1f4888c2c7dc2231dd35088ded0d82230c4d4088c2135fc2317375f08e8d843e3dde118be2a7846175aee118ed1ab8477ec2ce118b4ca3846ea9ef611862cad8463f32d61185b1a58462b7ae61185dea98462aaac6118fd4a184629dafa11852eae847d422da118ba9a684721c2502ef508c2005542317c56508c768d142317ff7908e5f8564230a3f6908c7f9d242309d77108c7fdd44230b6f6108c257d04231ddf7e08c533d782388116e08d9e3538235b8d7608fc04558231e656608c31a518232d417a08c2c0568234af16a08c5fa5282333417208c26dd482317f96208d601508230aa57c08ddafd702309496c08dd5ad30231e937408c564d50230a216408c59c4542988118bffb0383e02317ad5808c5ffda0235b8d4808c7875c02308695008c30bd8023ffe14008d5cf42c7dffe18482aff861186dfe1ae5ea7f862b46efe184e3abf863b8ecfe1840da3f863c36f7e185adadf86150ed7e1acc5920bb2fc3abe173f0ecf854fc31ea763f0c225d0fc31d777df0c5bdd77c30a0f6df0c31dd37c3db6175f0c54e4dbcdabe18bd6b2f862fda8be18467bcf862a7241ead9f0c5eb5a7c30ba349f0e4785c7c31e8351f0c260d87c315e341f0c778dfbc316175ef0c5f5dbbc316ed4ef0c7d8ddbc30acf56f0cf8859bc3153946f0d913debc31d475af0c5d1dabc3081b4af0c786dcbc31feb52f0c216d8bc30b5b42f0c771df3c3598b5cf0fa785b3c30c4d4cf0f4784f375e9e18551aa7864d66c9e1a4e4a27867402f1e1849fac7864eced1e1d1b0876db23c30c0170f0c57c543c3d8e160f0e9b8503c317617f70c7d857dc316816f70c2e9d3dc315397770c77f55dc3644f6770d4fed1dc33d7d7b70c2f656dc31d476b70c7b152dc3081b7370c7f6c3c31a6e18be2b1b87a1c286e18af8beb861746bae1c570b6b862e9a9ae185a7bab862a72)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf0f184a9ac3c61186d0f18abea43c610bae0f18409a83c618f2c0f18609a03c63ea2ff718bb8afdc615f2df718ee1a7dc78ee2ef718be9abdc611e6cf7184a4a3dc6713af7718eb9addc63ee6d7718419a5dc62a66e7718af5a9dc615d6488ee3b8c768d0ee31f6b7db8c27ac911dbb7185d6b6dc7e6e29b718a76badc6177aab718534b2dc6e65e8b71df9087c63e6e3080159b8c2eb5a6e315e949b8c84fdc6e31f1951b8c5e9d86e30c6941b8c5975fae31e5d5eb8c2c05bae30bd34eb8c7f4ddae30c3356b8c58cd9ae317d346b8c20cdeae30a335ab8c78cdaae3090b4ab8c572dcae3088b52b8c5e2d8ae31ecb42b8c53adf2e31e8b5cb8edc85b2e308554cb8c5ce5d2e3097954b8c2b6592e3086744b8c2e65e2e34f0b58b8c771da2e30bc748b8c786dc2e3151b50b8c2a1d82e3268140b8c73edfce31dad5f38c5655bce31ccd4f38c7b9439a9ee7185d6ab9c6427ece718aaea39c6d80614ecfb38c30056ce315f16b38c5eb52ce30ba37338c7d354ce314cd6338c7f8d0ce30ae77d38c5d5d74e30bef6d38c262534e31ee37538c237d54e34c0b6538d5a3d14e38eb17938c221d64e30a876938c799524e309a57138c54e544e31d916138c206d04e31e1b7e38c9c2578e30be16e38c7fad38e3085b7638c7f6d58e316bb6638c2eed18e315fb7a38c261d68e30ac76a38c53ed28e31dc77238d2bc548e315356238dd91d08e322b77c38c787570e309a36c38c568d30e315217438c5c8d50e308c36438c586510e31fb122cb7c1c6175ab0718f7cb41c618ca90718532b81c63d4aa071e7d8b01c611be8071b953bfec62c0abfb18482b7ec6123a9fb18597bbec62f9eafb1d668853b39f630c0147d8c5eb5ef63a7b15bd8c7395af630ae54bd8c595dcf631daf354769ec73762c7b18fafa1ec6106efbb18577aeec6122edbb1c758a32c33763160575d8c24155763f1b165d8c57c517630ba379d8f76c56763d9b169d8c7a15276315cf71d8c24bd4763213f61d8c5ba507631ee97ed8c593d7b631dfd3026776c6175a9db184cbbb6c63b2eadb18434b36c6427e8db18aaebd6c63dd2b5b18a76b56c6e89e95b18f4bb96c6177aa5b1b997b16c63e6a85b1a1a9be6c63bfab9b18e668e803b3639cb14cd8c5e9dd363086754d8c84fd93631ee944d8d4fec174df1b184f8ac6c6175ad1b18ed1a46c6129ae1b185e7a86c63a5ec1b18434a06c6427efeb18aaeafac63dd2deb18a76a7ac6177aeeb1b997abac68f1eceb18f9a90d4b1d631eb37b58c26cd6d6315b36b58c76cd2d6317d37358c20cd4d630a336358c78cd0d630bd37d58c7ccd75631fb36d58c55cd35630c0b7558c7c2d556316cb6558c5f2d1563082b7958c24ad65631f6b6958c53cd2563150b7158c5d2d45631dcb6158c7bad056316737e58c7cad79631d4b6e58c5fadac619cb1da58bb2c62a16acb18419b32c613668cb1c3a09fcbbe9630ad105806d2c6175ad4b1c9b0a52c629dae4b1d568a92c63e6ac4b1aa47a12c6a29ef8b18f59ae2c61366d8b18ad9a62c63b66e8b1ba85aa2c62fa6c8b18419a22c61466f0b18f19ac2c617a6d0b18f99a42c63f66e0b18605a82c63e16c0b18b65a02c62f96ff318415afcc61256df318fb5a7cc629e6ef318ba5abcc63b96cf318f75a3cc62ce6f7318f95adcc63a96d7318bf5a9cc32e6309f17398c7424ee1da73185d6b1cc7b4a28731c198becc7ac62bb318f53b6cc6112e9b318ebbbacc62deeab3185fbb2cc63c1e8b318e9ebccc74662b3318482b4cc614ee9331c9b0b8cc6a3be213ed198ca4b586631e653e5360cc61802fd318af8af4c62f5add3185d1a74c614aaed31860eab4c63d06cd3184c1a34c613c6f5318af1ad4c63bc6d5318b0ba54c62faee5318b76a94c63ec6c531849fa14c63a7af9318551ae4c6138ed9318ae3a64c63b8ee93185e3aa4c61036c931850da24c63c36f1318a8dac4c616b6d13185bda44c63c8ee1318543a84c62e8ec1318e7da04c6b316fe3184beaf8c63b5ade318ad6a78c62a06ee318b96ab8c6186ace318624a38c62b2af6318bcaad8c63b9a36eceb18c20052c630bad7318c5eb54c63ec316318c7fb50c630be77d18c5b5d74630c5f6d18eaf85346341eb7518c20fd546317596518c799514630c657918c74f564632fa96918c7add246393617118c53b5446315e96118d598504630c697e18dc17578630b016e18c7cd538631fe15a287b0c7e862ac318b2bb30c63b5e8c31b3f387c7be86317c55a18c768da86317ff4a18c7ffdc863c3d15218c793588631ce74218c2d5df063086f5c18c218db06316634c18c7d7dd06314d35418c74f59063c0314418c7be5e06316055818c2415a0630aa54818c74bdc0630bcf5018c5d149099c03185d6a00c726c2ffd18a76aff4614badfd1fbe8a7f463ccaefd18a9cabf463a9ecfd1b82ea3f463e6a7f2efbe8c5f156fa317ad6be8c2e8d2fa35ffb73e8ff7454fa3600f63e8c786d0fa308b77de8c761d77a31dc76de8c5fe537a31e1d75e8c568d57a30aa565e8d529d17a31d4379e8c567567a30b4569e8c76b527a315ad71e8cecb547a36b9f040970f47f3a283d18f9ab7743fba315f15ee8c2a1c9fedddd18be2a7746175aedd1c9b0ab74629dacdd1d928a3746104af5d1c528ad7462d32d5d18e8c87e632ba3083772e8c2bbd4ba3091762e8c2edd0ba30ca912c47e746175ab9d1842ab674726c299d18a76ba74614baa9d1d4a8b2747e3a289d1841ba3e43e3a315f158e8c2e8da3a31d3d48e8f3345c3a392d150e8feb4583a30c8540e8c2a15fda316855f68c7a15bda31e674f68c3225dda31e895768c738d9da346f54768ede45eda30be15b68d59edada3164f4b68c57a5cda3213f5368c573d8da309054368da2bd5ea1fad1d568aeb462be2dad1a0fba6b46fc4eead1844494c9b55a30a656568c581515a309057968dfcbd65a308676968eb3442f4d92d18600b8b462be2a2d18ec4b0b46110282d18f84bf34796c2bcd18b02b7346120a9cd18ecbbb346132eacd185f4884fb99a3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17c57da4c5ffd769385896da4c54e536930ba775a4c7f85569317f965a4e4d851693f371041e7cd263fc2b349bad9b4d2616029349c850b8d2618d252dcd1a4c24358693796d41a4d26edfa9386897d446f5263d6add498be2a7527bd12ed498f14ab5262a52cd498e94a3526144af549bcb6ad5270662d549e2a4a55263c1ee549a8c5a95262a0a0a36e2a4e46250a9389497ca4c7c7d729308376ca4c2bbd3293091774a4e574552930bb764a4c3194b41d89498e9ebc5278292b1498e82b45262cce91498bcbb8526135ea149b5969073b8293c44940a4c7cd5fc93fc495f24fe925bc931e674f24c7e5ddc93086f5724c74dd9c9349eb4724c5415ec9315735b24ce075ac9317d34b24c786dcc931eb35324c79ed8c9370a34324cc42c6e41fa49f524ae92639ceda4985aba6926d65a08b6f524d27ad549315736524c5dcd149317d37924c78cd64931eb36924c242d24931e0b7124c5e4544936deb6124c58450493169930977f1261802bc498bd6b712639ca9c498572bb1262caeac498ed7b31263bde8c4985f7bd1262e6eb449af47b512693d694499885b91262ae6a449b051971e38893b8494224c595df0931daf3da16e127af12d849f024a612610dee849a4f5aa1262ae6c8498eb9a21262fa6f0498419ac1263d66d0498485a41261116db88f024ede25409315056024efe2500931ce77fc4c2d5cb0c5bf89a4f5b7e262ae69f898eb9bbe262fa6af898419b3e263d668f898485bde261116dd88dbc4c745dcb11d7898af8a5e261746e7898ff1a9e2615cec7898baba1e261312fb89865baee262a0a2708edc4c57c537130bad75c4c2e8d5713dd8965c4c321517130a8579c4c799d67131f9769c4c7a2527131d3771c4c541547132c4361c4e4d85071315397ec4cc42d7b13b18936a07762618029d898af8bb627ab12ad898aa8b36263aa28d898e8bbd6262a0ab589fbf882bc3ab13a5894ac4c5415cb1308a73f97696273312c589bf97a16261802f9898af8ae6263e02d9898444b2d8333130bad74c4c54e553137f2f64c4c2e9d1313936178c4d71e5631314ed68c4c5a44ac3991898bd6b86263fdaa18985f3b06262dae8189a0f5bfa263d6ebe8986328bea3bd1397314f44e97c5dd130c515744c76459d131f354744c2f85ed13fc895b44c2435ad1379bb4b44de5b5cd1349bb5344e1a258d137dab7d4461a26109a1e0efd44c5f157513084d6d44c7d7d35131f1f7544c20dd551308df6544c2bbd151309177944f8a2565134cbb6944c54e5251382890b6778a263ccaa289acc5b0a272ec240aec144c5fe4f0f5fc89c198af2276912dc89f844a72263c9aec898e73ab22616aecc898437a32263bdef489862f907db69131ea76a44c225d29131d777244c5bdd49130bf76244c783d09131d3d7c44e8cc571130c656c44c5815311309057444dc23d511316776444c29dd1113f761063b7c2262f8ab0898bd6b422617469089f584b82263fdaa089855eb02262d7a808985f3bfc262daebf09d5f0b7c2683d69f09841fbbc263a7aaf098f32b3c2618ca8f098a81bdc265f52b7098ba3b5c263d6e97098bfcb9c263c36a709f738b1c263b8e87098417bec262b46bb098661b6c263d3e9b098e869e1ebd613fd095584e2c25961308df44e862c262be2f309f184acc261092d3098e9ea4c27e0e29d08f184f0c2546131d3d783870c27581283098e9ebd9c3fa1316575e84c76bdba1357e70f8f674262be2ed0985d1ab42614aacd09d604a3426190af5098542ad4263d0ad5098f33a54263f2ee5098644a942639c6c5098577a14263a7af909f604ae4276412d9098a9ca64262c9ee9098ff0aa4261822c909f304a24263a6ef1099c0eac426e8bad1098f0da44262b46e1098f7da842617f6c1098583a0426150efe098ba3af82618aade09bb23a78263b5aee098ad6ab8263f9ace09b463a38263e86f60985baad8261036d609a9d3a58263ef62d04f304c20054c1317c56304c2eb50c1317f97d04db00d7413ee716d04c53b5341315e97504d598554131fa96504c31a5141343437904dcaec1601b209852ab48263aca9209bf13b88262cf6a20984bdb08263b5a8209850dbf0262a36bc098e83b70263e8e9c09ad6387f33d8131e6534576b0277012cc098ad2a30263f4af4098f32ad0261952d4098454a5027f012e409b373a90263a7ac4098e8ba1026114e7ca6fc04c20ddef21b809f404b6026106e9809848b9fcbbd0130c015404c57c5901317c54404c74f5e013edf15804c5545a0131d514804c2d45c01308815004c7c258013cb614004c5e95ffe315395ff8c7a5dbfe31fe14ff8c3045dfe3f7f157f8c2bc59fe31d1747f8c5fe537e1f7f18b2dadfc612b6d7f18eada5fc61036e7f18f0da9fc61636c7f18fe3a1fc6150efbf18be3aefc63b5adbf1e3b0856b337e3080175f8c2eb557e3ee7165f8db00d17e3099779f8c53b567e315e969f8d598527e31fa971f8c31a547e30bb961f8c2c0507e315bb7ef8dcaed7be30a1b6ef8c255d3be315c729e77b7c61802adf18af8b37c6fe5e8df18f80bd7c61112b5f1e5b0b57c6134a95f18bd2b97c62a72def0d2f8c7acd8be309b342f8c56cdf3e31db35cf8c5f4db3e308334cf8c28cdd3e31e3354f8c2f4d93e31f3344f8c7ecde3e3157358f8c302da3e31f0b48f8c5b2dc3e317cb50f8c20ad83e3092b40f8c7dadfde314f35f78c542dde61def18600a7bc62be2eef18be2abbc62f5acef18ed1a3bc61746f6f1bf97adbc62ec2d6f18470a5bc62d02e6f185d3a9bc71d62c6f18ec8a1bc63fc2faf18608aebc776e2daf18f92a6bc6104aeaf18bfcaabc613f2caf18efca2bc6114ef2f18433acbc62f4ed2f1a785a4bc6138ee2f18ae3a8bc63b8ec2f185e3a0bc61036fcf1850daf3c63c36dcf18a8da73c63fb6ecf185ddab3c62bf6ccf184c3a33c63f8ef4f18addad3c63c8ed4f18543a53c62e8ee4f19340a93c639f6c4f1bb23a13c63b5af8f18ad6ae3c6bae6d8f19d3fa63c62b2ae8f18bcaaa3c62c32c8f18e66a23c6105a) (ReplayFast.packedGroup 6 0xed698ff9ab5a62fa6cd698419a35a61466f56985e9ad5a62ae6d5698605a55a61356e5698599a95a629e6c5698a85a15a62b66f969c734ae5a63d4ed969844ba65a62aeee9698ebbaa5a615eec9698b7ba25a617eef1698507ac5a63c1ed169c344a45a73652e1698f5aa85a63a7ac1698628a05a63b22fe69d198af9a6ab1ade698632a79a62a0aee69b227ab9a6146ece69d6d4831db1cd317c57b34ee9a56cd3090d6b34ddc6d2cd379bb7334de5b54cd349bb6334c74a50cd30c517d34c5cd58d11ba698bd6b69a617469a69ec54ba9a748d2aa698ff6b29a6157a8a698b5ebc9a617c6b2698bf1b49a617ce92698b6bb89a63cdea269862fb09a611c68269841fbf1a7ca52bc698f5ab71a63a7a9c698628bb1a63b22ac69d5f0b31a683d68c698a81bd1a63ccab4698632b51a62e8e94698f0db91a75b52a428d234c5f1588d3d0694234c78a5f0d315295c34c74a5b0d3e8694c34c7ad590d1e86984d7aa1a63bde49eae434e14a510d31f357834e8ca560d316110bc8741a72e6290698628b81a63b22a0698b9ab01a63e6a8069fe84bfea617c2bfa9f3d4b7ea62b4a9fa98fd2bbea614caafa98f32b3ea619528fa98454bdea6ad1eb7a9c4e8b5ea693ce97a9f604a9023cf5315f153d4c2e8d8f53e2c943d4ec4a5f75389d15dd4c74f5b75385a94dd4f2ea5d7530a8555d4c7a15cd91cba98600a2ea62be2f3a9fed4acea683eed3a98440a4ea63e12e3a9d6d4a8ea62d32c3a98f4ba0ea705c21f98fed4f76a57b53ada905d3776a62a729da9bdd7bb6a63d4a53fad6d4c20059b5309f146d4c3045eb531fe15ad4c2c25ab530b014ad4c31a5cb5308d152d4c29658b531e550ea0616a61002f9a984f8ae6a62be2d9a985d1a66a614aae9a98e9eaa6a77552c9a98642a26a6150af1a98f42ac6a63cced1a98fcba46a61912e1a98e71a86a63a6ec1a9ba2ea06a62a0afea9d904afaa62b46dea99c0ea7aa66216eea98f0dabaa61822cea98ff0a3aa6160ef6a98543adaa61612d6a98580a5aa63b5ae6a98e66a9aa63f9ac6a984a4a1aa61986faa984e88573b755308016d54c27c535530bad7554c2e8d5553b7896554c54151553f7f17954fe2a565537f2f6954e16252553310b7154c304545531fe16154e4d8505530b097e54c2c05795314ed6e54d153d39530c697654c297559531f676654c296519535c477a54d8b3d695315bd6a54c786d295315037254c2a1d49530c276254c27f5095328770ed67e2a61802b8a9c1e4857c3b1531eb54198662a62f8ae8a9dea4aa2a61356c8a98ad5a22a63b56f0a985d5ac2a62f56d0a98be9a42a61066e0a98519a82a63c66c0a98a99a02a63d66ff298479afca61216df298595a7ca63f56ef298439abca62a56cf2985b9a3ca61856f7298499adca7c252d7298f14a5ca62a52e7298e94a9ca6f2dac729f294a1ca73652fb29d594aeca63ededb298eaf927ab365315777594c2bdc93d5ab29ca94b2ca63e6a8b298bc8bcca62c22b3298f5ab4ca74652932984d7b8ca7f8921f1ed194fe4a58653f5294194c7415fa5316675e94c5e5dba5341cf4e94c73bdda530a4f5694c54159a53310b4694c74f4959df529a4f5ad4a610ded529fd2487d7b2a530cb56294794a63cdea529862f927ab8a53b9294294fa4a5f253d789046f6e4a6135ed9298f8fa64a7fa12fc48f494ec4a5525349eb6494c7415125316677894c5e5cfe5db1298e73b44a616ae912984379fcbbc25397315094c314582531d914094c5cd5fc531f355f14c2f85bc53e6294f14e98a5dc531e4d5714c739d9c530b574714c2bddec53086f5b14c77bdac530c5f4b14e8d2483ede629bcdda0cc34c5308016314c27c50c5317ad7d14c2e8d745384296d14c7fb53453081d7514c2af5545316bd6514c2f8d145317e37914c2f9d645316d76914c238d2453abe17114d07ad4453083f6114c213504531d3d7e14c304578531fe16e14c799538530c657614c540d58530b096614c2c05185317477a14e428568530c696a14c786d28531f597214d598548531eb76214cc6a45d418429d1a4be0a7fa12b829da44b60a7a3929829f164ba0a61002a8298af8b20a617468829852abc0a75792b0298642b40a6150a90298f42b80a63ccea0298fcbb00a6191280298e71bff2615debfc98e9bb7f263a7a9fc98654bbf262a0aafc9d904b3f26e8ba8fc99c0ebdf266216b7c9bad9b5f262b4697c98f0db9f263fc2a7c98583b1f26150e87c98580bef263b5abbc9c850b6f263f9a9bc98facbaf2619866dc6d5e4fe02597930c0145e4c57c5e7931d3d59e4ea725a793b78949e4c5415c793f7f151e4ef72587937f2f41e4c5545fb931d5105786f7261002ddc98be2a7726175aedc98bffab7263ffecdc9c2c4a37266216f5c98608ad7263fc2d5c9c9b0a5726eb66e5c98580a97272142c5c9a2a7a172618d2f9c98facae726136ad9c98546a67263e32e9c9dca8820f353930a6564e4c799513930ca978e4e162563931d173e537472614e291c9f764b87262b4aa1c98fd2b072614ca81c98f32bfb261152bec9a7d7b7b2693ce9ec9b7d7be023dd9315f15764c2e8d9d93e2c94764fe325ed930a855b64c7a15ad930aef4b64c74f5cd9386c95364c593d8d9315392b3d61b261002fac984f8aeb261822dac98ff0a6b261612eac98580aab26ead6cac98468a2b261292f2c98aaaacb2614b2d2c98fd4a4b262ad24342f164c200545930c016164c57c505930ba37e64c7d35799314cd6e64c2b9d399317577664d302d599308876664c206d19931feb7a64c57ed69930b356a64c54d529931dfd7264c7c5549930b4f6264c290509931fe11b887e3261002b8c98600b63262be298c98be2ba327f012a8c98e9eb23273e9288c9a0fbbc3261102b0c98f84b4327019290c9e5b0b83262a72a0c98f4bb03262ff2f348c064c5ffdfe930c655fa4e4d85be9392d1041e67d261802ef498af8abd263ec2cf49c3a4a3d2618caf7498f52add262c0ad7498482a5d26acf6e7498433a9d262f4ec749fbb082e9b0e93))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1b6cacc786d32b3151b74acc2c6d52b3093b64acc7ded12b3160778acc541d62b3088768acc591d22b31d4770acc271d42b31dfb60acc586d02b30c077f2cc761d7cb31e3b6f2cc27ed3cb31627772cd73c55cb309a3672cc568d1cb3562f7b2cc267d6cb31d0d6b2cde21d2cb36b15732ced1454cb30be1632cc5fe50cb389197d2cd8f3d74b371076d2ce4d8534b3dde90a677a96794b2aa598f9a94cbb94b30801452cc5f15e4b30bad592cc5ffda4b31711492cd9e35c4b35b8d512cdb8bd84b32d41412cd73c5f8b34af15e2cccd05b8b309b74e2cc74a5d8b317f9562ced14598b30be1462ce7465e8b317a55a2cc3195a8b3d3194a2cc2ce5c8b31759522cd1dc588b3bb99422cc242df0b3150b5c2cc742db0b3170b4c2cc5f4dd0b30833542cc28cd90b31533442cc2f4de0b31573582cc5b2da0b309ab482cc5fcdc0b31733502cc2f2d80b30855402cf1e65ff3314ed5fccc2ef5bf330a694fccdccbddf331cd557ccc7c659f331ccd47ccc2f05ef331dad5bccc2c05af3308874bccc2a1dcf33081b53ccc786c825dc7998bd6a1e6614bafb99d94c87873773309f16dccc2eb5373317ad75ccc5ffd5733936165ccf666517330bd379ccc30cd6733093369ccc5f4d27330a3371ccc54cd47330c7361ccc582d073317ab7eccc5a657b3314ed6eccc7e653b330a5d76ccc7ea55b33086966ccc78751b338a997accc30bd6b33099f6accc230d2b3372bb72ccc568d4b3314c962ccc571d0b331e717cccc286d73331f514b4c766661802999985d6ba6662f5aa9998bffb2667c13289998a76bc66614bab1998f0eb4666c9c69199c54cb8666133ea199f34cb0666e9fe8199ab30bfa66427ebe998634b7a66185e9e999410bba661186ae998ae0b3a662b468e998520bda662b8eb6998ba0b5a66143696998add831e3cd330bf3534cc5fcd8d3317d3434cc20cdf5330c0b5d4cc53cdb53316994d4cdd5add5331f99554cdd53d95330c692c0262a6696c6f29998e698b3b65330801694cc5ffd253374ff714cd59854533213f614cf126505330c697e4cc30bd793308f36e4cc53cd39332821764cc230d593317d3664cc20cd19331dc17a4cc568d6933751b6a4cc29cd29331e71724cc271d49331cd1684c712662ffe8499ab30be266427eb8998634b6266185e98999410ba2661186a8998bf0b22662b4688999f00bc266138eb099bab5b426610369099b4638267bc1330c01504cc5eb5813317ff404cc26adfe331dab5f8cc5f4dbe330a334f8cc23cdde331fab578cc2dcd9e33160b478cc5a65ee331f995b8cc31a5ae3328214b8cc5705ce3317e1538cc29058e333e01438cc2305f633083d5d8cdd5adb63315954d8cc2975d633099f558cc2c5596331e1d458cd2d8de6331f43598cd230cbe85d319845da4c661976e319855da8c661036c3198f0da0c662a36fd198fe3af4663b8edd198b43aefc33a330801768ce24655a339361668ceefa51a331fe17a8cfe4656a330b016a8cc31a52a331f99728cc7d654a33efe9628cd59850a3321390ab97e46617a6b9198619b64662fa699198519ba46617e6a91985b9b24673ec2a818c48cc2005e23309f1588cc5f15a2330bad488cc5eb5c2331da3508cc5ffd82331fff408cc242dfc33150b5f0cc742dbc330b0b4f0cc5f4ddc330833570cc28cd9c331e33470cc2f4dec330ab35b0cc26adac3317f34b0cc252dcc331733530cc2aad8c33a419430cc533df433cc195d0cc53b5b433091d4d0cc2ef5d4330a69550cdccbd94331e1d450cd5985e4334353590cc5ff5a4331715490cc5ba5c4330bc1510cd3b4584331e11410cc2c05f8330b455e0cc77c5b8331d414e0cc2a95d83316d1560cc584c1399cc1985d6a30662f5af4198bffad06614bad4198f0ea5067ffc2e419fcf4830bb48330801620cc2eb508331fe17c0cdb00d70330b016c0cc53b530330c69740cc57a4acc1a81985d6b20662ffe8819c9b0bc06777d2b0198608b40663fc29019cbf4b806629daa019852eb00662bd28019f7f4bffa6e576bfe984cfb7fa696c69fe999f09a31bdfd3080157f4eb6a59fd30b0147f4c2ccdefd30c695bf4c20cdafd317f32b3065fa61356e7e98bd5a9fa62fa6c7e98a99a1fa63a66fbe98499ab6a377d317ad6df4c5ffd37d314cf75f4f77a557d309ab65f4c76ad17d317d379f4c28cd67d31fab69f4c582d27d3169971f4c7e6547d3086961f4c30bd07d3083d7ef4c29757bd3ffe10f0e777a6175a9de98bd6bb7a62ffeade98a76b37a614ba8de98f0ebd7a7ffc2b5e98617b57a610d295e98fccb97a62d32a5e98605b17a62fa685e985f9be7a62aba213edcf4c2005b3d309f14cf4c5f15d3d30bad54f4c768d93d31fff44f4ed3a5e3d3e76958f4c5985a3d3096148f4c5585c3d31d6150f4c242583d3150940f4c2c9dfdd30aa75f74c299dbdd315674f74c539dddd316e75774c579d9dd30c174774c785dedd31eb55b74c2135add31d3d4b74f03a5cdd36b2d5374c7c9d8dd31d294374c7645f5d31eb35d74c26cdb5d31db34d74c5f4dd5d308335574c78cd95d317cb4574c26ade5d31f6b5974c542da5d31d4b4974dd53dc5d30c595174c2d8d85d30bbd4174c53b5f9d341f75e74c5f15b9d31da34e74c7cd5d9d31d7d5674c5f5599d30c534674c564de9d317f905526d3a61002d4e984f8a53a63ffee4e98528a93a62ca2c4e98f28a13a62e4ef8e98b8bae3a6172ed8e9862ba63a63aaee8e98fabaa3a639aec8e98eeba23a63faef0e98f5aac3a6109ad0e98e9ea43a7eed2e0e9a0fba83a701d2c0e98532b0cc301d36b2d7fb4c545d7ed317c56fb4c7cd53ed30c5177b4c56cd5ed30a3367b4c59cd1ed317f90f387dda62f8ab7698f14b5da63a529769b5968545bced317c553b4c7ffd8ed3bd6943b4c737df6d31edf5db4c7b9db6d308d74db4c27ddd6d30c6f55b4c29bd96d31fef45b4c5e7de6d31f9f59b4c277da6d3836149b4c74f5c6d31e2951b4c74a586d30ab741b4de5b5fad30ab543906f5a73152dd6985f9a75a62fe6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6798639b59e63ae29679d4e4b99e76f12a679b596b19e62a0a8679fbf8be2a3f4f308015d3cc27c5b4f315734d3cc302dd4f3751b553cc2c2594f31541453cc3045e4f31699593cc2165a4f3150b493cc20cdc4f30a73513cc75c51f71c27984f8a09e63b46fc79e43caf1e62fa6dc798ab9a71e615e6ec798605ab1e63ed6cc798584a31e616c6f479abfcad1e61002d4798fffa51e6ea36e4798608a91e62a82c47984a0a11e63bcaf8798b4cae1e610b2d8798a85a61e61066e8798539aa1e62e56ffb8e43cc200510f31fff783cc7acd60f30c73683cc2d2d20f30b2b703cc764540f3bfb9603cc250500f31de57fdcc79c41519bfb98400b7ee616029fb98bf2bbee63fc2afb9863ab3ee63ce28fb9d4e4bdee76f12b7b9b596b5ee62a0a97b998858a10bcf73080153dcc2eb58f7317a743dcc2415f77385895ddcc54e5b7730ba74ddcc57a5d7736cf355dcc7c6597731d9945dcc5505e773165d59dcc2b65a7730b0149dcc7c2dc7731fe142dc68ee61002c3b985d6a0ee77372fdb98bd3af6e6120addb9c2c4a76e62a72edb985d3ab6e62bd2cdb9b679a36e63e32f5b98eccad6e62a82d5b98b2ea56e615b2e5b98580a96e63e16c5b98ee0a16e62fa6f9b98f5987643737308016cdcc27c533731da374dcfdae5537394b964dcc2c251373157378dcc75cd63731f7368dcc5f4d2373083370dcc54cd43731eb360dcc5acd037315eb7f5cc2bad7d731d916f5cc2d8d3d731dc1775cc78455d730b7d675cc308d1d7309f505297dae7ad72b6b98e9ea52e3ad7308014b5cc27c5cd731da3535cc2c258d731573435cc75cdf5730b735d5cc7dcdb57317d34d5cc20cdd5730a33555cc54cd95731eb3455cc31cde573090b595cc5acda5730873495cc5e2dc573168b515cc2bad85731d91415cc5ce5f9730b635e5cc7705b9731e114e5cc2c05d9731541565cc250599730859465cc2dc5e9731f595a5cc56c5a9730c2304bc652e613e2e4b98a64a92e63b22c4b98f59a12e62fa6f8b98f85ae2e683eed8b984cba62e6120ae8b9ebb0ae363517317ff645cc7935117308e7785cc739d61730b57685cc2bdd2173086f705cc77bd41730c5f605cc797d01731d5f4b147fce61002bf398628b7ce63d669f3984d9bbce62b66af398be9b3ce610668f398519bdce617a6b7398f99b5ce62ae697398579b9ce61816a7398b65b1ce62f96873984d5bece63ed6bb3984f5b6ce62a169b398ba5bace63b96ab398655b2ce62ce68b398ff9bcce6e64eb339fdecb4ce76a7293398486b8ce6f2daa339a4ddb0ce705b2833985b8bf4e63ae2bd398458b74e62da29d39deecbb4e611ce0b00d69cc7ffd9a7316e7469cc7d5dea73179f41b06d4e61002d53984f8a54e6175ae5398ed1a94e62ffec539f01ca14e77872f9398f26ae4e6129ad9398aa6a64e6169ae9398473aa4e639cec93985aba24e615eef1398437ac4e63bded139862fa44e63cbee1398eafa84e63ebec13985e7a04e7e1b2fe398faaaf8e63d6ade398e9ea78e6120aee398adeab8e6177ace39e074a38e629daf639b596ad8e614bad639845ba58e7a472e639fd1ca98e63ce2c639863aa18e6128217e4fd1cc7855747308016d1cc575534731dd5751cc55f554731dc1651cc540d14730b01791cd711d64731de5044f748e61002923985b8b88e63ae2a23984a0b08e6160282398ee0bf0e61042a0d8de1cc2005b87309f14e1cc2eb5d8731da3561cc2d8d98738439461cc2585e87315615a1cc7585a873c4394a1cc53b5c8731d7d521cddafc17a9c439bf2782eb3087308017c1cc27c570730bad6c1cc2c2530731e2d741cc2845507315c9641cf9b0510731d7d781cc7df5607314ed681cc5a652073764f706c780e61002a03984f8b00e62ffe80398528bff662ca2bfd98f28b7f662e4e9fd98b8bbbf66172eafd9862bb3f663aae8fd98e6bbdf663daeb7d98eebb5f663fae97d98f38b9f663d6aa7d98e9eb1f662a2e87d9e0749acb3f7b31da35decc7ffdb7b3bad94decc2d8dd7b3d3d955ecc5c9d97b30b9745ecc755de7b31f5759ece2b643fadd3d98fffa4f67dbb2e3d98486a8f66f2dac3d98eb8a0f677bb2fdd98b73a0d837bb349bb6eecdfeed3bb3084d0f0b7b76613e2add985d6b37674bb28dd9842abd7661612b5d9e8ecb576611aa95d985deb97679db214ecd2ecc5ffd8bb31fff42ecc5985f3b30b275cecc2a9db3b30a674cecc559dd3b314e754ecc5b9d93b315e744ecc5f9de3b30c1758ecc32d483edd1d984f8a47661612e1d9e76ca8766175ac1d98fffa076629dafed9a4c7afb66177aded98af2a7b662fc2eed984e68a4535db31e6738c673b6610028ed984f8bdb66175ab6d984aeb5b662cba96d98aaeb9b663cbaa6d9a8a7b1b6614a686d98580beb66ea3692d8dd6cc7ffdb5b31e4d4d6cc739dd5b3086f556cc5e7d95b31f5f456cc2134dc5df2d98ec6acb66b71ad2d9a461b8b6325b30ac9051078b66ab1aa2d9f26c93c8b85b3089553ac60b663faefcd98400af36613e2dcd98be2a73663ffeecd98b28ab3663ca2ccd98faba3366149af4d98a8bad3663a52d4d9b85c825c329b373273e6779366d7e617acd26cc29c589b349e73d0b61366ea9ef8d9c46c82d8b71b31e976c6cc54e531b342af38277a3662f8aa8d98f14b23663a528d88c46cc30b414a5f0d984f8ac3663b46d0d984a6a4366169a14d4f06cc5ac41601a0d984f8b03663b4680d98aa6bfd66169a1dd4dfacc27c5beb317c54facc768ddeb30b6357acc2c259eb3094947acc5955eeb315d55bacc564de8a1d7598be2a5d6616fae7598e62827634eb317ff63acc7ffd0eb3b9e97dacc28fd76b317e76dacc7f9d36b31ed775acc275d56b31ff765acc75bd16b30b6f79acc787d66b31e5f69acc257d26b31ddf71acc2b7d46b3163f61acd1fad06b30cb57eacc5f157ab317ff6eacfa9653ab31e2976acc7e955ab30a6566acc79951ab30ca97aacc22a56ab3598b6aacc26dd2ab30b5b72acc5d6d4ab31f5b62acc236d0ab314db7cacc206d72b3) (ReplayFast.packedGroup 6 0x1feb5122c2d6d848b15fb4122c256df88b16875e22c76b5b88b15ad4e22dd535d88b082d5622c5cb5988b5a4b0f5b6311613e2f4458af8ad1163b46d44585d1a5117fa12e445e1c2a91161092c4458542a11163d0af8458f33ae1163f2ed8458ebba61161912e8458e71aa11615dec8458ae7a21163a7af0458482ac117d812d045cdc2a41172f0ae0458e9ba81171f0ac0458ec8a01163d66ff858be9afe162ae6df858579a7e163ed6ef858584abe1616c6cf858b9895fe31f0b09f17bc2c2f856f0bc6c96bc2edfe42c9d9785852ab9e16e8baa7859c0eb1e162b4687858f0dbee161986bb858583b6e16150e366ecdc2c27c5d70b0bd355c2c30cd970b17d345c2c28cde70b1eb359c2c2dcda70b1d9149c2c2c25c70b0be151c2c30454d91c385e6c2a0e163d4efd85844baf6162deedd858f07a761614eeed858e9eab616120aa330e6c2c27c51b0bc9857ac2c237d6b0b4c0b6ac2c5f3d2b0bfe0572c2c24154b0b0bd362c2c30cd0b0b7e277cc2c5f4d730b0a336cc2c54e5330b1eb374c2c2dcd530b7d7d05a77261613e28985c4e8bc617fc0ab18585e9b4616186691858e9eb86162fa6a1858519b06163d66818585b9bfa163b22be858584b7a1618229e85dffcbba1683eeae858bd3b3a16174e8e858482bda162a728588db42c5ffdad0b8331051f65a161002e6858bffa9a17fc0ac6858ff3a1a1613aefa8584afaea16185eda85adc6a6a16cf1aea858482aaa16b9e2ca85f682a2a162fa6f2858f59aca161766d2858639a4a1617e6e2858485a8a161696c2858ae5a0a163f56fc858ec8af21617c2dc85cd82a7217760aec8584dbab2163ce2cc858eb8a3217a90af485f782ad216e65ec638ea42c5eb5290b17ff7242c2325490b0c116242c5f85090b14cf7c42ca085710b0c696c42c5b45310b1f197442c267d510b16e96442dd3fd110b0cc37842c20f5610b15a36842c2475210b764f7042c271d410bc9056042c7875010b08997f82c206d7e0b1dc56f82c2ff53e0b0b3b041c7bc161002af0584f8b3c1616128f058eb9bdc1616e6b7058bb9b5c16106697058519b9c163c66a7058b59b1c163b56870584e5bec174832e804dd82c32a5b60b2d41242e66c161002eb0584f8aac16175acb058ee0a2c162992f3059410acc161612d3058634a4c1616e6e3058f8ca8c161466c3058aaea0c163b56fd058a76af417fef2dd05ada7a7416177abf20f682c27c55a0b1da36682c5ffd1a0b15737a82c2a2d6a0b0b8b6a82c7dad2a0b0b097282c5ce54a0b0b636282c23250a0b16937c82f2415720b09a36c82d3c2d320b1dc37482c32bd520b1eb10abc72416138e89058ae3bc4163b8eb105840db4416143691058f0db841616b6a105b2e9b0416150e8105acc5876b3fc0b0c015f02c2955bc0b1d3d4f02ee3e5dc0b92055702c2b9d9c0b17574702d302dec0b17cf5b02e35e5ac0b08874b02c321dcc0b0a875302c24158c0b081b4302c286df40b1e1b5d02c7fadb40b09874d02c2dedd40b14fb5502c771d940b4af14502c568de40b08c15902c330da40b08c3050a6481613e2e2058ed1a881797f2c205fa02a08163b22fc058f59af0162fa6dc058ab9a701615e6ec058fb5ab0161612cc05abfc82d8b180b081b0afd7d01613e2b405f3fcb50173ff29405f002b90162fa6a40585f9b1017fff284058608be0161612b80585b9b6016146698058ed5a9063d00b1e115402c2155900b0a014402c2f05e00b17d15802c21d5a00b1cd54802c5e64acc1e00584f8a80162ae6c0058584a00161822fff9a0fbaffe6132edff98482ae3633ff309f177fcc5e9d5ff3090567fce16251ff315397bfcc2e9d6ff345736bfce90652ff30c11115679fe613e2a7f9d4e4b1fe76f1287f9cb3cbefe62a0abbf9c2c4b6fe662169bf98ff0bafe61822abf9a2b9ad7e397f3080145fcc27c5e7f3153159fcf3be5a7f317a749fcc2415c7f3858951fcc799587f3153941fcfdfc5fbf30ba75efcd15cdbbf3e1f94efcede25dbf30af156fcc7d459bf3d5f946fcc7705ebf314c95afcc8ab576e1d5f98400a57e6175ae5f98ec8a97e63d66c5f984d9a17e62b66f9f98be9ae7e61066d9f98519a67e63e16e9f98599aa7e63fe6c9f9ebb0a27e629daf1f98534ac7e63a82d1f98f8ca47e63f820b00f0fcc2eb543f39ef960fcc764503f31eb37f7cc5f4d7df31f0b6f7cf5d851ce19ef984f8bbbe62992aef99156a90639df30801477cc27c5edf396795b7ce2be5adf31dc14b7cc5325cdf30b09537cc55cd8df31d73437cc2dcdf5f317d35d7cc20cdb5f30a334d7cc2fcdd5f316b3557cc76ad95f3a4190f0862be61002f2f984f8acbe6175ad2f98ec8a4be63d66e2f984d9a8be62fa6c2f98419a0be62ae6fcf98f85af3e62d96dcf984d5a73e61666ecf98ee5ab3e61956ccf98584a33e610aaf4f98e98ad3e61602d4f9f27ca53e7717214ecf27cc7ffd49f30bbd627cc75a509f31cd57c7ccacd43a81b8f984f8b63e63dca98f98f2aba3e752f2a8f9c6bcb23e7eef288f9cb3cbc3e7f6f2b0f9ffbcb43e63b2290f98f59b83e62fa6a0f98ab9b03e6931e80f98e9882c23fef308015fbcc27c5bef30bad4fbcc7705def314c957bcc2c059ef30b0947bcc2f944955f77985d6adde62f4ed7798482a5de70b12e7798a9ca9de6174ec779a2b9a1de6e65e14ecfdbce59e576f3bd796dbcf09e536f315e575bcc2f9556f3937965bcc764516f3751b79bcc5f4d66f30bb369bcc31cd6d81937984d9b8de62b66a3798419b0de6146683798bd9bf5e62ce6b6c0debcc75c5baf30c734ebcc59cddaf317d356bcc28cd9af3fa795a10635e62f5af579a605ad5e62f9ed5798443a55e6150ee5798482a95e61036c5798f0da15e6130ef9798a7dae5e63b8ed9798acaa65e62b46e9798b8a962f352f30bad64bcc5eb512f30a5d78bcc7eb562f39e7968bcd302d22f317cf70bcc221d42f30a8760bcc241502f3081b7f3cc786d7cf309876f3cc771cf1799e79d1dcbb9e7cf72ae79e13cb39e749728e79fd3cbd9e62fa6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8658a85a61962b56e8658b4caa196ec9e7deae432c2eb510cb08cb4a627c196de6609f0d832c2005a0cb09f14832c5f15c0cb1da35032c77c580cb17854032c5b35ff4bb4515fd2d14cdbf4b17d34fd2c23cddf4b090b57d2c792d9f4b16eb47d2d153def4b0aa55bd2f5f15af4be3a54bd2c7705cf4b1fe153d2c5f058f4baba543d2c2d8df74b08eb5dd2c20cdb74b164b4dd2c54add74b1eab51d26ae963b46cba585e1a2e9618a6f3a58606ace962a56d3a58419a4e962b56573cf1d2fea941001a3a58ed1b0e97bb4a83a58606bf6961046bda58bc985b13bb4b1da34ed2c7ffddb4b0c5304966b6961002cda584f8a36963d66f5a58639ad6963b22d5a585b8a56963ae2e5a58b68a969639a2c5a58ee0a169629923900fcd2d8f3d734bf9256cd2e8695334b5db374d2c7dad534b14eb64d2c2bad134b17d378d2c28cd634b153368d2c31cd234b0c3370d2c7dcc8b9da1a584f8b0697e14a81a5f952bfa962fa6bea58f59b7a9618e69ea58485bba963c96aea58ec8b3a9616e28ea58eb8bda961162b6a5cb52b5a976e4a0b08cb52c2005cd4b17c55352c5e158d4b08d14352c2a95f54b0b015d52c7f4db54b0c334d52c20cdd54b0a335552c5acd954b14eb4552edc843c21f2a58400aca9613e2d2a58be2a4a963b46e2a585e9a8a961566c2a58ab9a0a961816fca58415af2961256dca58fb5a72961612eca584daab2962f0acca5da28a32968b9ef4a58539ad2962ce6d4a58419a52961466e4a58a85a92962a96c4a58552a12976e42f8a58b4cae2963c22d8a5baa7a62963b82e8a58be0aa297104ac8a585b1a22961726080cf852c27c5614b17316852c75c5214b0c737052c59cd414b17d36052c28cd014b1f4b7f92c20ad7e4b092b6f92c56cd3e4b09b57792c76455e4b17e16792c7b251e4b17f57b92fa0943a29b7258400b5c962f8a97258ed1b9c962ae6a72585b9b1c962ee687258fb9bec962fa6bb258519b6c963c669b258a99bac963a66ab258f59b2c9618e68b258485bcc963c96b3258ae5b4c961156932584b5b8c963ad6a3258619b0c96139683258575bf4963b22bd2585b8b74963ae29d25842abb4969fd6ad258458b34976e428d258580bd496154ab52584a0b549615a295258fc2b949616c6a525f27cb1496178685258aa18228bf24b09f15c92c2eb5b24b1da34c92f0095d24b787b5492d781d924b1d914492c75c5e24b0c735892c29cda24b09734892c5f4dc24b08335092c54cd824b15734092c302dfc4b092b5f12c7dadbc4b150b4f12c5daddc4b16995712d76cd9c4b754f4712fbd05ec4b0b635b12c53b5ac4b0bc34b12c2575cc4b08a35312c20358c4b0c0d4312c7ed5f44b1ec95d12dbb4c1611da258be2a6896175aea258ed1aa8963f8aca258fc2a289616c6f22585e1ac8962c5ad2258451a48978ee2e2258421a88962cba14ece112c22d4919d8225fce2982cbf84b7f4f2b9e6f0962b1adc25862687cdb384b09f17612c768d584b094d6612c5535184b1d4d7a12c2005684b17c56a12c5635284b0c4d7212c227d484b08b76212c74a5084b08057c12f0095704b1d916c12f4095304b88252cfb7a096175aa8258fe1b209612ba0bf4c412c2005e04b08b15812c5f04c35dd0258ef2a40962da2e02585b8a8096b2120974e012c2005004b1eb37fe2c56cd7f8b17d36fe2c28cd3f8b0bd377e2c59cd5f8b0b7167e2c75c51f8b16d129cb7df163e6ae7c4dbe2c3134116dd7c58bdea5f162f061512f3e2d8c254f8b17c563e2c24a50f8b15297de2c74a5778b0ca56de2c2895378babc575e2c31343e4dabc584f8b2f16175a8bc58ed1bcf17f38ab3c58626b4f16116e93c58584b8f162ae6a3c58eb9b0f162ee683c58fb9bf7162fa6bdc58419b77163c669dc58a99bb7163d66adc58485b37162bd68dc58f05bd71615d6b5c58bc8b57162c2295c5b6f5b9716b69ea5c58b4cb17163f8685c58b2ea1363f38b0c4d20e76e7161002d9c584f8a67162f8ae9c58b28aa7163ca2c9c584a8a27161412f1c58b04ac7163c12d1c58f00a47163fe2e1c5c762a87163e6ac1c5e762a07172d8afec58628afb162b66dec58519a7b162ce6eec58626abb163ae21516e762c7fe42f898ec58be2bdb163ff2b6c58be2b5b174d8a96c58e94b9b16189a1516d362feb158d8b08b54362d175c18a1fac58be2aeb16175adac58ed1a6b16189aeac58a8baab1616e2cac58639a2b1614e6f2c58b39acb162fa6d2c58419a4b161466e2c58559a8b163e96c2c58495a0b163ed6fcc58a85af3162b66dcc58aa5a73163b22ecc58f08ab3176e42ccc5d1b0a33163f0af4c585b1ad3161786d4c58406a531612ba1d14f262c27c5498b17c56262c768d098b17ff7c62d40bd718bc2d96c62c2c15318b09857462c7895518b15256462c7495118b1fc57862c5e15618b15856862c7e15218bad397062ffce5418b17356062c7cd5018b08b57fa2f1d157e8be7456fa2c29453e8b172777a2c5c5d5e8b0b9767a2c315d1e8b1d577ba2c735d6e8b1ed76ba2c775d2e8ba74520fb79d175172fb44d3a2c21343fadc7458f0ba1d16109aa5d8fda2fcd15768b090d6da2de5b5368b49bb75a2d1fad568b79bb65a2e8d25168b710755f07cd1613e2b3458ed1b4d162ffe9345db42b8d173c8aa3458ff3b0d1613ae83458ffbbf51616debd458f0fb751612be9d458eefbb5162c7ead458617b3516b71a8d45cb42bd516120ab545ae78b5517da0a95458fe9b95161866a5458b19b15162fa685458419be5161466b9458f19b65163d6699458bc5ba51616e6a9458a75b25163d1689458ec8bc5161612b14585b1b45162e7291458a64b85161192a1458b49b0517920a814584d1bf9169e16be458ee1b79162af20caecf22c5eb5dc8b0ba35722e31159c8b1fed4722c2075ec8b0abd5b22c5af5ac8b1ebd4b22c2f8dcc8b17e35322c2f9d8c8b16d74322c20fdf48babe15d22d07adb48b1d3d4d22c7995d48b0c655522c540d948b1d474522c5d1de48b1f475922c206da48b1e1b4922c546dc48b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x172d47cac56b5ef2b08875bcac2a1daf2b081b4bcac786dcf2b1feb53cac7f6d8f2b0bbb43cac2bedf72b15fb5dcac256db72b14fb4dcacba85d72b334155cac3155972b0bc945cad11cde72b153559cac77f5a72b2b971f1064e562be2e3958624a8e564adec39585ada0e563eb6fd95840daf6563c36dd958fbda76562c36ed9599a08d1bb5b2b0a5566cac24fd1b2be6297acac74f56b2b1ea36acac74e52b2b09c772cac771d4b2b0bc762cac5f1d0b2b50af7ccac206d732b1e1b6ccac546d332b0b1b74cac7fad532b0b5b64cac28ed132b0afb78cac57ed632b0a8768cac73ed232b1d5b70caccd05432b099960cac3155032b1dad7f4acec7c5f4dbe958bffb7a57f52a9e958ffbbba5616deae9584afb3a563bbe8e95865ab9a53ed2b17ab5b4ad833cfe9dd6958bffa5a576eca1d8ef34ad32954d2b34c1634ac5b75760986958a9496ecbf52b0c015d4ac27c5b52b17c54d4ac5eb5d52b16b5554aeb455952b0aa9454ac76a5e52b0ba9594ac5c5da52b1577494ac75ddc52b1777514ac2bdd852b16f7414ac77ddf92b0bf75e4ac303db92b0c814e4ac2605d92b1eed564ad462d992b2247464ac7be5e92b0c655a4ac7a95a92b15054a4ac7815c92b0a05524ac78e5892b1e0f424ac29ddf12b16775c4ae7455b12b6e2f4c4afcc55d12b0c77544ac5d15912b1ee9444aebc55e12b0ca1584ac5645a12b424d484accbddc12b0bd3504ac30cd812b08c9404ac5f4dfe2b0a335f8ac792dbe2b0b734f8ac53adde2b894105846bc574e2acf15909fa3c562dbaf715ab9eadc563e06d7158ad5a5c563b56e7158abeafe034e2b17c5638ac2fcd0e2b1ff37d8ac5f4d762b0a336d8ac55cd362b1f6b758ac552d562b9b29658ad76cd162bf14136797cc563bfab3159359b4c563bb29315859db8c562e76a315840db0c56143683158443bf4562b5abd158ed6b7456165a65d2ce8ac22d5da2b1fa13a0b6b4562f8acd158f1ca34561802f51584f8ad4562f8ad5158bd6a54561746e515f472a9456116ac515e172a14562eb2f915d9f2ae4561942d9158ac8a64561522e915f00aaa456157ac9158b5ea24563d7af11585f1ac4562fc6d1158e6ba44562beee1158f37a8456103ec115862fa045615dafe1584f6af85611c6de158b71a785683d6ee15a126ab856134ace158632a38563fa6f6158619ad8565102d6158419a58561466e6158b79a985616e6c615d20aa1856105afa158b96ae8562a5ada159757a685668deea1592b7aa8561492ca159d8fa28561612f2158b2dac8563cb6d21584ada4856298ae215840da88561436c2158f0da08562b92fc158fedaf0561776dc158563a705616f6ec158ba3ab0564ed2cc158f58a305678def4158a81ad056115ed4158b80a50563a7ae4158b0c8cab3482b0c01620ac57c5082b17117c0ac56b5702b08876c0ac2a1d302b081b740ac786d502b099b640ac57ed102b2ea1780ac24d5602b0b35680ac5c85202b0bc90588780562be2a01585d1b00578dca8015d1f2bff96fe5ebfe58642b7f963d0a9fe58644bbf963d12afe58e71b3f976fca8fe59621bdf962a0a8ae4dbf2c3005afcb0a554bf2c3195cfcb1d3953f2ce0758fcb1e1b43f2c7bedf7cb0bfb5df2c2c1db7cb0a874df2c251dd7cb0c5555f2c76b597cb1fcd45f2ca73de7cb202f2eb96cf972312d3e5e372a4f977bcae3e5bf97a8f969816c3e59f2ea0f96150efde586328e10b7bcb15f16ef2c2e8d3bcb084976f2c74155bcb0c8566f2c2a151bcb1e857af2c2e5d6bcb09776af2c56bd2bcb086f72f2c25bd4bcb08ef62f2c32250bcb1e897cf2c738d73cbf1e56cf2c2bbd33cb150574f2c74f553cbb20964f2c74e513cbb76539267c7962f8ab1e58f91b47963ff291e5c572b879618caa1e58e9cb0796ae7a81e5b926bfb961356bee58ed5b7b968ae69ee58b70bbb962fa6aee58519b3b962a528ee58bc2bdb961216b6e58f25b5b9629d696e5948cb9b96bb66a6e5db9082a938dcb1d474372c5d1df5cb081b5d72c786db5cb1feb4d72c261dd5cb14fb5572ccd0595cb22c1257862b9663a2f2e59621acb962b5ad2e58ed6a4b963c0ae2e58502a8b962a5a2c06e172c57c505cbabe17e72cc42d79cb31d16e72cf97539cb15ad7672c76b559cb7f2f6672cb10d19cb2ca37a72c322569cb164f6a72c781529cb33417272c23c549cb21b16272c746d09cb1e1b7c72c2c6d71cb17476c72c5e1d31cb22c132277a39781ca0cbed472c27c591cb14cb4472c732de1cb17d35872c28cda1cb15734872c56cdc1cb49eb5072ccfdc5159c0e5844a93e3301cb15cb7fb2c772d7ecb17d36fb2c20cd3ecb157377b2c26cd5ecb49eb3a4f73d963f8e8f6599f092d8beecb0a8f5bb2c5b85c989d7658bffa5d962d6a09d6f3b2c24354ecb0cb57db271d962ffe87658b5a8797bf6cb08015db2c27c5b6cb17c54db2ee715d6cbf7c555b2f4d9596cb096145b2c3135e6cb1f2759b2c74a5ed81d3658be2a4d97384ae365c112a8d972e62c3658ffca0d97844afd65fe12af597f34add65de12a75975acaed65e0b2976cb5acb09f166b2ec1951acbf0657ab2e95956acb17e16ab2c5b252acb0c1172b2ea99592c9a5658ec8b159768a285658f59be5962b66b9658be9b65961466996584d5ba5963ed6a96585b5b689392cb09f144b2e0595e2cb083358b2c26cda2cb1d9148b2c5325c2cb1ec950b2f899582cb77330a75605961002fe6584f8af996175ade658ed1a79963fa6ee658505ab9962a16ce658ad5a399611d6f6658580ad9962d32d66585b1a5996ec9ee6658b16a99961786c6658a76a1997c4cafa658a64ae9963b22da658f59a69962fa6ea658b2eb1dc354cb17c56532c7e1514cb0acd7932c2a9564cbd7c56932c252d24cb08330f75789961002a2658ed1b099616c6826585e1bf197d8cabc658606b719790ca9c65e23294a3bd8cb0bad5632c24ad98cb1d2b4632c5f4de8cb0a335a32c75ada8cb1deb4a32c228dc8cb0a535232c5974ed65c46585d6a119790caf8658419ae1961416) (ReplayFast.packedGroup 6 0xe3d4f6dac5ffd5b6b502f66dac58fd1b6bccb57adae56d56b6b09b76adac32a5c1a995b58be2b96d62ffea5b58e94b16d7596a85b58a67be6d61472b9b5cf5ab66d63cca99b58b6eba6d62ffea9b58b6ab26d6196a89b5f0dabc6d63c36b1b58ee3b46d62b4691b5c35a8268bc36b0a8750dac309d836b15ad40dac76b5fd6b0b2d5f5ac5cb5bd6bc90563b067ad62dbaeeb5cd5aabad7ed6aceb58f0da3ad6196aced4fb5ac5ffd6d6b1dc76b5ac568d2d6b09a3735ada4bd4d6b1735635ac7cd50d6bdab57d5ac267d756b1d0d388376ad79eca562ecd5ac5eb5d56b0ba3555ac2955956b1fa5455ac22a5e56b598b595ac2d6da56b08db495ac206dc56b151b515ac2a6d856b093b415ac591df96b09c75e5ac78edb96b15a34e5ac2665d96b8e353a336b2d61272d4b4e65ac5f15196b17ff7a5af5a55696b16390ec7752d62f8a94b58f1cb92d7ad2aa4b5b497b12d6180284b58bffbe2d62e6ab8b58f9ab62d6b71a98b5b3c6ba2d6b9e2a8b5c29ab22d7966a88b5acc5bc2d79daab0b596a0b42d63c3690b5a578b82d62ef6a0b58ee3b02d62b4680b5cb9abfcd62c82bf358460b7cd650429f358acabbcd617a6af358b8ab3cd62fa68f35c54cbdcd6133eb7358e86b5cd6b49eada4cb9ac3005ce6b17ad539ac29058e6b1f15439ac5655f66b179d5d9ac7875b66b7b454d9ac5ff5d66b0b43559ad3fcc96c5cb358bffa2cd616b6f3358fadaccd629b6d335840da4cd63c36e335858da8cd6138ec3358b13a0cd62b46fd3584d1af4d6ac5edd3584cfa74d63a1aed35e012ab4d6b49ecd35af03a34d63b22f535d6d2ad4d6cab6d5358eb8a54d62fa6e535ba8da94d614e6c535b4479e8bb0a6b08017c9ac3005726b17ad6c9ac2e8d326b0a55749ac5705526b0a01649afd8d5126b1fa5789ad662d626b0b5b689ac7d6d226b081b709ac786d426b093b609ac591d026b09c77f1ac586d7c6b15a36f1ad2bc53c6b0a41771ac7d055c6b0b41671ac2d651c6b159d7aea7d8d61802b63585d6b58d62f5a96358bffb98d79daaa63596a0b18d63c368635a578be8d61482ba358ee3b68d611829a358ad1ba8d62b2aaa358b0ab28d62e2a8a35c54cbc8d63c3ab2358458b48d6133e9235848eb88d63a86a2358e86b08d694628235b1e7bf0d63ae2bc359359b70d629da9c358639bb0d64adeac358bf4b30d62fa68c358524bd0d6ea365bceda1ac5ffda86be0d504db650d62ffee435852aa90d6a05ec4358f69a10d75baaf8358fe3ae0d6104ed8358613a60d6144ee8358b13aa0d61036c835850da20d63c36f0358a8dac0d61636d0358b2da40d63ef6e0358a83a80d6110ec0358efda00d62c36ffd58ec3aff5613f6dfd58a6da7f5618aaefd5f9eaabf56136ecfd58600a3f562f5af7d5865aadf566682d7d5a578a5f563de2e7d5ddeaa9f561482c7d5c040a1f563e2afbd5d1ea9ae3377ab15f16deac295537ab1fd175eac28c557ab0c4965eac7f3517ab172d0f567cf562f8ab3d58402b4f56174293d5cac095cf3c7ab170d22e768f56133a1d94e1eac22342fa183d58be2bf7562ffebdd58626b77568fd69dd58402826dbdbab178505846b7561746cdd58569a37563da60812faeac744c3cf9b5d58accadd93abab1f0b4aeac222dcbab17d352eac20cd8bab1eb342eac75cd53a9f9d584f8ae7562f8ad9d58512a6756298ae9d59d5e8214353ab49eb2f0b727562f8a89d58b1cbc7562dc21f90d8eac7f45a3ab1ee10fa4647563c321fd8f0eac5844999da1d58eeab07562f9681d58fe5bfb562fa6bed58419b7b563d669ed58eb9bbb5693d60850d76ae9b54ae79ced58af8a3b5735aa0ba2fb6ace0756dab1e1b6b6af9b552dab1d3912c479b56cc9efdd0d36ac5ead8dab7f4f436ac54cdf5ab093321266eb576eca0c96ed6aedd943f1d9ad58fadbab56150eaad58613b2b562b5a8ad58ed6bcb56e01eb2d585149203ba5abfdd1496ac786dc5ab1d87516ac771d39a9c2d58aafbdd9305ab1fdd7e6ac78fd79ab1f5f6e6ac73bdda299cd58bd6bb3562b46acd584d1b335711aa8cd5e26abd3562b5ab4d58ed6b53578ec294d58fe3b93561036a4d58ea39561b89ab0ba3426ac221df1ab16875c6ac206db1ab151b4c6ac7f1dd1ab1f47546ac204d91ab1d130441623561746f0d58f29ac3562ca6d0d58ad6a435644021f02f06ac5ffd41ab16d5606af9d5501ab1daf7faac287d7eab1e1f6faac2c7d3eab16b557aa7bd57da2a4f8cd7aac5b74f685cf55845aa3d57ed2a69f2fbaac57c56eab0ba36baac2d6d2eab1fc7192079d562f8aa7558bd6b1d56174687558bffbed577d2abb55850eb6d5619069b558f41bad561306ab558ac1b2d563b068b5584f1bcd562bc6b3558ef1b4d563bae93558407b8d563edea3558a8fb0d563abe835585efbf5562ddabd558af6b75563ec69d55851fbb5562d6aad558f1cb355714aa8d558f7cbd55618cab5558a82b55563c0a95558502b9556127ea5558517b1556155e85558600be5562dbab955ab9eb6556135699558ed5ba5562f56a9558be9b2556146689558a99bc5563ad6b15585b9b455629d691558499b855693d6a155aed9b0556849a8155d32abf9563c36be558b0db795629f69e5599a0bb9563f2aae558bcab39563e2a8e558411bd9561482b655840ab59563b3e96558a86b9956148608a2d32ac57c58cab1f5b432ac2a1df4ab17475d2ac56b5b4ab644f4d2ac5cb5d4ab0acf552ac312594ab0a493ad9629562be2f255852aac9575b2ad255cfcaa49562e12e2558524a895720aac2558ad6a09563b5afc558ee6af1563a92dc55fc2aa71561942ec5599a0ab15618c2cc558ff5a31561036f4558ebdad1563ef6d455850aa51562dbae455ab9ea91562b2ac455a2b9a115662167228fc2aca20570ab2eaf6c2ac7bc530ab165b742ac206d50ab085b642ac5b7510ab1795782ac30d560ab2767682ac74e462c990558443b8156150ea055840db01563c3680558ff5bfe5612b6bf958a7db7e5666823b1ecfcac57c5df2b0a5557cae4e559f2b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa18d8f59b06361366818d8ad9bfa362fa6be8d8419b7a3614669e8d9600bba363b96ae8d8b3993abb9d1b09f14746c5f15ed1b1da35b46c5845ad1ba1d54b46c2145cd1b1eb35346c26cd8d1b15b34346c76cdf51b17d35d46c20cdb51b0a334d46c78cdd51b17cb5546c7dad951b17b34546c772de51b16735946c752da51b0bd54946d76cdc51b1f7d5146c2d8d851b5f0f4146c2b85f91b2c015e46fe755b91b0ac94e46c2a95d91b1d715646dc075991b0b8561ea632362f8af48d8f1cad2362ff2d48db717a5236161aa88cf246c5ffd491b1fff6246c7ef4811d848d8b5abe237e5b2b88daac6b6236b71a988d84feba237c9b21f02d446c27c5911b0c954446c532de11b1ccb5846c2b2da11ba8e54846c5f4dc11b0a335046c78cd811b0ab34046c55cdfe1b15b35f86c79cdbe1b5e174f86c2145de1b1d715786c53243c21cf0d8b07a3c36149a0c36fb86c5f156e1bdad56b86c58e43f1d970d8af8b9c361746a70d8ae6b1c363b9a870d8409bec363e5a0c48dd86c32a5b61b49e7045366c361952eb0da4f38745b561bc0e9696a72c363ffe8b0d8b6fa0d83e61b17c55986c768da61bf9d54986c7315c61b0ae15186d323c16c5c30d8bffa0c36187efd0d851faf4363fcedd0d84eba74363feeed0d85b7ab4363c3ecd0d84afa34362bbef50d8eefad4362c7ed50de65aa5437f9eae50d84dba94365b1ac50dec86a14362f8af90d8532ae4362ff2a174ec86c3005321b09f17486c5ffd521bc2f56486c5cd5121b2d417886cd305621b4ca56886d73c5221b52db7086d2bc5421ba1756086feed5021b0c657f06c7a957c1b0ba56f06c58153c1b09057706c32bd5c1b0c2f6706c32c51c1bf40d7b06ec8356c1b15c16b06c77a52c1bfdf57306c29054c1b09ab6306c56ad0c1b1dab7d06c2305741b17d36d06c20cd341b0a337506c5655541b0c736506c22cd141b0b737906c585543e9b20d84f8b48362f8a920df9fab88365042a20d85e9b08361266820d8be9bf0362a66bc0d8639b70362f569c0db80ebb03629a2ac0d8584b303611928c0d8fa2ba033e81b0c015a06c5905a81b1ce14a06c59a5c81b0ad15206c2905881b701d4206c7c55f01b0a735c06c5655b01b08334c06c7b94bd5de80d8600aa0362be2c80d85d6a20362ffef00d8639ac03617e6d00db80ea40363ea2e00d8f68a803615a2c00d84cfa00365042fff5a5b1affd63fa6dff58443a7fd6190eeff58419abfd61036cff5850da3fd62f16f7f585adadfd6100ed7f585bda5fd63c0ee7f5ad97a9fd61892c7f58adaa1fd629dafbf58ee6aefd63cd2dbf58e7aa6fd615eaebf58f8caafd61182cbf58f74a2fd72e6a14cef9fac200567eb157369fac2dcd27eb17d371fac28cd47eb0c7361fac30cd07ebf4b1380e7f7d61802bdf584f8b77d6175a9df58bd6bb7d62b82adf58ef4b37d614828df58460bd7d61682b5f58acab57d62c2a95f58b8ab97d6cc0aa5f58f0eb17d6123a85f58a76be7d62c46b9f5f57ab67d7fdea99f585bcba7d61716a9f58bc5b27d6109689f58be9bc7d61066b1f58f19b47d618e691f58eb9b87d61966a1f5b80eb07d6144281f58a689d2a3fdeb09f15f7ac5f15bdeb17ff4f7ac5d15ddeb1f45577ac533d9deb4a31477ae9bd5edeb0be15b7ad5f6dadeb1d914b7ac22cdcdeb0ae1364769bd61746c6f5a3b8a1bd61026faf58413aebd61436daf5841da6bd62e7691d4f57ac7acd55eb15b3657ac5f4d15eb0a33797ac2e2d65eb1673697ac7fcd25eb1d79717adc07545eb16b92b3070bd6fe9e5e2ec17ac5474a93dfcf58538b56d379eb17c56e7ac5ffd39eb1e29767ac74a559eb1725667ac229519eb49eb7a7ac2dcd69eb0a336a7ac76ad29eb84f5727ae85d549eb163f627ac5414136d84f58600be3d62be2b8f58b6ab63d796ea98f58b9aba3d6116aa8f5fdbab23d70aea88f5cebabc3d7beeab0f5f06ab43d62aa290f58ea8b83d63b12a0f585c4b03d62dae80f58bebbfdd6106ebf758e9eba363beeb0c014fbac57c5deeb178157bac5e259eeb1f8947bac2f9deeeb16175bbac7c05aeeb08894bbac245dceebd97553bac74f58eeb150543bac74e596c1fb758edbaedd63a6edb758f5ba6dd62e6eeb75865baadd6146eb788e5baef5d516eb15b779bac5add66eb1db769bac74dd26eb1eb771bac5cdd46eb08a761bac32dd06eb0a377ebac745c9e5dbd75c2bab75d75aea9d758f53bb5d6112ee0d4d6bac22559aeb15f146bac32d5eaebe5755abaf8355aaeb1d894abac2e24dc5de575ecbaa95d65b16c5758e9c8b36b0aeb1de77cbac2b5d72eb0c1f73aa765d6142e9975daea8569bd2eb15f154bac762592eb0b8944bac5b5de2eb083758bafe2a5a2eb1eb548bac74f5efe1e175d26c87c7b42eb17ff60bac7ffd02eb0c3f7f3ac28fd7ceb1fe76f3ac275d3ceb1ff7773ac75bd5ceb0b6f673ac587d1ceb1e1f7b3ac797d6ceb095f6b3ac577d2ceb1ddf733ac2b7d4cebf275633ac24350ceb17c57d3ac5ffd74eb47eb6d3aea9d534eb1d29753ac3134136daa758bffb29d6189a8a75f5da826dbe4eb17c5593ac5ffda4eb0a55493afb6d5c4eba7b5513ac559584eb0ad3413ac7b4df8ebadd55e3ac7f1db8eb08274e3ac309dd8eb0a27563ac589d98eb081b463ac286de8eb1e1b5a3ac546da8eb0b1b4a3ac596dc8eb1f7b523ac541d88eb0887423ac77edf0eb15475c3ac586db0eb1d874c3ac27edd0eb14db543ac315590ebd075443ac28e5e0eb08a5583ae50d4299dd0758be2a41d62ffee075fe12a81d62e6ac075dfdaa01d6136effb58e94a4f537f6b0c016fdac5eb53f6b334177daf3f555f6b1ef167dad2bc51f6bbbd57bdac29056f6b1f156bdad9b3d2f6b1d3573dac5d741005a7b5b059b1ed727aa9bb4c3dac7cd5f849fbb58600aeed7576adbb5858a9eb23376b17ff5ada7aed6c79e573cd5dac2955976b152d45dac56b5e76b088759dac206da76b0afb49dac57edc76b0c55115b68ed63d66c3b58ad9a0ed62fa6fdb58519af6d617a6ddb58ab9a76d62ce6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf2ad8be2acab7215ad2ad8b12a4ab63a4ae2ad8652a8ab6bb66c2adc416a0ab63ed6fcad8475af2b629d6dcad8e75a72b615d6ecad8be9ab2b61066ccad8519a32b63c66f4ad8a99ad2b63d66d4ad8479a52b61116e4ad8a95a92b63cd6c4ad8619a12b63c16f8ad8fb9ae2b7115ad8ad8580a62b76c5ae8ad8ff0aa2b61532c8ad8b7087643115b09f17856c7385615b1d916856c3044db7590adeb96b82b62b32a0ad8b70b02b70f6a80ad8be2bfcb63ff2bf2d957eb7cb6ae7a9f2da2b9bbcb6e146af2d8a94b3cb62e6a8f2dd832b2c33ee5b1fff5b96dc2bc39bdd72dfe12a5cb63e6a9b2cf396c774c83d5a72d8be2b1cb63a52872d84029c41bf65b17c55d96c74a5b65b52db388366cb655faeb2dab9eaacb61356cb2d8be9a2cb611e6f32d8ae5accb618d6d32d8400a4cb62f8ae32d8bffa8cb6ae7ac32d85eea0cb63b56fd2d8bd5af4b68ae6dd2d8519a74b62a66ed2d8a94ab4b615c2cd2d8b66a34b63d96f52d8499ad4b63b22d52d842aa54b63fc2e52d8580a94b63bcac52d8ae8a14b639aaf92da35f87ef3725b0c4d059b764b62f8a992d8ed1ba4b616c6a92d8e62b24b61786892d8552bc4b61146b12d852183113a25b09f14896c26adc25b1dab5096de02d825b17d34096c28cdfc5b0ae12cb06f8b62ffede2d84d9a78b6a93eee2d8419ab8b614d61fbce716c31342b6d8e2d8accbd8b62dc2e764db16c2005ac5b0bad4b16c768dcc5b17ff5316c7f858c5bf82d4316c7b65f45b155d5d16c7f05b45b0c214d16c23f5d45b1f935516c764c1819ca2d85d6a28b6e93ef22d8f59ac8b61366d22d8be9a48b61066e22d85e9a88b61816c22d8f85a08b62d96fc2d8b35af0b614d6dc2d854ca70b610aaec2dea16ab0b63fc2cc2dfc16a30b62abaf42d8a76ad0b62bca82f4ea16c2005285b0bad7216c5ffd485b0b016216d7665085b1de5214f7e0b62f8ab82d85d6b60b62ffe982d8b6cba0b639b2a82d8b2eb20b6398a08fcc416c5f15e05b0ca55816d76cda05bd3cd43a0640b61802e02d8af8a80b614aac02db127a00b690deffcd8f0daff363a8edfcd85a3a7f36398eefcd840dabf361436cfcd857da3f362bf6f7cd8fe3adf3615b6d7cd8a9da5f363c4ee7cd862aa9f378902c7cdc040a1f36ab76fbcd8520aef361892dbcdc640a6f36b9aaebcd853eaaf36179acbcd8549a2f3616b2f3cd8fa4acf363b7215c2e9e6d828c3ed593cd853eb8f367c12788ed1e6d9eac1611c3cd8be2a0f363ffefdcdfd66af7363c52ddcd8e94a7736114aedcda4f5ab736fe9ecdcd8ab9a37362ee6f5cd8be9ad7363c66d5cd8ae5a57361396e5cd842aa9737039ac5cd8b6fa17363dcef9cd846bae73613eed9cd8ff7a67363f3ee9cd855baa736beb6c9cda76aa27366682f1cde372ac7362dbad1cddba0a47363f2ae1cd8441a87362dc2c1cd8f729383b039bbcf57f66f7b357d9b9d75051b77b37cd9aeecccf66c595d7599eecd8af8abb376d9acecd85c4a3b3617aef6cdb4f99b8bb6d9be0d56b66d3e352d9b15b7220579b361802a6cd8af8b1b363b0286cd8fc4b6d33f59b16dd6d666eb37ab6a1736ed66c5f15359bcb4d7566f2b35559b1e39658672b362be28acd8be2bcb362f5ab2cd85d1b4b37919a92cd8ba6b8b36119aa2cd8573b0b362dee82cd85f7bf3369816bccd8443b7336190e9ccd8b43bb3361036accd850db33362a368ccd84c3bd3363c0eb4cd8fa3b5336c89e94cd8f81b93361106a4cd85a7b13362dfa84cd8adebe3361472b8cdba4fb63363c3a98cdaa4fba3362b3aa8cdae3393e33919b2d8d4466dfd3de19bd0cd5866c595cf685d0cd8600a4337d29ae0cd8ec0a83361702c0cddda6a03368816ff4d8be2afd37b69adf4dd3a6a7d376baaef4dfc04abd370b12cf4ddd86a3d37bb52f74d8482add362c0ad74d85d3a5d362f4ee74dd4a68219b4e9b170d63a6e8ed50e9b0c517da6dd9dcb49dbb4da96db6d36114e9b4d8654bad365ac6ab4d8bac8875b969b17c545a6c7ffde69b0a1759a6c2f5da69b0c0f49a6c747dc69b0b5f51a6c5b7d869b708f41a6db79dfa9b558d5ea6d6e35ba9b1ccf4ea6c56f5da9b1f0356a6db0659a9b0a3946a6dd27dea9b80e55aa6c5bf5aa9b09fd4aa6d5e7dca9b1eb352a6db98d8a9b0b8f42a6c5f4df29b1ccd5ca6c5b85b29b16cb1d0a665368816aed8f4a6d102c9f19a94d9aefb25363dd2894d8ba2bc53790825660d8a6c5f4cea35d14d85d6a45362c22e14dbab7a8536ac9ac14d8b2ea05368a9afe4d8a76af936163af30cef26c2e8d3c9b0c837726c578d5c9b1de36726c2f7d1c9b9d1537177d9362f5ab64d8b0eb593616ce964d8ed7b9936143ea64d858fb85d38c9b56fb4326d662df49b3a015d26c76b5b49b15fd4d26c7bf48f2dea4d8400aa936175aca4d8bb2a29363ecaf24d8eb3ac9362b5ed24d8af7a493612028c8cf126d6b3d449b904d6126c27c5049b17c57e26c768d789b16e16e26c3145389b1eb37626c26cd589b1db36626c5f4d189b08337a26c78cd689b15736a26c5f2d289b1f6b7226c53cd489b1dcb6226c752d089b594f7c26c7d55709b08d56c26d7c3d309b6e4f7426c2d8d509b58d76426c5925109b17857826efd65609b085351b074136191aa88cc826f3a35c09bc38d5026c2235809b757b4026efe35ff1b173170c66fe362f8adf8daf0ba7e3610a2ef8d8628abe36dc2ecf8d8eb9a3e363ee6f78d8508ade3615c2d78d8be9a5e361066e78d8a99a9e368eeec78d8f79a1e361896fb8d8f25aee363ad6db8d8ef9a6e3615d6eb8da699aae36bb66cb8d85b4a2e363e32f38d840cace363cf2d38d8b3ca4e361146e38d8552a8e362f060c44e1c6c5f15071b1da37ec6c5c357b1b757b6ec6c32c53b1b173176c6f86355b1b5e1766c6c31451b1b6e177ac6c75cd6b1b1f736ac6c2b852b1b17d372c6c20cd4b1b153362c6d1ddd0b1b0bb37cc6c792d731b15cb6cc6c22ad331b0c6b74c6c592d531b0aeb64c6c2dc5131be48d78c6c5f45631b17a368c6c2e15231b16c551b07863613e2) (ReplayFast.packedGroup 6 0x65675c4edc41c2d9dd89def26a6277135ae89db8c6aa277ed2ac89db4f9a2277ed2af09d8bd0ac277879ad09ddaeaa42762c9ee09dfe8e85ebb413b971d604ec75dd013b0bf77f8ec283d7e3b0c776f8ec23dd3e3bf71d778ec28dd5e3be0d5678ec29351e3bb9ad0f077dc77635ab71de1e6b5c774e5a8688cb8ec2e8dce3beb1d538ec278d8e3b0acf438ec767df63b9b1d5d8ec7c8db63b4cbb6f2666c77735a093ef58ee26b5563b8b1d77aa72c763f42c3ccc58ee9b55e63b573d265d6cc76bc0ed31dd1daa4c76b236e31d8eb8a8c7610a2c31dbc8da0c77629a0c72fe8ee03959459bd1df5e2b7477725a9d1d8426bb476189aad1d8ac6b3476f2da8d1dde12bd4768c9eb51df362b54776f8a951de716b94763b6ea51d8f5bb14762d6e851d8a9bbe476146eb91d8453b64762e6e991d865bba4763a6ea91df08eb2476ee2e891dacc5bc47698e6b11dc716b44762c6e911dafada8473c23bb9ad0f1b684761746c11d852aa04763bfafe1dc30eaf876130ede1d8ac3a78763b0eee1d840dab8761436ce1d8f0da38763a8ef61d8efdad8763df6d61d8613a5876c49ee61d8b81a987618aac61d8f4aa4f330c3b0c017d0ec57c5743b0a556d0ec8b05343b506f750ee40b5543b1d47650ec206d143b0afb790ec57ed643b0c55690ee0205243b55bb34fb788763ffea21d861cb08763cca821d84d2bf0762f4abc1d8632b70762a729c1d8e9cbb077283aac1dec0eb307629ce8c1d8573bd0762eaeb41d8fcfb50772b5a0cb6ca0ec7ffdc83b0967520ec759d883b0a57420ec5fbdf03b0b375c0eee4b5c1a9d81d8600a60762be2e81d8be2aa0763ffec81de2b6a20763b02f01d85c0ac0762f02d01d8b30a407616c2e01d8bb0a807611c2c01d8bc4a00762e4effed8b33affb639cedfed8f73a7fb63bceefed85f3abfb6142ecfed8b0ba3fb63e02f7ed8b40adfb61112d7ed8b44a5fb6114ee7ed85d3a9fb62b4ec7ed8b70a1fb62a7efbed84dfaefb6189adbedf2f6a6fb63ff2ebeda639aafb655facbedab9ea2fb62f8af3ed84d5acfb63b56d3eda2b9a4fb62fa6e3ed8519a8fb62a52c3ed8bc2a0fb61216fded8f25af7b629d6ddedf372876433bdb165b76f6c7ded5bdb088766f6c7bc51bdb1dad7af6c5dd56bdb15cd6af6c7e552bdb7be11160797b6175aa5ed8bd6b17b63b4685ed848bbe7b7b2eab9ed8650b67b6849a99ed85e9ba7b63fa6a9ed8619b27b62c6689ed8499bc7b63a7ab1ed8be9b47b6106691ed8519b87b63c66a1ed8a99b07b7efe281ed8485bfbb61316beed8ae5b7bb612d69eed8445bbbb63d96aeed8a75b3bb63d168eed8bd5bdbb62de2b6ed8f78b5bb63ea296edd2b6b9bb63e6aa6ed8548b1bb610aa86ed8e9fbebb6117ebaed8edfb6bb62f7e9aed843fbabb614feaaedec76b2bb63ece8aede9b6bcbb7c1dab2ed840db4bb616fe92ed8afdb8bb6100ea2ed84c3b0bb63efe82ed915bbf3b6ec8ebced8adab73b629fe9ced8f0ebb3b615feaced848eb33b62dfe8ced8f7fbd3b629dab4ed8affb53b6157e94ed8af4b93b7aeb2a4ed8b5fb13b616c684ed85dabe3b62f6ab8ed8bde87353b1db17c54c76c76d5d1db16315476c5e9d91db1df94476c21a5e1db15855876c56e5a1db0a594876e4d845791e0ed85d6a83b62f5ac0ed8ed1a03b7a6daff6d840dafdb610b6df6d8b5da7db62bf6ef6d84c3abdb73adacf6d915ba3db6ec8ef76d8b3faddb618e2d76d8f0ea5db63cfee76d853ca9db6123ac76d8abfa1db63e72fb6d8a76aedb63e7edb6d8af4a6db7aeb2eb6d845caadb616c6cb6da785a2db61826f36d8ee3acdb63c36caace9b6c295526db0b9b71b6c541d46db088761b6c271d06db09317eb6c76b57adb15a36eb6c5d0c3f999d6d85d6bb5b62f5aad6d8fedb35b62bf68d6d84c3bd5b6ec8eb56d8f0eb55b62c32956d848eb95b65352173ed2b6f8754bed9c56d8fffa15b752daf96dd8b6ae5b6182ed96d8beba65b63dbee96dcad6876db52db1fff64b6c27dd12db0a3778b6c3134a315b16d8fffb45b794da916df736b85b6164ea16d8533b05b62ace816d8b73bf9b62bcebe6d8f93b79b63c2e9e6d852689623dcdb1fff5736f19b59cdb1cdf4736c235decdb0a6f5b36c7fbdacdb09df4b36c2addccdb796d5336c74f50e41c66d844aa19b6f2dafa6ded36ae9b7d2ea1d16ed36f835534db1eb77536c5cdd54db1d3772d6729b63ffe8a6df136bc9b613ceb26d856bb49b629be926dcad685adbc4db0c015136c57c584db1fff4136c2255f8dbbdad5e36ebeb5b8db08414e36c2945d8db1d895636c5e5d98db0b574636c235de8db16d75a36c2f5da8db464f4a36c745dc8db1e975236fe2a588db165b4236c796df0db095b5c36c556db0db081b4c36c286dd0db1e1b5436c546d90db09874436c791de0db0a875836c5d1da0db1cfb4836c8b05c0db1dad5036d2c9580db26814036d75cdff5b0ca15fd6c5655bf5b1fe54fd6c255ddf5b150d45566beb63ffecfaddbd6a3eb639bef7adead687adb6f5b1fff6bd6e2eb52f5b16df73d6c7d5d4f5b0c6f63d6c5e7d0f5b174f7dd6d31cd775b17c56dd6e1a5596199bad8fffbaeb6121aabad8fc6b2eb7735a0a9ec5d6e16b5e75bd5ad59d6c56dda75b08b749d6c54ddc75b173751d6c74dd875b1e3741d6f96b5fb5b090d5ad66f6b63ffeddad8593a76b614ceedad8ab3ab6b62dcecdad8af3a36b63e4ef5adf5e2bdb536b5bd9ad5e12756b6195295ad8626b8353cb5b16d520fb696b6c71a1f02e2d6e30143a8d85ad8a8bbe6b7cd8ad5b4dcd6f3d55b35b4c734556666b62ffee9ad8fffaa6b6196ac9ad855a82b7b135b17ff78d6f9cb43bbdb1ad8400b46b62f8a91ad8e94b86b61342a1ad8550b06b6160281ad85e9bfab63fa6bead8619b7ab62fa69ead8419bbab61466aead8f59b3ab611e68ead8ae5bdab618d6b6ad8b79b5ab6111696ad8f35b9ab616e6a6ad8b05b1ab63d9686ad842abeab6a936baada667b6ab793aa9aadbb4dbaab61532aaad8b989ea6b955b0a555dc262ab61002)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cdf539ec2b7d8e7b16df439ec7b7df67b16e75d9ec7b9db67b1f574d9ec235dd67b1ef7559ec27dd967b0c6f459ec29bde67b17ef599ec7fbda67b179f499ec7e7dc67ba53d519ec7ffd867bd93d419ec29c57a79fd3dcdd69e5b37a7b424d6e9ec24cd3a7b1533769ec5ead5a7b1fff669ee66b51a7b16dd7a9ed5cf56a7b09df6a9ede5b52a7b1505729ef1b94824da53dc1b0b14f693d6853dddeebe4f616e6b93dbb99ad753b27b0ba1055b664f62ffee93d8fffaa4f7b7bac93d8b6aa24f7f47af13d8e6fac4f615bed13d8b6fa44f63dbee13d846ba84f613eec13d8537a04f63fdefe3d8fcfaf8f6156ede3dd36aa78f72c7aee3dab9eab8f613bece3d8a82a38f7335af63df10ead8f78dcad63d8e9e9049b2c7b1665731ec55954c7ba561631ec309d0c7b99ad1c217e8f62f8aba3d8bffb68f614aa9a3df01eba8f6147eaa3d84ebb28f63fee8a3d85b7bc8f63c3eb23d84afb48f63bbe923d84dbb88f61952a23dda1ab08f62cca823da817bf0f75baabc3d8569b70f63da69c3d8ffcbb0f63f8eac3d8413b30f6184e8c3d8513bd0f62c4eb43dd0bab50f7335a943d840db90f61436a43d8f0db10f62a36843d858dbe0f61942b83db292b60f62cb6983d8fbdba0f62a0ea83d8443b20f63bf6883d8aa3bc0f62c36b03d84fdb40f629b6903d862aafed3c07b15f1501ec774d807b8fdd401ec7625ffbb0b895feec5b5dbfbb17d74feef5d95dfbb6e2f57eec32fd9fbbe21d658e63f778fbaf7ddeadaadf763d6ed7dd8e9ba5f762d6ae7dd865fa9f77c43ac35ce3eef56d43b6d87ddeada828dbf7bb1eb5710e6ef762dbab740edeec300537bb15f175eec5ffd57bb1fff65eec760517bb0b8179eec7e2567bb1ee769eec2f9d27bb1fe771eec585d47bb1dd361eec5b5507bb16b57eeef8875b699bddd8be2b77763a529dddfceebb7763e46addd8402b3777ebba8ddd850babb53ebbbf2dd5aeef1775abbb16654aeec774dcbbb0ba150ba6977709ba0cbee2eee0b550bbb99ad3d977e7762f8ab9dd85d6b67762ffe99dd8fffba776a05ea9ddfd6eb2776190689dd8477bc7762fbeb1dd8436b47762cda91dd861fb87762dbea1ddeb6eb07762a7281dd8e9cbfb76399ebedd85c7b7b7617429edd8bfcbbb762dc2aeddb851b3b762b668edd8519bdb7610d6b6ddb357820f3adbb0ba14b6ec5ad58db9e6dd8f86a9b7613ca4baee36ec32fd0dbb16d57d667eb762ffebadd8fffb6b7715ba9add8ff3bab7616deaadd84afb2b7701ba0adec56eecb75e5bb0ba165866cb761746d2dde16ea4b762bc6e2dd8ef1a8b762c2e8e4ce16efb45505bb0ba17e6eed75579bbb4dd6e6eefd7539bb99ad766ec32fd59bb8cdd666efdcb5c9b98cdd8e9cbd377b2ea4f8cda6ec8075a9bbf72d4a6ec5b55c9bb99ad526ec32fd89bbaed97d66613762ffef8ddcdaeae376187ed8dd85b7a63762c3ee8dd84afaa376299ec8ddc86ea23768fd6f0dd8bffac3762b1ad0dddcd68267b21bb17c5706ee6ed541bb1d29606eeed7501bbc30d7faec5e84dc5dbf5d8be2b7d77a25a9f5deaeabbd76cf16af5dc072b3d776baa8f5d8f59bdd763b66b75d8be9b5d763c66975d8ab9b9d761816a75d8fb5b1d763a96875d854cbed762ff2d14cddaec2e85b6bbd12d2b9e66d762daaeb5ded2eaad763b6acb5deeaea2d77c43af35dfeaeacd76166ed35d8edba4d763d6ee35d8e9ba8d777a3ac35de1e6a0d763f42718cfeaec32a57abb0b8d706a7757610029d5d8be2bb576175aad5d8e94b35778aba8d5d8bb2bd5763ecab55d8af7b55763c9e955d85d0b957751caa55d864abb9738abb0ba142aedfd3df2bbf65d5caee4575b2bb1d394caef2575d2bb69f354aec56349f19c95ddaeaa2577b5aaf15d8b87ac5762d1ed15d8ec6a393322bbae5d70aee26b542bbfe5d60aed26ed02bb994d61e67f976d3e6be5de72eb7976e93e9e5d85a7bb9762b1a4e0cd72ec5635bc99ce5d8be2a3976100aa3b4fb2ec733d6cbb749f6b2ec7acd2cbb15b3732ec5f4d4cbb0a33632ec2f4d0cbb15737d2ec59cd74bbcf910be2769762f8a9a5defceba9763ccaaa5d8e9cb2977c43a8a5d8538bc9763a52b25dea2eb49761742925dce2eb89762b3ea25d8e67b0976171e825dba4fbf1762ff2bc5db435b71762f0a7e9ace2edfd3dd8bb8c5d562ec323d98bb573d5aea63176ae7af45ddaeaad177fa3a201cea2ec200528bb17c5722ec2eb548bb0b65622ec5d9508bb1f657c2ec239570bb14e56c2ec5ddd30bb15af742ec57bd50bb081f642ec247d10bb151f782ec580560bb0901682ec5bbd20bb1e4f702eddb3d40bb17f9602eea23500bb7f2f7fcec21357f3ba39d0b8f77e7610029f9d85d6bbe77933aaf9d8bb2b3e763eca8f9d8472bde7629cab79d8af7b5e76123e979d8b00b9e761202a79d8b77b1e763c9e879dddcebee77f53a0b36ddcec5f15b73b0a714dcec74a5d73b8b9d55cec5e85973ba8e5213362e762f8af39da706ace76109ad39d8b8fa4e76100ae39dbb67a8e773b3ac39d8ad9a0e77c31afd9d8519af6762e62dd9d8b39875c33b3b09f176ceccfdd5b3b0c5166cec2b851b3b16e17acec2c256b3b2c016acec7dcd2b3b17d372cec54cd4b3b0c4b62cec792d0b3b0a2b7ccec75ad733b0aeb6cced76cd333bd92d74cec2b35533b17830f3a726762f8a899d85d6bc6763b46b19ded4eb467616be919d8436b86763f46a19d8acfb0676399e819dc34ebfa763a52be9dc74eb7a769c1a9e9d8426bba763c7eae9d8402b3a77635a7106c74ec5f15ed3b09e55b4ec5e85ad3b52db4b4edd27dcd3b7e9b534eef8b58d3b1785343561a762b6efa9d8654aea777a3ae0d4ed4ec57c5353ba09d754ec78a5553b15a5654ec7e95153b0a65794ec32a5653b1729694ec22a5253b9c9d714ec76dd453b1eb7614ec28dd053b17377e4ec32dd793b1d376e4ed19ec18919c9dec4ebb277da2aac9dda4eb3276159e8c9d8ecfbd277b35a79bada4ee26b5a93baed54a4ee1a25c93b49bb524ec2e85893b52db424efd935f13b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x957d7a81c29c56a071d296a81fa80d2a070c1d7281c7a0d4a0709836281c578d0a071de37c81c585d720717d76c81c5bb532070a3f7481c7ad5520717c56481ec40d1207090d7881ef5f4f375b1038be2b440fc20691038e9ea040bc20717c55081ff80d82070aa34081ecf54127dfe038600af80e2be2de03852aa780e138eee038ae3ab80e3b8ece0385e3a380e1036f603850dad80e3c36d6038a8da580e16b6e60385bda980e150ec6038ba3a180e39f6fa03acc5ae80e2b5ada038ed6a680fdc621f02f501ebdf55407bddd6501c5cd514071f357901c22d5640789ad6901fcf553805920384c3b880e3f8ea203be3db080e3e8e82038a8dbf00e2d0ebc038ad6b700f2e1a1dacce01c3005d80715f15601c5eb598070ba34601c5ffde807dffd5a01c3105a8071ea74a01c225dc8071d775201c5bdd88071ff74201c3205f0071eed5c01c783db0075b8d4c01d5635d0071d3d5401c7c0d900708834401d3c8de007c0e95801c27f5a0071f134801d230dc00708135001c8fdd80071fc74001c5c25fffb172d5ffec206cef0ddffd8af8a7ff61746effdf7beabff7fa12cffde5fea3ff62e9af7fd846fadff6ad1ed7fda605a5ff63a7ae7fd8532a9ff62d0ec7fd9d00a1ff62a36fbfd85d0aeff62dfadbfd8fa3a6ff76baaebfd9a48aaff6b816168ee5fec300517fb15f179fec5c4567fb89d169fec74f527fbb5fd71fec5e2547fb1f0161fec5a0507fb4ed57efed9d557bfb85896efec29853bfb1ef976fec29955bfb684766fee49f51bfb0ba17afeeead43ecdb5fd8af8b57f62f8a95fd85d1b97f759faa5fd8642b17f6150a85fd8f42be7f63f2eb9fd8644b67f639c699fd8bfcba7f61742a9fddaeab27f693ce89fd8b87bc7f76412b1fd8482b47f75dfa91fdb853b87f783faa1fdc37eaf3f383fb17ad40fec7dedfdfb14fb5f7ec206dbdfb1e1b4f7ec261dddfb174731576bbf61802cefd8bd6a3bf62e2af6fd8f8aadbf6e452d6fd840da5bf63fd6e6fd84c3a9bf61482c6fda393878730dfb0c017d7ec295575fb17956d7ec565535fb0815757ec7f9555fbc2fd657ec206d15fb1feb797ec2bed65fb15fb697ec261d25fb0a41717ec315545fb162116c770bf6153682fd8eedbf3f612763bbade7ec5ebdb9fb6a874e7ec7435d9fb71070b276b3f61802ccfd8af8a33f62f8af4fd8b88ad3f683eed4fda76aa53f6ceaae4fd8440a93f63d02c4fd8f84a13f61742f8fd8bfcae3f614c2d8fde5b0a63f7361ae8fd8bcaaa3f6d08ec8fd8f52a23f62c0af0fdb914ac3f66b86d0fd8b8aa43f612aee0fd840da83f63a1ac0fdb883a03f63d2eff7d8efeafdf6a8eedf7d96d9a7df6146a15acf7bec2e858619af7d8be2b3df6121a8f7ddbbebddf77afa8688dbbefd5f5aefbf72d4bbeff5f5cefb8b7d53bed16ed8efb084d43bec20ddf6fb09175dbec2bbdb6fb08df4dbedba3dd6fb1eb555bed662d96fb771752ee62df62e6af37dbeddacdf68b76d37d8426a4df6106ee37d848ba8df615dec37d846fa0df68cf6598afebec5f157afb08056abe775f6f10eb31ccebec2005dafb09f156bec75c59afb0b7146bec73454799f57da3f5ad5f707aad57d85d0baed32afb17ff72bef81f54afbd97d62bec7f9d0afb09d77cbec26dd72fb0c4d4dda765f710fa997dd13eba5f718faa97df63eb25f7327a897d8b9abc5f63e6ab17d845ab45f757c2917dd0beb85f616ce9eccd0bef61f582fb0ca940bec988dfcfb9e7d5f3ec799dbcfb1f976ada679f62f8aee7d8ffcab9f724face7deadaa39f63d2ef67d9421ad9f63bfad67d8502a59f63c0ae67d8ecba99f6132ec67d8411a19f62dbafa7dab9eae9f7cb7ada7d84d5a69f63b56ea7d84abaa9f62fa6ca7d8519a29f61486f27d8a86ac9f63ad6d27d8a75ac1f324fb0c01713ecd98c2be1a27de43eb09f7327a827d8b9abf1f63e6abc7dd5f0b71f718fa9c7de63ebb1f62c2eac7d8bebb1f7398fbfd097a3e631f63d4ea4bcfa3ec57c568fbd87d6a3ec32a528fb2623723ee274548fb1505623ec74f508fbe9757c3ef835570fb178942c4761f63a2e987d865bba1f63a6ea87d8453907db90fb08b54c9e621f6121af07de83eaf47360fb5db30451741f62e6a907dd76a9e5b3c0fb1759503ee02f580fbbfbd403ec2435ff7b1eb55e8e6fef61802dfbd8af8a7ef7327aefbd8b9aabef63e6acfbd845aa3ef7637af7bd8ec0adef61702d7bd8bc0a5ef616c2e7bd8bb0a9ef63ec2c7bd8470a1ef62f12fbbd8fc4aeef617cedbbd8b0ba6ef63e02ebbd8b40aaef61112cbbd8b44a2ef6114ef3bd8654acef69daad3bd9c55a4ef7877ae3bd848ba8ef63a7a8588e1dec5f15077b1ff97edefc6f57b7ba9bd6edec32853b7b2afd76defe6f55b7b85bd66def96f51b7b09fd7adef56f56b7bcbed0ad3756f6af3e95bda71b991bbcb7b1f0352dece8058b7b15cd2f60616f615c25bb2fcdec24f5737b22c16cdec28f5337b349174dedd8dcf7c1a9bdb423b26f73bda89bd980e88b03e37bef3d0fb36c6f7497ad1bdff5ea46f63a2ee1bd8edba86f63d6ec1bd8b9ba06f6196ee0e0ff5ec30057d7b15f16f5ec29553d7b1711775ec32a55d7bd5b5675ec21051d7b15517b5ec75456d7b1d896b5ec2e252d7b16d7735ec5f5d4d7b0881635ec7a050d7b1f097d5ec2a25757b39db6d5ee0705357b1d47755ec2d1d557b1747655ed7b05157b0999795ec206d657b0a1b695ec786d257b099b715ec2bed457b15fb615ec261d057b169b7e5ec256d797b0b116e5ec3155397b22c1765ec2785597bf8a9665ec73c5197b76477a5ecdd65697b15056a5ec3285297b45a7725ef12f5b5a9a4bd844ba1f73897b0c01425ec57c5f17b0ca95c5ef56d5b17b08414c5ec7625d17b0b89545ec5b5d917b17d7445ece76de17b1f47585ed7b05a17b151b485ec5a1dc17b1dad505ec5735817bef3d04ab602f62ffeff3d8ff3afcf613aedf3d84dba7cf75e7a9bb4f79ec54357359af3d8bffb3cf6121a8f3d85c6bdcf7a1ba47eadb9ec5ffdae7b1fff4b9ec537dce7b) (ReplayFast.packedGroup 6 0xde238ef2a788f423aee238580ab88e3fc21f4ee711c30051c4709f17b11c77c56c478a236b11c2f852c470c117311dd46d4c4717e16311c7b250c471f4f7d11c590574471d156d11de5a534471dfd7511c290554471f2f6511cf5f4ddb58a238ec8bc88ff846b2238b70b488e3e9e9223d08e8263bc4470ba15111e8ed5844787417de16088fab5a16b6fe11d41342f89bc2385d6b708e3b469c238bffbb08f7386ac238bb6b308e3eda8c238641bd08e1506b4238b41b508e102e9423850bb908e2baea42385ebb108e181e84238477be08e3a3eb82385afb608e2fbe98238b36ba08e14c6a823861fb208fa04688238486bc08f9f86b023eada856dba047a0234811c56ddc047ce2d6ada6808e2f8ac0238e94a008f9f86ffc3efe1aff0e109a1e3eefe1c5f153f871f2377e1c20155f870ba15be173f0f7bba8fc38b9abdf0e116ae5acdbe1e8ed5af8787414be1c5ad5cf87f3c353e1c567d8f878bc343e1c22d5f7870c515de1c2145b787749f4de1cf7f5d7870ae155e1d3fad978746173a8d62f0e2b1ae5acf9e1c7ffd67871db569e1fecb52787dd7d71e1d781d47871ccf61e1c22d507871d717ee1f96b57b870c736ee1d19ed3b875f5b76e1c5f4d5b87598b66e1c7d2d1b87092b7ae1c5aad6b87a11d6ae1c20352b871ff572e1c2e3d4b871d1562e1c24b50b8716e17ce1c5f843b21b9c38400b670e2f8a99c385d6ba70e2ffea9c3f121b270e16ca89c38bb2bc70e3ecab1c38472b470e29ca91c38476b870e12cea1c38eb3b070e10ae81c3852bbfb0e2eeebec38ad7b7b0e2bde9ec3840fbbb0e2c3eaec38a8fb3b0e2c028ec38480bdb0e18dab6c38f36b5b0fcc8696c3cf21b9b0e3e46a6c3ef21b1b0e14e286c38e94beb0e100abac3c2a1b6b0e2e6a9ac38f9abab0e116aaac3f2d6b2b0e8cf68ac3afadbcb0e2b1ab2c3acc5b4b0e2dde92c3bb67a730bc58717c55161c7345858716cd4161c5e15f98709755e61dd5adb98770d30f156730e13e2ecc3cea1ab30ffa86ccc39600a330e1612f4c38be9ad30e3ee6d4c38f59a530e18e6e4c38485a930e3c96c4c38ae5a130e3ad6f8c38a99ae30e9a66d8c385b8a630e3ae2e8c38575aa30e3b9ec8c38658a230ebb66f0c38a97ac30e180ad0c3c061a430e2dc2e0c3b3a7a830fba86c0c3d08e8793b018717c57fa1c768d7e870ba36fa1c76453e874feb77a1f750d5e87b72167a1c2a951e87aa657ba1c26156e870b636ba1c5a4d2e870bc373a1c228d4e870b8363a1c29d50e8716dd7da1c7355768715bd6da1c220d36871d4775a1c2d1d56871f4765a1c206d16870a1b79a1c546d66871fc769a1c789d2687097b71a1c204d46870a9361a1c7595068709c57baa7f50e39a2bd438b66b8093ba87f59d04f86750e3b46ed438b98ab50ec35ecd438eb8a350e2c5af5438639ad50e14e6d5438be9a550e1066e5438fb5a950e2c56c543f4ce82d8b0a87be437ca1c7ad57287a5dd6ca1c32fd3287771774a1d662d5287814364a1d529512875f5b78a1c56356287a11d68a1c7c3d228716e170a1ddb3d4287fe4360a1dfabc18a18143bb67b8933fc87e18d06286f90e2f42a88cef21ee4b524859e438b8fbb90f1c86ae43859bb390e149a9242c721c5f15ec870a715b21c74a5ac8776cf4b21c2135d485e6438be2a990e121ac643c921a190e14e2fa438e94ae90f6486da438b8fa690eed9eea43f526aa90e93ceca438b9aa290e3e6af243845a9fcbb64870c8d6921c7ad5cb599243eada82cdbc48708015121c2eb5848717ff4121fb60df8870aa95e21c5aa5b8871ea94e21c26a5d8870ca75621c5a9d98870b174621c7c5de88709775a21c2ddda8871cf74a21c57ddc88717f75221c203d88871eb54221ea10df087ef835c21c5f15b08717f94c21c7fe5d087cf0d4fc16a10e121ac843cfc1a210f4706f0438bf9ac10e1066d0438a85a410eb71ae043aac6a810e4582c043dbc1a010edbceff838bdbafe0e2b7adf838b70821633f07d5b5061b7be0f1f06af83ead6830db9f0768cf058463e0e2f8af7838e94b5e0b6f07a5ad044175e0e112ac782cbc1c7cd5cf070ba153c1d6b3d4705c78384f8a1e0fcb5afb838ac6aee0e3eeedb8385d0a6e0f4706eb8385f9aae0e1016cb838be9a2e0e3c66f3838ab9ace0e3ce6d38385b8a4e0e3ae2e3838e689f85b47070ba12b3070e0e2f8a83838bffbf60e3e16bd838b35b760e39b29d83e41685b63db07080156c1c27c59b0717c546c1c5ffdeb07aa835ac1c5985ab071e614ac1c2585cb071d6152c1c2c9d8b070aa742c1c299df30715675cc1c539db30715e74cc1c5f9dd3070c1754c1c7ad59307ae8344c1f060de3071f3558c1f1d15a307a5d948c1faf15c3071d2950c1c2e85ed81c183f2d6a060e2f8afe83f5e2afa0e109ade838e94a7a0e3c2eee83957e87e435d0708b56741faa0d1d071e177b41f9a0d6d070a4d6b41e53652d0717a10f9379a0e3f42a683be67b1a0e136686838419bea0e3b96ba83adc6b6a0eab1a9a83f26c9dfcbd5071fa12b676aa0e1002ca8384f8a2a0e2ffef283ce81aca0e14a2d2838b28a4a0e3ca2e28384a8a8a0e2e4ec2838b8ba0a0e172efc83862baf20e3aaedc838e6ba720e3daeec838eebab20f8606cc838f5aa320e2f8af483c581ad20e3a52d483cd81a520e83eee483f981a920e3faec4838e9ea120f81d2f883d586ae20e3df2d88385d0a620ee03ae883dd6aaa20e18e6c8838539a220e2ce6f083a5bdac20e2fa6d0838419a420e1466e0838495a820e2c56c0838ad9a020ecf16ff038b4bafc0ea8eedf03b127a7c0e90deef03e326abc0e2b5acf038f0da3c0e3a8ef7038e66adc0e105ad7038ee3a5c0e1036e703c901a9c0e3caec7038e86a1c0e2aeafb038ffaaec0e1706db038ee182a8b360717a17581d4b6d56071e716581d6fac18e58b03eada8545be60717c55981e16b5a6071d294981c2015c607170d5181d54cc2ae1c3038be2a0c0fcd8afd03d3a2af40e3a52dd038402940733a0717c57681c5eb55a070ba36681c5ffd1a07))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d017d09c7985742709616d09c2425342715097509c5b9d542709e76509c205d14271d917909c774d6427e2436909c7acd24271d397109c5f4d442709a76109d14cd6ec9821384f8bf04e2f8abc1385d6b704e3b469c138fffbb04f0fc6ac138ab6b304e3ada8c1385b6bd04e167ab41384b1b504e2ac694138ef3b904e29aea413856bb104e3bee841384b7be04e183eb813852fb604e17be98138a6fba04e3ba6a813c651b204e3cca88138a9cbc04e3a72b0138fa7b404e131e90138bfcb804e2dc2a013a596b004e2e6a80138f9abff8e116abfe3bf97b7f8f15c69fe38486bbf8e2b1aafe38fefb3f8e2d3e8fe3d1dabdf8f5b4ab7e38ec8b5f8e2fa697e38ff0b9f8e1822a7e38ab9b1f8fdbaa41bac3f1c7ffdf7c7cbe35df1c5b7db7c71f574df1c7bddd7c70c6f55f1c5fbdea71cbe38400a2f8e13e2f3e38be2acf8e175ad3e38ee9a4f8f0f46e3e3ccf1a8f8e2d52c3e38f54a0f8e1352fde3858baf78e3ceedde384b6a778f1946ede38a9cab78e3a72cde3843ba378e2f6ef5e3cbc1ad78eacc2d5e38b70a578e17e6e5e38bf9a978e2fa6c5e38419a178e2ae6f9e3e1c1ae78e2a16d9e38608b3e0b33c7080174f1c5f1553c70bad64f1ff98d13c70b6578f1c5d9563c71f6568f1c239523c714e570f1c759d43c7085760f1c295d03c717777f71c7abd7dc715af6f71c57bd3dc7081f7771c247d5dc7151f6771c58051dc709017b71e328d6dc71e656b71c26952dc717a57371c31954dc715396371c74e50dc71e4f7d71c7c3d75c717f96d71c5b8535c7b2e37571c5c7d55c716b56571c5b5515c708957971c213483edb2e384f8b4b8e2f8a92e38bd6b8b8e3b46a2e3852ab0b8e3e4682e38b5abf38fc2c6bce38f9ab738e116a9ce3a0fbbb38e121aace38f46b338e2b1a8ce38b77bd38ed3a6b4e3cea1b538fc58694e38a97b938e1612a4e39600b138e3ae684e38fb9be38e2fa6b8e38419b638e2a6698e38f59ba38e18e6a8e385f9b238e121688e38f25bc38e2b96b0e38eb5b438e2a5690e38575b838e3b22a0e385b8b038e3ae280e3a699bfd8ebb66bf6385f0b7d8f6e429f638fa8bbd8e2a62af638ee7b3d8f54ca8f638552bdd8e16c6b7638b49b5d8e1786976385fab9d8e1146a7638416b1d8e17068763853abed8e2dbabb638e6ab6d8e2b7a9b638bccbad8eacc2ab638b74b2d8fbac68b63862abcd8e15f6b3638b7db4d8e3df69363840db8d8e1436a3638f0db0d8e3a8e8363bce9bf58e3b0ebd638e768b73bbac70c014eb1c5eb5dac70ba356b1ec58d9ac779d346b1c286deac70c1b5ab1c56edaac715874ab1c209dcac71e2752b1c31e58ac71e1d42b1c204df2c70a935cb1c23a5b2c765d34cb1c2905d2c7162954b1c7c5592c715db44b1c54d5e2c7151b0bfd6c58e2dfad163bb23a458f8b5a1502f0b1f413542c70cbf60b1e977502c7090d27c67f98e1002be6384f8b798e2f8a9e63d331bb98e2ca2ae638f28b398e2c128e638aebbd98f1946b6638e9cb598f75aa96638bfcb998eaa661e70d331c5f158cc741cf4331e328df4c715395d31c74e5b4c7bc634d31f898dd4c7d9755531c5fe594c7d2634531ed755e4c7178f5931c7edd58c5d2638641a498e181e9862f131c5f1544c708056131f4f5504c70c837e31c303d80c5bc638be2b718e2fbe9c638ac7bb18f67aab5d4d631c5f1598c7c0634631f65d5e8c717f95a31e618da8c7b5d54a31fdc35c8c70a975231c5a3d88c7170f4231c223df0c79d155c31c7ad5b0c7084d72d66618e17aee8638477aa18e3a3ec86385afa218e171ef0638e67ac18f9f86d0638f1fa418e121ae0638ec6a818ef0f6159ee031c5f1500c708057fd1f4f557f470a176fd1c2f5d3f4708ef77d1c747d5f470b5f67d1c733d1f47cfc37bd1c24356f4716b56bd1e97752f471f3573d1c22d54f478bc363d1e9cb42b3d87a384f8bee8e3b46bba38f26b6e8e129a9ba38aa6bae8e3a9aaba38eb1b2e8e39ce8ba38aabbce8e16aeb3a38a7bb4e8e15ee93a38437b8e8e13dea3a38ef7b0e8e18be83a38aafbf68e3abebda38bf8b768e18129da3dcd1bb68e3ccaada38a9cb368e3a728da38ea7bd68f85aab5a38547b568e55fa95a38b70b968f1c5aa5a3b3c5b168e18a285a3e3b2be68e116ab128dcd1d4b6db347b2a34cd1c2435d3471eb554d1c200593470bad44d1c2135e347158d58d1c7d7da347089f48d1e38b5c347d02550d1f009583470a8f40d1f2a8dfd471f355f51d7d6dbd47467b4f51d662ddd47a11d5751c753d9d47daa34751c5f4ded470c0b5b51c24adad472c014b51c2a65cd4708b15351e20958d4717f54351c7fd5f5470b5d5d51c30858705daa38400a6a8e18e6eaa38eb8aaa8e116259f6e551c2145154788257951d4ddcae79b2a3e921b4a8e116a92a3e3b2b8a8eb71aa2a3aac6b0a8fb94682a38fafbf28feecabca3f26cade0bb94745d74e51c3145d94716e15651c2a3d994716dd5bc16328e2f8af4a385d6ad28e3b46d4a38bffa528f7846e4a38eb6a928e16dac4a3859ea128e2e7af8a38f9eae28e117ad8a3865ea628e13cee8a38ef3aa28e29aec8a3856ba228e3beef0a384b7ac28e183ed0a3852fa428e2bbee0a385efa828e14dac0a3c111a028e14e2ff238e94afc8fee46df238486a7c8fa486ef238646abc8e3e1acf238fefa3c8f091a169efb91e4c8d6e471fdf6b91c2e852e4752db7391d279d4e47f3236391c7ad50e477dbb7d91f96b57647848d6d91d6e353647169f7591f93655647e6dd6591d6ebd1647749f0fa77cc8e2e6ab323845ab4c8f16fae5acc991c5f15c6471f235191c20158647e2234191c5cd5fa471f355e91c22d5ba47e5ad4e91d19edda475f5b5691c56359a47598b4691c5a7dea470ba15a91e8ed5aa47f9234a91c5f4dca470c735291eb6958a471d714291c22c4b49df9238400ae48e13e2d92385e9a648e2ae6e9238f85aa48e3e96c923cebea248e14e6f1238419ac48e3b96d123e711a448e1612e1238570a848e2d9ac1238ec8a048edda6fe238e6aaf88e131e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x17ef5929c5e7d1725d2538bffa494f38a6e253cac9a894e2fcec2538ff3a094e3daefc538bfbaf14e2c3edc538f2fb514b38a717ff7629c7ffd58a70c6f6629c75bd18a7e5937a29fd64d68a70c395c897514e2ffe94538fffb914f1726a453851fb114e13ae84538ffbbe14e16deb8538f0fb614e12be98538aefba14e3bbea853856fb214e136e88538654bc14e2f8ab053852ab414fab2690538f1cb814e2ccaa0538569b014e3da68053d6eabfe4e3f8ebf938413b7e4e184e9f938513bbe4e2c4eaf938626b3e4e10368f93850dbde4e3c36b7938a8db5e4e16369793cc9eb9e4e2cb6a7938fbdb1e4e2a0e87938443bee4e3bf6bb938aa3b6e4e2c369b938ec3bae4e13f6ab938a6db2e4e2e6a903cc5c9c7ffde727e59359c9c54e5a727f59349c9c74e5c7270c3951c9c79958727096541c9c3195fb27174f5ec9c537dbb2716df4ec9c7e7ddb270ab756c9f15b59b27173546c9ff4f53279f593f2c9ad64e3ba6f512eac9c5ffdf2f9959396c6ae44bcb2717c552c9e864d8b27f99342c9c78e57225f9938be2ae64e3ffed9938b5ba664e116ee993861baa64e2a6ec9938a8ba264e3e4ef1938adbac64e156ed193859ba464e3ba6e1938f1ca55f3432717c560c9c2e8d03271fff7f49c29557d270a716f49c78e53d27fd137749c76955d2708656749c59951d2715657b49d40bd6d271dd36b49c734d2d2716d37349c537d4d271cdf6349c5b7d0d271edf7d49c5b9d75271ee76d49c7d5d352708d77549c7bdd552709f76549c31bd15270a6f7949c5fbd65271fef6949c5e7d25271f9f7149c204d45271fc76149c209d05270c277e49c289d792716276e49c206d39270a1b7649c786d5927151b6649c2c6d19271cdb7a49c26ed692715076a49c591d29271d477249c5ced49271dfb6249c586d09271d877c49c78ed712709fb6c49c536d312722c17449c3155512788936449ff4f52c7988938600bc24e2be2b0938be2b424e2f5a90938fffb824e14aaa0938ba7b024f5daa80938b9abfc4e703abf138fc6b7c4e3bfa9f138be6bbc4f0102af138581b3c4e14828f138adebdc4f6626b7138f4cb5c4e3d1e971384beb9c4e2fb2a7138b70b1c4e2b3a871385cebec4e3a22bb138624b6c4e3fa29b13863cbac4e3f9eab138ac2b2c4e10d28b13852cbcc4eca66090ad989c57c5a62717ad4989c31f5c627b1d55189c787586270c494189c7444ec8dfd13db9eaf44fea26dd13f289a744e11ceed138e73ab44e16aecd13845ba344f6f8ad5b4fa89fef756a270ca76a89c5a9d2a271f1757c17944f1946a5138633b144e2cce85138bcbbe44fab5a1536dc89c5f15b2270a714c89c74a5d2270ba15489c5f15922717ff4489c7ffde227d6135889c5f9da2271ed74889c5fddc2271d6f5089c587d82271e5f4089c2b7dfc27ee135f09c5995bc27502f4f09c201542e9ee138be2ab84f1946ce138632a384f42eaf6138402ad84e8fd6c30ceb09c20052c2709f17309c7ffd4c2782136309c54050c27) (ReplayFast.packedGroup 1 0x4329c7ffdf4a79c535d29e564db4a7d2534d29fd64dd4a716e75529c7b9d94a71f574529c7bdde4a7)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 20 ||| neg 38 ||| neg 43 ||| neg 52 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| neg 38 ||| neg 43 ||| neg 52 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 15, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.upC 20 0 [21, 22, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 43, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 43, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 23 1 0 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.holeEC 16 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 1 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 4 1 (by decide)), (sz.scIncC 5 1 (by decide))⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scIncC 8 3 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩, ⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scPropC 10 2 (by decide)), (sz.scPropC 10 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 3 (by decide)), ⟨(sz.scIncC 11 4 (by decide)), (sz.scIncC 12 4 (by decide))⟩⟩, ⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scCapC 13 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 4 (by decide)), ⟨(sz.scCapC 14 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| neg 38 ||| neg 43 ||| neg 52 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103)) (b8 : f 8 = true) (b20 : f 20 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 77, 87, 105, 168, 193, 201, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| neg 38 ||| neg 43 ||| neg 52 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 41 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 105 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 207).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h105 : (2 ^ 105 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h41, h77, h87, h105, h168, h193, h201, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 105/2=52 by decide, show 105%2=1 by decide] at ek; simp [b52] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b38 b43 b52 b84 b96 b100 b103
