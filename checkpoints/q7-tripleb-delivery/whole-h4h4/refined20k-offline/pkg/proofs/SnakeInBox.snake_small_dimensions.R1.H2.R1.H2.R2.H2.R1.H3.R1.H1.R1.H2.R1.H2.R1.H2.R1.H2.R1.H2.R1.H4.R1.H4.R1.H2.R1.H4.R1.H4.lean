import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1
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


def restore27 (z : Fin 52 → Bool × Fin 64) : Path :=
  fun i => ((z i).1,fun j => (z i).2.val.testBit j.val)
theorem back27 (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    col (restore27 z) i = (z i).2.val := by
  exact (show ∀ y : Fin 64, pack (fun j : Fin 6 => y.val.testBit j.val) = y.val by decide) (z i).2

def nearSet (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

theorem Sheet.union {p : Path} {k : Nat} {w d : List Nat}
    (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (nearSet s) ≤ 2*s.length := by
  induction s with
  | nil => simp [nearSet]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (nearSet (y::s)) ≤ l.countP (adjacent y) + l.countP (nearSet s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show nearSet (y::s) x = (adjacent y x || nearSet s x) by simp [nearSet]]
        cases adjacent y x <;> cases nearSet s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (nearSet s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (nearSet s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (nearSet s)
  have b := (oddBudget h hk).2
  omega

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
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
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
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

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


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


private theorem peel_one {f : Nat → Bool} {m : Nat} (k : Nat)
    (h : Replay.Sat f m) (hk : f (k / 2) ≠ (k % 2 == 0)) :
    Replay.Sat f (m ^^^ (1 <<< k)) := by
  obtain ⟨i, hi, ei⟩ := h
  by_cases hik : i = k
  · subst hik; exact False.elim (hk ei)
  · refine ⟨i, ?_, ei⟩
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [hi, Ne.symm hik]

private theorem peel_all {f : Nat → Bool} :
    ∀ (ks : List Nat) (m : Nat), Replay.Sat f m →
    (∀ k ∈ ks, f (k / 2) ≠ (k % 2 == 0)) →
    (ks.foldl (fun acc k => acc ^^^ (1 <<< k)) m) = 0 → False
  | [], m, h, _, hm => by
    subst hm
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  | k :: ks, m, h, hks, hm =>
    peel_all ks (m ^^^ (1 <<< k))
      (peel_one k h (hks k (List.mem_cons_self ..)))
      (fun x hx => hks x (List.mem_cons_of_mem k hx))
      hm

namespace Q7.OrbitH7
open Wedge
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 3 z).toNat + (adjacent 63 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 3) +
      (l.filter w.contains).countP (adjacent 63) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 3 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 63 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [0,3,63] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [0,3,63], 2 ≤ w.countP (adjacent x) := by
  have nine : missing w (columns true) ≤ 10 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 7 = 10 by decide] using a
  have paid := charge w (columns true)
  have zero : allowance = 0 := rfl
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 16 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0,3,63]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 3 (by decide)
  have h2 := bound 63 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 0) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 3) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 63) (by decide)
  constructor
  · unfold PoolCut; omega
  intro x hx
  simp at hx
  rcases hx with rfl|rfl|rfl|rfl <;> omega
end Q7.OrbitH7
namespace CertH7
abbrev Valid := Replay.Sat
def pos (i : Nat) := 1 <<< (2*i)
def neg (i : Nat) := 1 <<< (2*i+1)
open Q7.OrbitH7 Wedge

abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,63]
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

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos, Nat.one_shiftLeft],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg, Nat.one_shiftLeft],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

end CertH7

namespace Q7.OrbitH7
open Wedge CertH7
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 7 t d
  ends : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  exact if_neg (Ne.symm h.ends)

def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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

theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold near at edge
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

end Q7.OrbitH7
namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7

def rank (d : List Nat) (n : Nat) := d.countP (fun a => decide (a<n))
def D (x : Nat) := 281+x
def T (x j : Nat) := 344+7*x+j
noncomputable def ext (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else if n ≤ 344 then decide (n-281 ∈ d)
  else decide ((n-345)%7+1 ≤ rank d ((n-345)/7))

theorem countStep (d : List Nat) (nd : d.Nodup) (x : Nat) :
    rank d (x+1) = rank d x + if x ∈ d then 1 else 0 := by
  induction d with
  | nil => simp [rank]
  | cons y t ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    have h := ih n
    simp only [rank,List.countP_cons,decide_eq_true_eq,List.mem_cons] at h ⊢
    by_cases e : x=y
    · subst y; simp [ne] at h ⊢; omega
    simp only [e,false_or]
    simp only [show y<x+1 ↔ y<x by omega]; omega

theorem delta (p : Path) (d : List Nat) (x) (b : x<64) :
    ext p d (D x) = true ↔ x ∈ d := by
  simp [ext,D,show ¬281+x≤280 by omega,show 281+x≤344 by omega]

theorem value (p : Path) (d : List Nat) (x j) (l : 1≤j) (u : j≤7) :
    ext p d (T x j) = true ↔ j ≤ rank d x := by
  unfold ext T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
    show (344+7*x+j-345)%7+1=j by omega, show (344+7*x+j-345)/7=x by omega]

variable {d t : List Nat} {p : Path} (h : Physical d t p)
include h

theorem finish : Valid (ext p d) (pos (T 64 7)) := by
  apply posOk
  rw [value _ _ _ _ (by decide) (by decide)]
  have sub : d ⊆ d.filter (fun a => decide (a<64)) := by
    intro x hx
    obtain ⟨i,_,_,ci,_,_⟩ := (h.sh.ports x).mp hx; exact List.mem_filter.mpr ⟨hx,decide_eq_true (ci ▸ pack_lt _)⟩
  have := h.sh.distinct.length_le_of_subset sub
  rw [h.sh.size] at this
  rwa [rank,List.countP_eq_length_filter]

theorem start (j : Nat) (ok : 1 ≤ j ∧ j ≤ 7) : Valid (ext p d) (neg (T 0 j)) := by
  apply negOk
  rw [ne_eq,value _ _ _ _ ok.1 ok.2]
  have : rank d 0 = 0 := by simp [rank]
  omega

theorem inc (x j) (ok : x < 64 ∧ 1 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (D x)) := by
  by_cases a : ext p d (T (x+1) j)
  · by_cases b : ext p d (T x j)
    · exact left (right (posOk b))
    apply right; apply posOk
    rw [delta p d x ok.1]
    rw [value _ _ _ _ ok.2.1 ok.2.2,countStep d h.sh.distinct] at a
    rw [value _ _ _ _ ok.2.1 ok.2.2] at b
    split at a <;> first | assumption | omega
  exact left (left (negOk a))

theorem prev (x j) (ok : x < 64 ∧ 2 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (T x (j-1))) := by
  by_cases a : ext p d (T (x+1) j)
  · apply right; apply posOk
    rw [value _ _ _ _ (by omega) (by omega)]
    rw [value _ _ _ _ (by omega) ok.2.2,countStep d h.sh.distinct] at a
    split at a <;> omega
  exact left (left (negOk a))

theorem pinD (x s : Nat) (ok : x < 64 ∧ s < 2) :
    Valid (ext p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : ext p d (D x)
  · apply right; apply posOk
    rw [delta p d x ok.1] at a
    obtain ⟨i,j,_,ci,cj,ne⟩ := (h.sh.ports x).mp a
    rw [ext,if_pos (by unfold slot;omega),cell ok.1 ok.2]
    have dif := mt (layer_eq p i j).mp ne
    have := layer_lt p i
    have := layer_lt p j
    by_cases eq : layer p i=s
    · exact ⟨i,ci,eq⟩
    exact ⟨j,cj,by omega⟩
  exact left (negOk a)
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
theorem Physical.even (h : Physical d t p) (s : Nat) : odd6 (endCol p s) = false := by
  have a := Wedge.tight h.sh (by decide) ports h.sub (by decide)
  rw [show Wedge.cube.countP (Wedge.nearSet ports) = 16 by decide +kernel,
      show ports.length=3 by rfl, show Wedge.cap 7=10 by rfl] at a
  have b := (Wedge.oddBudget h.sh (by decide)).1
  unfold Wedge.bit at a
  unfold endCol
  split <;> first | rw [←b]; split at a <;> simp_all | split at a <;> simp_all

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    (odd6 (project x) = false ∧ assign p (endpoint (project x) (sheet x))) ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact ⟨h.even 0,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact ⟨h.even 1,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.horiz (h : Physical d t p) (x s : Nat) (ns : List Nat)
    (hx : x ∈ ports) (hs : s < 2) (all : ∀ y : Fin 64, adjacent x y.val → y.val ∈ ns) :
    ∃ y ∈ ns, assign p (slot y s) = true := by
  have b := (geometry h.sh h.sub true).2 x hx
  rw [List.countP_eq_length_filter] at b
  apply Classical.byContradiction
  intro no
  obtain ⟨i,ci,li⟩ := h.both x (1-s) hx (by omega)
  obtain ⟨j,cj,lj⟩ := h.both x s hx hs
  have ij := (h.ord.2 i j).mp (.inr ⟨fun e => by have := (layer_eq _ _ _).mpr e; omega,
    pack_injective (ci.trans cj.symm)⟩)
  let a : Fin 52 := ⟨i.val-1,by omega⟩
  let z : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : t.filter (adjacent x) ⊆ [col p (if i.val+1=j.val then a else z)] := by
    intro y hy
    obtain ⟨m,ad⟩ := List.mem_filter.mp hy
    obtain ⟨u,rfl⟩ := (h.sh.seen y).mp m
    have nsu := all ⟨_,col_lt p u⟩ ad
    have ne : layer p u ≠ s := fun e => no ⟨_,nsu,(cell (col_lt p u) hs).mpr ⟨u,rfl,e⟩⟩
    have su := (layer_eq p i u).mp (by have := layer_lt p u; omega)
    rw [←ci] at ad
    have e := (h.ord.2 i u).mp (.inl ⟨su,(adj_pack _ _).mp ad⟩)
    have ju : j ≠ u := by intro q; subst u;omega
    apply List.mem_singleton.mpr
    apply congrArg (col p)
    apply Fin.ext
    split <;> simp [a,z] <;> first | omega | rw [Nat.mod_eq_of_lt (by omega)]; omega
  have c := (h.sh.nd.sublist List.filter_sublist).length_le_of_subset sub
  simp at c
  omega
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat} (h : Physical d t p)

theorem before {x} (b : x ≤ 280) : ext p d x = assign p x := if_pos b
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      (if odd6 (project x) then 0 else pos (endpoint (project x) (sheet x)))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [e,if_neg (by decide)]
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)

theorem row (x s ns) (ok : x ∈ ports ∧ s < 2 ∧ (∀ y : Fin 64, adjacent x y.val → y.val ∈ ns)
    ∧ (∀ z ∈ ns, z < 64)) : Valid (ext p d) (lits (fun z => pos (slot z s)) ns) := by
  obtain ⟨y,hy,e⟩ := h.horiz x s ns ok.1 ok.2.1 ok.2.2.1
  apply anyOk (g:=fun z => pos (slot z s)) hy
  apply posOk
  have := ok.2.2.2 y hy
  rw [before (by unfold slot;omega)]
  exact e

theorem regular (x : Nat) (hx : x ∈ columns true) : bad t x = false := by
  have cut := (geometry h.sh h.sub true).1
  unfold PoolCut allowance at cut
  apply Bool.eq_false_iff.mpr
  intro e
  have := List.countP_pos_iff.mpr ⟨x,hx,e⟩
  omega

theorem forced (x s : Nat) (ok : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid (ext p d) (neg (slot x s)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  apply negOk
  rw [ne_eq,before (by unfold slot;omega),cell b ok.2.2]
  intro seen
  obtain ⟨i,e,_⟩ := seen
  have m := List.contains_iff_mem.mpr ((h.sh.seen x).mpr ⟨i,e⟩)
  rw [bad,if_pos m] at a
  simp [ok.2.1] at a

theorem filled (x : Nat) (ok : x ∈ columns true ∧ mult x = 0) :
    Valid (ext p d) (pos (slot x 0) ||| pos (slot x 1)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  have hit : x ∈ t := by
    by_cases e : x ∈ t
    · exact e
    simp [bad,e,ok.2] at a
  rcases (h.present_iff b).mpr hit with e|e
  · apply left; apply posOk; rw [before (by unfold slot;omega)]; exact e
  · apply right; apply posOk; rw [before (by unfold slot;omega)]; exact e
end Q7.OrbitH7


namespace TripleBLeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x12e82c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x14e86c)) (leaf 0x1f63cc758db))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x12c651278)) (leaf 0x1a233c66891)) (.fork (leaf 0xee1cc33837) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x110619430)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1a432863) (leaf 0xb215c2a853))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x146685508)) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x105603262)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1568fc)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x140850)) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44688b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x138840)) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b42682d) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x156ea6290)) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2fc5089f) (leaf 0xea5cd252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 21 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 35 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 27 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 42 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 24 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 47 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xff5f73ec)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x152874)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x133e604be)) (leaf 0x1b635469853)) (.fork (leaf 0x18622c41803) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x115623444)) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1bc34867) (leaf 0x1ee39c5b8a7))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x14d693524)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62744d81b) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x10ae0e41a)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742a84d) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x142854)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a22c448889) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x124e42274)) (leaf 0x1d636c658c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x14b866)) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1822844f891) (leaf 0xf1ddc256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 22 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 37 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 28 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 44 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 25 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 33 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xfcdf225c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x150870)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x13065927a)) (leaf 0x1e234466891)) (.fork (leaf 0x1f61ec3983b) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x11361f26a)) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x149e8c288)) (leaf 0x1d639c718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x108e0a264)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2b3)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x13be70280)) (leaf 0x1f23646a859)) (.fork (leaf 0x19e27c4788b) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1398c2)) (leaf 0x1b63346588b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x15b6af292)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xee5d5254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 21 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 55 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 36 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 28 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 43 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 25 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(start h 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 39 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 48 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1025fd3f8)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xee15c23817) (leaf 0x154878)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x136e6627e)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19226444809) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x118e2a26c)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1a233c668cb))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x1478de)) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x10de14266)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x142e7e4fa)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16a2744c895) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x128649276)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1cc2a835) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1656c3298)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844e821) (leaf 0xf5de4258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 23 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 38 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 29 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 26 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 41 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 34 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 51 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xfb5ef3dc)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x14f86e)) (leaf 0x2023f47d8bd))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x13d84a)) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x11161b434)) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1b432863) (leaf 0xea1cc32863))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x148e8a288)) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b22644a889) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x106e06262)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1578fe)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13ae6e280)) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11ee36270)) (leaf 0x19e3346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1498e2)) (leaf 0x1f63b4758ab)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12a8a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 21 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 27 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 43 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 24 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 39 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 31 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x130830)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x153876)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x134e624c2)) (leaf 0x1b635c69853)) (.fork (leaf 0x13224444809) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x11762726c)) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21c434865) (leaf 0x1da394668c5))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x14fe9828c)) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422744d895) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x10ce12266)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0x7e0ec1782b))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x141e7c4f6)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x126645274)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1d439835) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1626bd296)) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0xf3de0258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 37 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 29 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 45 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 26 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 41 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 33 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 50 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xfe5f525e)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1518f2)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x132e5e27c)) (leaf 0x1ae35469893)) (.fork (leaf 0x1021fc3783f) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x114621440)) (leaf 0x1ca354628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2d44e895))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x14c69128a)) (leaf 0x1d239462865)) (.fork (leaf 0x1b62744d893) (leaf 0xe35bf37c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x109e0c416)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x2bb)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x13de74282)) (leaf 0x1f636c6989b)) (.fork (leaf 0x16224447889) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x122e3e272)) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x15e6b5294)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x12b8a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 22 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 56 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 37 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 28 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 44 5 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 25 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(start h 5 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 40 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 32 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 49 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x103e00260)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x15587a)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x137e6827e)) (leaf 0x1ae34c63857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11ae2e26e)) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3284d) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x1546a128e)) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2844f897) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x134838)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619431823) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x145683504)) (leaf 0x1be36c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12a64d276)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d432835) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14d86a)) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xf7de825a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 38 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 30 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 46 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 42 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 34 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xfadee25c)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x16c6d129c)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x12d653278)) (leaf 0x1a233c64851)) (.fork (leaf 0x1ee1dc33857) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x110e1a432)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219431825) (leaf 0xee1cc2b853))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1448d8)) (leaf 0x1d639c728e3)) (.fork (leaf 0x1422644b889) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x105e04406)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x188f0a2ac)) (leaf 0xde13c1780f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a66d280)) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2744888d) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11de34270)) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xba1342580d) (leaf 0x157ea8290)) (leaf 0x1f63bc768eb)) (.fork (leaf 0x13e26c4b88f) (leaf 0xeb5cf252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 21 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 53 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 35 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 27 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 24 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 39 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 31 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 47 7 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xffdf83ee)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x17a6ed2a4)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1346614c0)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x18624c41803) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1368bc)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xd219c32829) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x1468dc)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1338b6)) (leaf 0x1722dc4c839)) (.fork (leaf 0xbe16c2b84f) (leaf 0x620bc1682b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x14167b284)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a625c49883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x125643484)) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21d439835) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x161ebc296)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844e899) (leaf 0x12c828))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 22 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 57 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 37 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 41 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 33 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 50 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x12f82e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1736df2a0)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x13165b27a)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x113e2043e)) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17a2b44e88d))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x14585a)) (leaf 0x1d639c71863)) (.fork (leaf 0x13e2744d81b) (leaf 0xe2dbe37a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x10960b414)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2b7)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x141852)) (leaf 0x1f63746d85b)) (.fork (leaf 0x12223c46889) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x121e3c272)) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1cc31833) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x15deb4294)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4e891) (leaf 0xeedd63aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 36 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 28 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 25 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(start h 3 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 32 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 49 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x102dfe3fa)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1816fb2a8)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13766727e)) (leaf 0x1b235c69857)) (.fork (leaf 0x11e23445883) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1378be)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x15369f28e)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x10e615266)) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac32863) (leaf 0xba15426845))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x144e82286)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12964b276)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1942a835) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0x165ec4298)) (leaf 0x1ee39c5b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12d8aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 23 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 38 5 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 46 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 26 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 42 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 34 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 51 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xfbdf03de)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x16fed829e)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x12f65727a)) (leaf 0x1a233464851)) (.fork (leaf 0xf61cc3583b) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x111e1c436)) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca19431845) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x14968b288)) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x10760740c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x18c7112ae)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13b66f280)) (leaf 0x1b235464859)) (.fork (leaf 0x13e2444788b) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11fe38270)) (leaf 0x1d6334658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0xde13c25847) (leaf 0x15a6ad292)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xed5d3254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 21 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 54 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 36 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 27 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 43 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 24 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 39 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 31 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 48 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x101dfc260)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x17def42a6)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x13f8ce)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19224444809) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x117e2826c)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a432849) (leaf 0x1de39c678c7))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x150e9a28c)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10d613266)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xea1cc1a833))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x14267d4f8)) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744a893) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x13b846)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x14c868)) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x1c22844e891) (leaf 0xf4de2258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 23 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 58 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 29 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 45 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 26 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 41 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xfedf63ea)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1776e72a2)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x13365f4bc)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x12622c41803) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x114e22442)) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x17e2dc4f897))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x14ce92522)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62744d88b) (leaf 0xe3dc037e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x10a60d418)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x2bf)) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13ee76282)) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224446889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x13a844)) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x15eeb6294)) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844f899) (leaf 0xf0dda256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 22 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 37 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 28 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 44 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 25 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(start h 7 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 40 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 49 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x131832)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1857032aa)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13866927e)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744688b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x11be3026e)) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b43282d) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1488e0)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17e2844f88f) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x10fe18268)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619c31823) (leaf 0xa213c2684b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x145e84506)) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16e27c4b893) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x13c8c8)) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1dc39857) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x1696cb29a)) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xf8dea25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 38 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 30 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 27 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 42 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 52 7 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x12e8ac)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x14e8ec)) (leaf 0x1f63cc758bb))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x12ce52278)) (leaf 0x1a233c66851)) (.fork (leaf 0xee1cc2b837) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x110e1a268)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd219431845) (leaf 0xea1cc2a853))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x144858)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4b817) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x105e04262)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1887092ac)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1408d0)) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744888d) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1388c0)) (leaf 0x19e334658c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x1576a7290)) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f81f) (leaf 0xeadce252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 35 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 27 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 24 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 47 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xffdf825e)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1528f4)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13466127c)) (leaf 0x1b635c698c3)) (.fork (leaf 0x14624c41803) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x13683c)) (leaf 0x1aa33462845)) (.fork (leaf 0xd219c32849) (leaf 0x1f63ac5d8ab))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x14685c)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x133836)) (leaf 0x1722dc54839)) (.fork (leaf 0xc217c2b84f) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1428d4)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a625449883) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x125643274)) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1616bb296)) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844f891) (leaf 0xf25dd256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 22 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 37 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 33 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 50 5 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xfcdf23e2)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1508f0)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x130e5a27a)) (leaf 0x1a233448851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x113e2026a)) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x149e8c516)) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x10960b264)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2b5)) (leaf 0x7e0ec0f81b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13be704de)) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4780f) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12163b272)) (leaf 0x1d63346588b)) (.fork (leaf 0xf61dc39863) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14a8e4)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4e899) (leaf 0xee5d53a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 21 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 55 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 36 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 28 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 43 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 25 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(start h 2 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 39 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 32 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x102dfe260)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1548f8)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x136e664ca)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x13783e)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x1f63ac6d8cb))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x152e9e28e)) (leaf 0x1d239c72869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x10de14426)) (leaf 0x1822f45a89d)) (.fork (leaf 0xe619c32863) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1438d6)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2744c895) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x128e4a276)) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d432855) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1656c3584)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c22844e821) (leaf 0x12d82a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 23 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 38 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 46 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 26 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 34 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 51 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xfbdf025c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14f8ee)) (leaf 0x2023f460881))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x13d8ca)) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x111e1c268)) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d432863) (leaf 0xee1cc33863))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x148e8a512)) (leaf 0x1d6394718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x107607262)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x18bf102ae)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x13ae6e4da)) (leaf 0x1c23646a859)) (.fork (leaf 0x19a2744680d) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11f637270)) (leaf 0x1b6334658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0x19a1742680d) (leaf 0x159eac292)) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xecdd2254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 21 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 27 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 43 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 24 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 39 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 31 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 48 4 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1308b0)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1538f6)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x13f84e)) (leaf 0x1aa3144a855)) (.fork (leaf 0x15224444809) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x11762744c)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21e434865) (leaf 0x1ea3946a8c5))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x15069928c)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x10ce12422)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xbe15c2781f) (leaf 0x7a0ec1a833))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x14267d284)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16a2744a893) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x126e46274)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1cc32855) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x1626bd578)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844e891) (leaf 0xf45e1258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 58 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 29 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 45 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 26 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 41 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 33 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 50 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xfedf625e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x176ee62a2)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13365f27c)) (leaf 0x1b6354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x114e2226a)) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba3544e895))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x14ce9228a)) (leaf 0x1ca31452865)) (.fork (leaf 0x1762744d88b) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10a60d264)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x2bd)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x13e675282)) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a224447889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12363f272)) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x15e6b5568)) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e821) (leaf 0xf05d9256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 22 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 37 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 28 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 44 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 25 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(start h 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 40 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 32 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 49 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x103e003fe)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x184f022aa)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x137e684ce)) (leaf 0x1be35c63857)) (.fork (leaf 0x15a2444688b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x11b62f26e)) (leaf 0x1d232463889)) (.fork (leaf 0xfa1b43284d) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x148860)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4b81f) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1348b8)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619c31843) (leaf 0xbe15c27847))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x145e84286)) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x13c848)) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21dc39857) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x168eca29a)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xf85e925a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 23 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 38 6 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 30 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 42 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 52 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xfb5ef25c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x16ced229c)) (leaf 0x1f63ac6d87b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12de54278)) (leaf 0x1a233c48851)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x11161b268)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ca1a432863) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x148689288)) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422644a889) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x106605262)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x15787e)) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x13a66d4d8)) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44888d) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x11e635270)) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x19a1742684b) (leaf 0x149862)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12a824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 21 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 53 7 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 35 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 27 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 43 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 24 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 39 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 31 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1005f93f0)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x17aeee2a4)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x134e6227c)) (leaf 0x1b635c69893)) (.fork (leaf 0x18628c41803) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x116e2626c)) (leaf 0x1151c5)) (.fork (leaf 0x1d21a433865) (leaf 0x1ba354668c5))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x14f69728c)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4d81b) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10c611266)) (leaf 0x1f22e45b839)) (.fork (leaf 0xbe16c2b81f) (leaf 0x7a0ec1682b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x141e7c284)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a62cc49883) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x125e44274)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1d439855) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x161ebc576)) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x12c8a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 22 7 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 57 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 37 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 29 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 45 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 26 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 41 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 33 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 50 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x12f8ae)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x173ee02a0)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x13e84c)) (leaf 0x1ae354698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x11462126a)) (leaf 0x1ca334628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1be33c4f88f))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x14be9028a)) (leaf 0x1e63ac71863)) (.fork (leaf 0x1762744d893) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x109e0c264)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x2b9)) (leaf 0xf616c1d81b))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1418d2)) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224447889) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12263d272)) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x15deb4566)) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1822844f89d) (leaf 0x12b826))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 28 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 44 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 25 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(start h 4 (by decide))⟩,(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 32 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 49 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1035ff3fc)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x181efc2a8)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1376674cc)) (leaf 0x1be3646b8c7)) (.fork (leaf 0x13623445883) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11a62d26e)) (leaf 0x1ce33c63847)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1f63cc758e3))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x153ea028e)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14227c4d897) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x10e615428)) (leaf 0x17a2d45689d)) (.fork (leaf 0xe619431843) (leaf 0xda19426845))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x145683286)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2744a815) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x129e4c276)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x165ec4586)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2b4528a3) (leaf 0xf75e725a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 23 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 38 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 30 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 46 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 26 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 42 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 34 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 51 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xfc5f13e0)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1706d929e)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12fe5827a)) (leaf 0x1c234466891)) (.fork (leaf 0xf61cc2d83b) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1358ba)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca19431825) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x14968b514)) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1328b4)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x18ff1862e)) (leaf 0xee15c1b817))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x13b66f4dc)) (leaf 0x1f23646a899)) (.fork (leaf 0x19e27c4888f) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x139842)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1bc2782f) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x15aeae292)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xeddd4254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 21 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 54 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 36 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 43 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 39 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 48 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1025fd260)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x17e6f52a6)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x13666527e)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11862926c)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21a432829) (leaf 0x1ee39c6b8c7))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x14785e)) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10d613424)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf61cc1d833))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x142e7e284)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x13b8c6)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0x14c8e8)) (leaf 0x1161f5)) (.fork (leaf 0x14227448821) (leaf 0xf55e3258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 23 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 58 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 38 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 29 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 26 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 41 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 51 1 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xff5f725e)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1776e75cc)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x133e6027c)) (leaf 0x1b635469893)) (.fork (leaf 0x14622c41803) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x11562326a)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14227c4e89b))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x14d69328a)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x10ae0e264)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x63e)) (leaf 0xda19416825))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13f677282)) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x13a8c4)) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x15eeb656a)) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c22844f899) (leaf 0xf15db256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 22 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 56 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 37 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 28 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 44 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 25 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(finish h)⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 40 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 49 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1318b2)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x15687c)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1386694d0)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11c63126e)) (leaf 0x1d232462889)) (.fork (leaf 0xda1942682d) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1566a5290)) (leaf 0x1f23a473869)) (.fork (leaf 0x14227c4781f) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x110619268)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c61cc33863) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x146685286)) (leaf 0x116a2b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x12be50278)) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1cc33857) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x1696cb594)) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xf95eb25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 38 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 30 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 47 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 27 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 42 7 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 35 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 52 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x168c3104bed82be19ac0ad4beb88e20e441d74be78c2e11c45f34be98806167a5f3c41b15cb185c2178ae508592efe5df861697cb100c22b844e95bb2b7430b4be3871a0da25f0c2eb05b52efe5748ae708552f1e2b48bc7177e2eea5efc2f117bb045416e4bdb85e20b725ecc21d0cf2087a5ebc6b70b9d2f564f682a713dd2f4e51082f714452f4627486b109cd2f3e2a3862e95bf28c45918a3297932f2430a4add95ba2b7c2154bcd880a18825e5c4ff0bb213aa5e4c3c70d3e0f225e3c47107220eb25e2c39907592f0e091815a978303bc30c4bbf88fa2ef608d815c97770eb434f83aa96b72d6c3104bb983ae18725dac61708e2106c5da4bb7892a13a25dac617069217542164bb3837e06e45824bb196220fdc20c83f4975f090411e8b08975b03ac30c4bab8a0213ec5854ba98c3a137c2ef84f4974f09cc1714ba38a7e2e8a5d2c20b041a2c125d1c54116152e8628b8519160d2e7e103820516092e7627b861c973707fc0fe8b049733076c0f08b08972f293c52f4b5996b2236a5cacb5911b12e4e5ac88d697232d6446a4b8f96b2234a59dcb3b0fe12e3659d87ee97172cec3f64b8996761faa5c3cb3b0fd12cae59587e2970b2cac3f04b8396561f7a5c0cb2b0fb92dfe59587da96532ca43e24b7d96521f0a5bdcb290f812de659487be96ef2ca43de4b75969a1ed25b9cb370ebd2dc659b875c96df2cdc3ad4b6d966e1d625b5cb430e792cf659e872c96d32cf43954b3f967e1c7a599cb3f0e392d1e3878b4716661c025b3cb470df92d9630784a496c712d42cf4b6184d602325afc3e107c618ba5aec8ed11de2d6e25b81ad0c392d664678b1311a12d5e28785110c5d2d56074861896a7177c30c80390c392d4630b84330d2a10c25a7c7350e6e2b061bb80550c3d2cbe1c180650c352ca63dc8b110f752cae3eb87d91673186405c80bb0c36101c3104b358f8e19843e44b318fe61fd4596c0d30c312cee3f28b190fcd2d2e3d287a30cb21de255fc78d01121e3a5a6cb4d0f3e1e343c78b41169a2d1459b879f157e1d3c3af8771169a2cdc5a1879f157e1e843c287870ef21db43ae8b4b0e992d063b186550ec92afe3c7878d0e8a19343a34b4d969a2afc59b8761168a1d4c5a08743167a1ccc59d8b2d16622cd459c8b2b1652297452d86c296532ca43684b2b96561b7a59ccb390dd12cd659a86f696632cc43834b2d965a1c5a59dcb3b0e492afe59b8b4516862cf459f87750eee1d8c3b2875f0e9e1d443a287470e7e1cb438f8abf16662cbc37f87010df61bbc56086ec957f1c3c384870b01162afa5a6cb37168a2d0c3c4878b0ef22d243b8875f0ea22d2e39e87350c921cda5a4c7790ec619443b24b47968e1bac58686ec968f2cbc3774abf878a185259bc755162e1d5a5a2cb4316821d025a1cb43168a2cdc5998b2f0e221c4c38586ff0e021bec3778abf0dd92d1659f872096872cf43974b4196822cfc59d872296832cf43984b3f8e322c5438d4b3d8e4e2c3c3944b3b965a2cdc38a4b2d96622cb43824b31966a2cc437a4b3596722cd43734b3996722cec52d8a590d812cee59486ce96732cac36e4b37965a2ccc3814b2d96622cb43794b31966a2cc43724b35966a2cdc52c8a570d7d2cde59486cc966b2cac36d4b33965a2cbc3784b2d96622cb43714b3196622ccc52b8a550d792cce59486ca96632cac36c4b2f965a1b845978b3114a6294435c4b3196521b1a597cb2b0da92cb65968b2f14aa294c35d4b2f96521b22596c6d7165718443694b298c1a1b12593c0090d26002a592c0090d22002a591c0090d1e002a590c0090d1a002a58fc0090d0e002a58ec0090ce6002a58dc0050c7e001a58cc0050c7a001a58bc0050c76001a58ac0050c72001a589c0010c6e000a588c0010c6a000a587c0010c66000a586c0010c62000a585c6130c1e18aa584c6110c1a18a2583c60f0c26189a582c60d0c221892581c00b0c160022580c60900152bfe2f1800a95fb16040054afb8982001a57cc4bf000d2bde25e800695eb12ec0034af38972001a578c48d00052bbe245800295db12240014aeb890e002a574c415000d2b9e209800695cb10440034ae3881e001a570c40d000d2b7e205800695bb10240034adb8712001a56cc387000d2b5e1c2800695ab0d9c0014ad386ca000a568c36300052b3e1b08006959b0d7c0034acb86ba001a564c35b000d2b1e1ac8006958b0d5c0034ac386aa001a560c33700052afe19a8002957b001c19980049577001c19880049573001c1978004956f001c1968004956b001c19580049567001c19480049563000c1938000955f000c1928000955b000c19180009557000c19080009553000c18f8000954f000c18e8000954b0c640044aa3836a0012550c1b300092a7e0d88004953b06440004a9b831e002254cc18d00112a5e0618004952b03040024a93817e0012548c0bd00092a3e04b8000951b01b40024a8b80d60012544c06900092a1e0338004950b01240004a83808e0002540c045000129fe020800494fb00fc0024a7b804e000253cc025000129de0028023000d29d60028021000d29ce002801f000d29c6002801d000d29be002801b000d29b60028019000d29ae0008017000529a600080150005299e00080130005299600080110005298e000800f00052986000800d0005) (ReplayFast.packedGroup 6 0x2e2e5c58b8316ba23ca5c1cc8512012e2e641890e96b32d645c58c95117d2e2e58e88cc972b2e545c58c9511792e2e58e88ca97272e4c5c58c9511752e2e58e88c897232e445c58c9511712e2e58e88c697132e245c58b7b0f9e2e0a5c4cb310ff52cbe5978b8917022de43e64b2f96621fe25b6cb6d165e2d3c5b48b3316ce32225fccbf904de185261fc16d015204da647c983130a317c6474c6d8c4212ac6364c5396261354258848e98ab05240518c5518a52f8631181f305d62f8433782e098cf2c346334c418b5616b46208c3e97c72c3c5f14c7580ee2c3c02f81f5023231d2688c3af0d360ed2687c15d0cd20582686c61701b2197406d4d0b85be188a684c2d70c45341e228861a9a0b114c30d4d03889e186a680c2190c3d33fe589848e99fb169c3104cfb8b421882591cb230bed33e62cf862099ef16943104cf589ea1872592cb25062d33ce58b838a99e314cc30f4cef9626064a58fcb1f0b0533b627c861c99d72c4404c4ce9842e187a673c21b0c3d339610e861e99c7088430f4ce1963e09c266fc21f0c3d337658c841699b72c3c0254cd9961a00a266bcb1b036d335659082d099a7037c30b4cd181b2185a667cb150085333606a86169997036c30b4cc981ba185a663c13f0c3533160a0861a9987050c30d4cc183a2187265fc42d0c2d32f60ec861c9977073c30e4cb9811e185265bc2d90c4532d61e6861499672c3c1b44cb187a218525a0c3c70c29322e1e78614994f0f2c30a4b27964e0c6a5bdcb7b194e1eb45a587a30f4a1ebc1ed86150f1e1e4c3be8c8b0ec602043b24b3d8ec60e9c3b24ca7994e2cf43c7878d16822cf43c68ca71962322c3bf876716da2cbc5a78b69166632245b386f90c821bea5a0c7790efa2d046454cb18ec601c43b24caf81ae185a656c07d00f22c125f5c34917d532ae2a4854f0c5d3226644870c967b2cf43cb4bd397a6289a654cbd31449329e59e8798969f2d3c39c4b2f965e1d22652c61b00c2062463d4c9f8106046464f4ca3941217845054a97814e2a5c09b4ca19282078c4a14c9f961e07ec63a4c9d90f2116c43d4c9b9306150c4c24c9990f2117c43d4c978aee185264ac8b5168a22ca649c887111221e443d886d0ce22192648c9410a06250a647c54b0c5d3236226861a989f313c1a98614968f01fc187816696eb03b430c4abf83420bd414a4b4989a60d042744b37883210745834b458302061c30d84850c292d0e0b9815c969b04ac0948b0497e32fc43114b7183aa18725b9c41f08422c1a594cb0d06712cae28f851b160d2cee11f823b0c592cd64a081eb1285321e6438b3516762cac5be87d516522dcc5b88b4d16862d1459b87b50f461edc3b18b49157e1d943d283a90e6d2afe39e8751157e1d943b187a50f461d143a38087076e185255fc75f0e9a1d743b98785157e1e6a5b8cb710eda2dd45a5878096e72dd45a58b730f0a1e745a687b6966b2cc43ff4c87902620446438801166a200a643cb7d0fa22e145c68b3f96621ff25becb7d167e2cf43ce8c8716e61e1a59fc7b3167a1e5c3c6878f0f621e9432d87a2967b321c3c187811692322e5b78768990f2dbc5b8876e96df2dbc6438c8b167a2cfc6448b4699172d3c39d4c87965e1d2a644cc89190e185438483530e15322630e86190e1600f43844c878e12313c3854b1d91822c744614c8591f62c6c47e4c83921213944854c81990218544d8826f135d32064d78bf9136131fe50085d714052f4e5e98a2305de28825e9cbd30c452dae51f8b25148131f65238b2714912dce5b8877316e62cbc5a2874e96e32dc463e8b4f16d531f6597874c96bb23bc5ae8621035e23b263dc13d0c352cbe3a28b2f0e8d31e63d187a507de0fa45854c77927625344a78941128624d433f892a98eb01440254c7389a215a419f84e898e32c2c637cb17161131b62e085a698d727b415489ee98d3174c2e74c67871e0cf419c4c65871a0e3c5834c63898e17442e74c618a5a187a548c61b152201745844c5f9306261460885510c3d31760a2861a98b70b743114c59885e185a56bc61507962b5c62bc3d516153156325813698a70524051813898a3135c26e8b06989f00ec30c4c4d85460a945844c4b80e601d45824c498a1a144c5854c478c3e14c4355853295af18541e58ad7078d3116297861e952304f40a08a911887052c5844c4187d60fb43174c3f8b6216b42d585af16160f9461ec3e70c5d30ee4f685b313dd30e62a68553161530de0998647026d2f860f98be0986b0fc41f9862e9867132c5834c3194520c1c5154bd39442288c5e985e50c3d30be230845d0c5d30b617a8218985716d42dd862e9853164c2c88b06984f082410083931825309626684e89847074c30e4c21905e210a60fc879029a21ea578caf10996158260ec27317e52bc65778af109d1306e155862c9833168435685a4982f28445908a1297ff15a45ff4c1582fa2f0a609c4c50ac130464c182431309303e4f689ef0b82170c5854c0d83e60b72597c063165e1852605c95f12dd30264dd8b1f13792ff65168bfc980f1a0c16f4c0588aa186a601c27505b130065df8add17dd2ffe1c984c50d6a158256fcadf146d2ff656f8a3497b32f6430f4bfb8b5a16ac3174bf98afa09b430e4bf787260eba5fac4cf09d12fce17582e097e30b8433682d697df)) (q (ReplayFast.packedGroup 6 0x328448b8d1c991b340c3528c8c967f131c2e74b7b9b4e2dec59f88151b6a37ec6434b3f967e321a6dacdc5100131f64e38d7b1391369e3e380ab0f91328e65186211b4e18625b6cb6d069631f2580cb011b6a187a6fec9a50ae2268a6fdcb891a4133c6678861e95ef0e8c1be8cb296930d045a48af709d5307631182ff183935a60788d689bf3171c2e28cfc9bef12442548cfe9beb00d401b86150af218726f9c3a3074a2c1a5d8cb07185210145d84ac5996a2b145a04df187aa0d146ca8def8d320eba6f6c3d707b218ba56bc61516160d3c56b4deb8c2a0f4c1bc8cb497c70df45f14de988ee0d245dd4de7896a16a26f2c0d11bc7060c5f64aff8c42177457f8cfc9bc313ac57b84e89bbf06a46774ddd8c2a0d3c30a83811791376e1ef83dd0c5d37664ad8daf92da25ec6d74dd797562c2c24e84f09bab07945844db182fa36c26e9c9f113e62f544f089e29ba3124c67f4dcf9052041c4154dcd90f2118c43d4dcb85762cbe1798b249697259c4bb8988970b2e145a58b2e9b93247c49a4dc7905210e44154dc5905203e44154dc39306092c4c24da99b5218726e0c84f10ad36fe05481309b3b14046ce4ae190f2119443d4c39930630e44c24d059a0a2b846464dbd892a33fa6ddc2cb0c3136e608b8119160936de0b980c702bd36d646e81a311bd2c0646e84a311bd36be69e8d551a7e266c6a08b691b5d2bae5758b010c5d36ce4bd898c9b6303440ad4bc382fe2f0a6d7cd45139e36946d6c9d91b5727944f84da9896a177c6764da794120b2c5054da599022d9c56f8ca9171a2ff45cb4da388b22c2a6d0c45919e5367e42b886c9b3b0d1c6cdc5d509d61a9c2764d99868a13ac6c38acd0d320eca6cbc15b0cce0582567c34709d62b3c62c4acb8ba212842748acb09e136561a283d5076533c65d18b0b093633c26c9c61507a60dec65a4d918c46046c6c7c2f1196d311630f84a10bd631126c6c3490bb613a26c5c56f069236261ba84770759361e5668acb075d36161e9837107613316181861a998f331c3318cc499a3185c668865f19a5360e30f819f047a338a6c0c62306062f7a6bfc33f1651317630d8149015e31726becc411ada0d0c6884c19983218826bdc5970c4609fc2ca862097e316242c28bf11af30bfc3104d77813a03146754d758c36052c02e8cc69aa7187c1b785eb0c3e12846a94d7386e60f4c1d84d71892e33fa602cc050d4234126b5c5871ad535be07d8101175d35b62d785b11615317630d8cc30c9e31726b5c49918a5307660e86229ad302946644d678c3e0bc40288d0097bf2f7c3114d658902186a6b1c127024a2c126b0c19919dd357e07880f5175d35760598cea9ab7185c15f80a9199b33343328cae9ab303c407a8b089997185c01680f51995355e2578cfe9aab26344c78c1112ee25844b34d538c3e15946224b4f9396269c5a74d51930e265a6a7c96512f135364b289749a9725144ac4c83990624c268ec91b1261321648d8936963b2c746424bd390fe224a5b5c87f113131fe64488689a27214c4344d1b90a621ba5bbcb7710852cc65988820971f201c4104b8b9662206a5c8c807103532565ae8c95128d2d766418b5d1265320e6418b9117162e3c4724c83990624725c8cd191722346c4554d199a2e346444a4d179a2a345c4404d15991234544354c899912344c42a4c8996ee32244224b7796fe2ddc4184b7f96622dfc40e4b31970e2cc44044c7183de141428381ed18e12dbe2bf84a6970b2e145b74b2f970a1e4c5978c7f0f552e1e5c28b8716d61e5260bcc1717a532066408d1c9a9327a44fb4d4793d627d26a2c9e913e9350e4e889de9a8327444ee4d3f933e2cca69ec981132534ee4bf89929a7326044c84d3792fe264269ac95f12e134ce49e89509a6324fc4a84d2f927e254a696cb79124d2d6644f8b589a5722845ac4d2990ee222a693c8751115349643b888c9a47212c42f4b7d909a2182643cc8710752dee643883896df1e4c5c34b85970a2dbc3b54b858ece1dfa5cbca39172d2e3651c8a3c9a4334844124b3f9a42208a643cd21190e209a5c4cb89101534866908b3f171a2e145bd8b7d0fa534865c4880e9a3f2e244064b9794762e5a56fca2f15bd2f4e50f8bd29a3b28745e94ca9943632a260bc9ff182d32064fe8c1696cf27ec5b34b33935a2cca5b4c9ab16d130264d48c09190226d2604cc09138132564978b5d990624625bcc8eb16f12e064748b809707239c5c14c8591c62e2a641cb8f190632144708b5d11e1321664288fe9907320c4864b5991622d625cac8af17292e4e4568b92963b22a45c84b8f9a362e3c58e88a7192a22da58ecb1d1189346e4488d1990fa345e4338d1590a2344e4208c89905a2dde40c8b7f966220125c3c7a9165d2cc663f8b31170e2dfc3e587a716ed2cc659887f698ff1e445b5c7670ef52db637d8b6c98fb1be45b64b97972e31f45b58a4498fb31f45264b97972e31fc5b58a4298ff31f45254c17982e283c63f8a06982f305c50b4b6796ce283463f8a0496cf305c50a4b33966632044dc4b33981227125b4cb69190226da5b4cc0913852d3e5a78c8113652d3e60489be96f32de45a78b5d11f12d3e642890696f3320c48a4b8197022de45ae88f696f332144824b819906244a5c1cb8317022d7447a4b81990a240a5c1cc831221) (ReplayFast.packedGroup 6 0x2c7675d8b1c972b3aec5ca4d2b9d7634aa5accebb16b12d7675d8b5c99073aec6414c959d7632526fecdfd16113b7e0be815a964b0b9c5924edd83ee148430f4edb84b207c41294bff8af22ffa76cc56f06920eb263bc93b18ed3b5e054816d1b7201440984ed5993625ca6e0c887192632746e04bcd86060bfc5e6861a9da70bd40984ed1905210f44154ecf983e220a766c2e9164938be4f689ef0b8638ba6eac94112862cd46ea4ecb956e2aec6784ec996362c2a763c13702663a6456083ac9d8b2d140b14ec382da2a2a609c57518253b060698c149893250462489429ae71874164803919752dce59b8b730c2e18640b68d0e9d4b3a9434a8d729d7f18043114ebd87ca0fac6074ebb914a3a644514d219a42205c40f4dbb92ae25540fb85210c3d38be4f68e2f13dd3a7e74f8dbb0c3a3ae62ef8620953304c454c81329acb2d140b38bed0226359275bc38115893ad63118b9b1b1d3ace07b80f30c5932ce1b68cb29d632d3473b8cea9d5f200c5c78617106620d46e2881517213ab64c4898b193625cc6a64bcf8a8a2f3a755c13715162a545cc4ea996a62d52633c1f70a3a187a555caab18cd3a9e12e862c9d072b647414ea586e60f4c1d94b79826e192c09c4de580fe37926a1c0fd020a2eba633cb3718cd2e0e43c815510f5337e30f8cdf0c96338a712c15d0ca6058a692c62305da397a694cd291a4a21e443d887110ca19c44314ad9875e2b641d64e7b9cf6188a599cb331c4935065998d4097272e4c5c14d219a4220da712ce251a852c0671289da97032e045808b7912513a8e5c089249d432e044914b69933a2da2742c0831d093a7e16786189d3b02041ca86149d3702041d386149d3305e423e861697e335ec5f84b6396c618826b4cd690c2d36f62618dbc97e7163c311859517e52ec65588bb09bbf09ec6ef4e2f855e38ba6e5c2611b9535ae28d8d6a96cb38845b24c87990e20aa5c7cda7171d3a5e5fd8c4108e60ec2646cc8d0c353a5627184e1160d32e630a818319713a4e2ea8de09d2312842e884e89d1f266c5b44e8d9af6163c65b4e8b82e205a43164e898baa3a1e1a484e89d0b02145824e839bc22c2a740c6210b5e12b467d4e7f8c460c3c62d4e7d968a365a73dccb719b639da73ccbb1160d39de13b827916092ec65568aa908822ec273ac07700f62c126c6c4a11b1934fe69f8d409ce7097c3164b4f98761882733ce67169e18b2627cc4f0c3130264c48e279c4e26646044cc794ea29b430d8c4300b2331a738c829021220aa737ccc70c3539b61d88695076539ae2238445160d2a363d287a30126383c30a4a8995122a32734cbd5181e18825a7c941169e250a733c9431282079c732cc910c39398e4a0867f12852d3e28181e90c3935466a88b4e9cc314840f9861e986713446194cb9807232e2546ca8d0265397e3118cb70d0a342a72ec6150af22d025d4c61d096a2ea272dc61719a6190c6644e599c3e02046f14cc586f2331272bc3a10eca2e143c7878d1c1e01bc3bc8b8696c7177c5b14e4b87320dac2218e4a9cab03240658b049ca7185c1a4847d197d2a2e0988a8b026d394630d8863193a21b44414e098c2e0d247044dad96ce38946d64e0393e22d9a63bcc771c05393e07a80e0988705246214e4d8a46149c5834e4b8a4e0dfc6594e4990f221ec64c84670c5d377e0fe81950372377a649c8891926218c4364e479ada33da5b8c61d16e219ec6114e4588ee3902721cdcd15c22c2a720c56906920eba71fc0771c75306e4f689ef18d6306a71ec10f022218b271dc05f19b538be15382ad0c422c242e08e2e9c7338944ec4e378cea339271ac26b0c3938ce2a98d6d1c632c541238b089c5f2c545854cff896633fa6b8c4cb1ae138b630e8c911291315e1e98c569c571854653869d1915345e0988a930269300e31182eb1805313e01e8c4f0c39347e0ce82929bb3185c0548c7d8056032c6574ce98c3e33a43408d009bfb2c645854ca3994637f463e894f12ba25246ec4daf994637f463e8dae9b4b328c6d24d3f9bfa34fa5a7cc7d1bfa2d3a604cdfd1811369e6d38d1e963b2c0458e4b8396022e0a5b6cda716da345c44c4b8196022e02696cb011a592e266d38b8896632db46d38b309a43369c6904b5d9b4e2c045b68b5c99072db46d38b01190531fe6d38b6d18fd34566d38b6d1a2932565b68da7160232544ac4b8b96da369c5c54d199b4e2db468c4e2996da369c68b889296ef369c5b68b7696ff369c5b68b7e970f369c5b68b86970b369c5b68b849913369c5b68c8910dd348e5bd8d2296fb2dec5be4c819946320260bcca3182d2d9e6518b669a8731f46a14d4198fa35025b4cdfd16d12cce6fe89a11665389e63e89cc9c4b31f44e74e23872e0e6c5834e218946068c30f4a7f995e29fc6644e1f819a033c5824cc3816e330a70ec1630cae059270dc617057e32bc01780311775386660f88869c2f18845858d6d09562fba5adc1af16b536f62588dbc98e3250463889429c2b21e40ac887a9c2707040e18b049c2305bc6874bdd8c460c0c5ee4e0f8f4a0f6c3d14b4b8c3e258c6088b4a9c1b12642ce4e0b82fa058a704c477197d381e5b68da7102e2dda702c1dd03be18b2594c34d06762ca2701c92d0c3a25344a78e01994224d46ffc917123d321e4148dc50876185a6fdc9491296))) (q (q (ReplayFast.packedGroup 6 0x3bd270bcabd156e2aec70b4fa9960227927d3ce771e313e960918c0c9f470a6434482929c5b0d3c7154ded8b6e37b25a1c619102e371468a4f8d9006185c30c88171b8a3e32625cc4b1685398e7998e631c593e8649a8f8e9eeb18047ba862306223e6a7cfc5d717ad3e767be8c1f11053e6e31182731e392bd64c18985048a09243164f1d9e3a188a57dcafb15e93e4608d827d04f63e427ccc5d71f113e5e44d8b949e570c4408d8e249d9b0c2412e8ecc989b09cc6268f2a9f2b20cc7974f9384e632527c8ce8502b92bde1b78af69f1f25247994f759eea18043114f758c0a3dd25afcb5f1ad93e365c88c209f17047c0908b049aef02b46bb4f7586223dd430b8f8b018e18627c5c11b0c2e2d0c03980750c022ff257bc44315ed38f64c189851e9a09241228e3c99af076c66b4f898d46173a652c0b319493dae7b589ee9f0f100c2d883ff08ae3372656ccad1c753e16099865d02693e0e61088589b5f30846894dfd930626146e18dfc9f03100c2e18c1899630de46584bd38396245a791c921126937f62a98dfc9ecf25247998966995f185c15f81cb195d2df64a081e5128537ee6fd8f329eeb18147ba4e5b8c2e05b40638e5a9eeb3dd45be81150c32185c0b680c702fa0c440b14b7d8c0a2df2757cf471636390a5bec803171234845be8f310ef22e1c7578f2f10ba34a430d886310e2370469586170c3237147ba8f67132a159c4f0897313f2223c0b680c70236226c5ca8b810c020c4450c8d0f1c4a058c74e86151dfa039c7ab8c21102e21647918bd3112e2c7475d89211bf63a8c63b893b1e663cb46978d351f02274c0548f1d1b5e332414089ec9f03185c0b680a91e3a0a246644bd390c6186c3bc86150f1a3ddc7078e2917a632744274f7f9bb239da7bec8591e45376630b816d1bb131f663e86169e47218c728886d1e453dee44b8eba9ef3308442c886c99b7013466d4f778ef218543c68e0f18fd3dd630086229ecf0c547b34cef834e33ba7b9c2fb05ca316a766c1771d993dc617680a9057e39dc14a4d199a322c727b7cd7b0b0a369615f8c949b57351471c8dab1b493db66bd858f1e392d1e0b6811b168d3dae15682af1611378e03f8de29ed30d142754f678c2e18040b68f67018e18627b3c6230c0a046c0ae808501062ff63118e771a493ab64b489771d5a2ff44c44c8399062d746a58f659942245a7b1cd1d1a952bce24a8cfe95f32be45798bee9e5331447944f61989e3362548cc5d15213d7e58d8c569ebb0d0c1ea8d109ba312a46e84f598c023d627a9c36d166d2e765ce8f5295cb185c1a485d515c93d6e0bd816902c53d667ac811b0c453d6615982b51a493d263508f489eaf13647aac5790ac13d4e7a48ad69e873d0c3104f518ace0eb25a3c183168d3d3e5d18373188d355e24c8d56988b0dd46224f4d9b862c247a5c983048e26126fdc92d0c3a248449a8dfa9e932adc55d8f4495af37ac56b4e31930626146e18e3118712e7655a8ab91e892f8e1b68be295eb2bd45ce4cb195762ae462b8cb10d2e37aa7a3c8791e3e21ea7a2c6211ada33f460c84ab08062c2a7a1c5f316c53d062018c189b1f188c0fc8d8e9e7f39b41d9834b195d3cf66418d4a984f15e46134f3b930609144c24f398b7216fc3174cf98c4233e45834f37873a0cfc1d64b9d8c3a2e7434b8cec9e6b05ac0bd81629aff0d446bf4e0788862f8a59ec5150aea15825fecc1112c132a66548bfc99471acc2b3851518630e4c2bb85609b7736ec6188ca29e373c6c59e8e069b5f30c46d74da5986236926a5cdbb1a952db659e8f1b16d934d66dd8d34981736ec6054b31967a2cc2641cb3d1e36320a63fcb3d1e3631fa68acb3d1e3634525c5cb3d1715346659e8f1b1a3138a659e8f1b1c512dde59e8f1b16ed2dfe59e8b7e970b2cf45c24c219e363082644cf1b167a3222691cf1b1a452dee78d8b7b1096218256fcc3115bd2ff66188bfc9e6736ec4ad4f319e362122797cf1b108d3cb66dd895c988b15bc6224f2b81520bb414f4cf99852101467c4f298c3a15ec1a88cf49e4f18842f98585096a33f26d1c4571b4533ae04f8cea992b02a41768294974b2e9465b4b5d9e3636ec59e8b5d1a96350c64a4f25983e218a791c885109e344a5b5cb6b1d753c862e98eea964f09a45934d439256398c4964c319862350c3108a290bea28aa618cc310c35350e514830514552df678d884916f9324e4398c929adf35bc6a18b3a9e3f05640aa8b089e3b046c6924f1b907a047441f4e198c3621944388e189e33188c17581f9196d3c5e31182011e2b0c0c77a4f13928214344a14ef58c463bd46844f11812a0242787c27904ee3a12786ce3913c93c2e26a84db160d3c266f68f0788ea3902782c17f1cea0582781cbd316393c061318ce184be338277fcbaf03e6088a77ecb3d0c2a1e347078b7e970f2e1c59ec7630eca2cf404086149d9f21644368ece9df7365c30b4c0d8606303277ccea112713bde26684d3160d3bd63448c5a9de709d46924ef1973205447024b87970e2e14707878e9ddf0e0429e4eed9d0a099476d4eeb8d66173a774cb4508d62fb2773cbef0d5e33da753c2571d4d37f6123854d1bf93b9675d8883112d3b8e22e8cdc9dc32a545844b939696389a68fc61702da02a461f8a7f19922a2c54a8c4d1a3e2c2275dcebb1725) (ReplayFast.packedGroup 6 0x3eaa7c2cb991fa6014c7c24c55822605b462a4d119a220ed41d78ac10ae234026aec113019a02846ae4d1782360bc468b4ae995d22b9c5a850098622180465b4cff892e33fa625c5691be131de5ad84b5046d32266448f7a954b262c7134b538c3a3a7c5a98cbb16d719f46604f2589422fd62e88bf496db06545d98cee9b83031c30c4e378c3e38dc6734e1990ae38644398dc097130dd42b383b09e432cb47904fd787263f5a7d8c1a1044532265c38da7103e3e5442c8c891f623082653c6151ada2d7c1a78ca69e733ce44f64d538c3e147c6a94dcf905220ac30c8dcf17112d265a48b0a9f3b18043114b2f857a2cba610cb871b4e207c7ca8b9118423e744278d1516da3c945b54b358ade0d241d54c59869231627e4cba11f912a7e6118a9f19752df662b8e6c9f27302c69b4e6f822a39ba621cc431f253f4e0ed81e11fa53bc66e38ed116153f4e7e98ef0992f00e464b4fdf9f1e3f7c5be8b351e8e3c0a5cbc587172d36362b78d8c9d9f0e0430d4bd18ade0d245e84f8d986e04cc5608ed8971303fc5844eb1813602b47584fd382ae054c5844f93815e051a620cd7d18820dcc7364ba387022e8c25685f30a793e7e5948b0697e30bf43164b5f8b5616b45af4b2785fa2c9a631cc4f00722d0263dc61b060202dc63d4cc38c360c046614ebb9d7627b27bac03303c22dc27ddc26504a53db64418b949e3f118c7648f1e97df33f43508bee9fc73a847f14f498c4216147a45003868a0f541d74f599d3e18147ac4c05980a186a5b9ce99075d3d667ac83111eb2188c28e8b729eb318647ac82c50592187480186171eda131c7dd8f7518c614845f84fbb9f763e7c7c94f6d8c02188a7accf5906223d6430b816d0c42400c30c80c71f9a039c7b68fd31dd6175c7fd4fd38c2e0ac40548cc89caf25347964f598c4614747ac4f778ef218543c68f771c1e401a658ce9d1961401e7818c9d1c513d667ac8f74a007400c5b9851d0622188a63fce2918fe401a5b9c2b51ee9400e30c8f5913f2400c28d851f0a3a188c08d8b731cae400c28e86231fa6186272bce57132a02140418bfc9caf223c30b8dc51006395c5c78f950c36218c5c48d2110ba21c46e08f971f1a3b3c7bd8ea316f634a4695851d0c46031c7e680e702f62a947cd8917123e31dc49d8d2f1e5a147428a85210c46046c7b9851f0a362dcc4b989e11896402478e4c4b8c46046c30b816d1432223c431861b13a602a478e82ed1ff6334413c827705020af453c8c4b1b6e27b47338e771b762a0c6429007026140261448ffaa00f3274781500581e231c2801cf591ee9395e5c28e5703061e327fdc61702da3fea800c4a109e53ffe74c817306ea3cda7fec12b00ee365a7fdc0a919913fe66ea8b1718913fde30e892d19423e827ddc62304e60bb408d8fbb0542342a7face43162a3d1a7f9c5671ea92da64c48b689fe307cc6c84fef9d5a2da27f6cea312713fae4c58b689f673ecc6244e3b973e38ea7f4c2071c7d30d63d28c350f453f7e496861d12423ccc49a891719423e3a7aac3931ea9385e08d8bda994b186c181812519492e5e24c8cfe95bf2b7c5cb4f498c423d2470b4db78c2e18646e2881710063ee47bb4e57970e395c6db87789f73046c0b68e751f712f6e0f98bda958b18542bb8ac49ca339447bd4d8f9b1e1a2c7ef4fe78d1632da6abc58b1aad3f965c28b909fc724e47f0c94d1e613f761008fdc9fbf07e45ed4e0b818e382a70ecb451c393f7617f8d089a6b031c7e64b47818e2d1a5c0c9171e653e7642788571a363e7268ec97d13193cce6428f8f1e6632444968d1c9c53213c68a8f031e4a38a2778cef1029e3812758ca6b14ce3ac2658ccb10c293b5e5348a611dad35fe264838f1afd34ae6958b8096b32d645c04d2d9a5634b25c6cb591a592b7e56f8b8c9e5b3cb469a4b4b9e5a25b2798cf2d12d534866908f30972b22745ca4f2f906a3cba7bec3050c4217d4183861a9ddb06ec7764fa79f4e188a57dcafb0c39309e2b48c269ee73dcc3114d578a2e355a606cc0d0c453b2e55e8eca95572a9c5554af78a3e2bda766c2c11d99381e1b58e06988b311430f4fb19f623df2756cead16953b3e7678f7c9fb705b47954fc998523f227bac6051ee93ce679c89ee9a9734746a58968963b0bb465b4f438c4210147a14cdb80ae336a714ce2916393dae7b589ec9d7716e44f74c3d93da27bc2df89ef181e3af42dc8c3c9f633ec47674b6d96da3aea7ecc5651faf15dc7e24f759eea18043114f759eea0c3c30b8619018e05b408d815d0106021430082511fa9341e30d84050882341a7eac2ed1dcf39dc65b4f758c323dd465186150306185c06383111f993ca630e84b51e512b1630a83810c4217cc6f58cb5158a35b47738cfd080612b462b4fd38c2e031c7e680a901ce396a7e8c399073a2c1a7e7c2eb1cbd3f360b6811b02c53f2e1bd8cf29b7f0bb46df4fc99dee2bcc5834c959cee32527e3cc211a353f1635985609f873a646684f3392963cca7d8cfb111053f0630c88171b8a2d727dfcc5718ca0eca7dec7a5012a1e8a7ddc29d0cbe0a5a7dcc18302cd32ce6598b069f6f17d42f88fb58c46080477a4fb3963237527d8cc9d10c93ebe2c28eea98df27b44f78c0f055e0ab46374afb8c4212ac57d8cfc9f5b18842d784ab19f93eae3118123061e)) (q (ReplayFast.packedGroup 6 0x185c2ed8cbe9e5f35ec1398f42970f2e1c79788171721412e03f818302b5352e6a58976a0933c0c6e78daea08f3f1c7728f7b208b307c5984c55900231544314e098c2a1e347078b8a954f36bc6da8d12a073069c5dc4c97992e318a5b0c03916c12db6250856509e12cc64318dae9dc716c421a8ee2a02b0d242b484ea9fcb0a6c33b8296970b2e1479788171fc9398e5c78f831cc62002691cd232029410e8218b309e63253c7984b4b929e2d2a796c94f1e5934be4a68b4a9d473a8c6974f0b9d4624ea750cea11a5d2e564428b949ef722147bd4d219a42216a68dcd2110b92dee6908b7a9e373c6c68d4d139e36344a5c7cf1b10b12e1e5c38b8e9b4f2e1c6d34b85970a2e3a5d7cbaf0c3d29f653e861895632ac47854a6994d22db26fac0371be92f065d98bc09e530e8c7944b1f8ada2c7a7d7c5df1f5d342e68586229f033e043104cef837233ba5d3c1f3174d3bce77986229d9f060c7674cad840632b2532ca6520712c961308b2494e306945384af3899a2bca554caa9154d2ab65568e08972f145c5cb4eb1819a3ac267fc4cb0a4633fa80acd29202a2d62820c4dd2081410e5c28da6a0830d44555503f8c36219460f8edc99eb186c4318c9d1db92fee15f8b409c7b38f4085810d15e92ef60b68bbc97cf185c6338be71d262c2a58fc4fd07ce2c7a660ce9f19812c0e5818bfa95932b2467a4c6786922b62731cdc50c313fde7fb8e631f1d391e72386209cc3398463386229d373a6c1cf815aa07b188c1008e7ea077062c5934c8b9e06404c7688eae958737bc5618c8aa07329a40cb8f7098d3161463450358c32060c81a8bec9ddf17cc7774c2d8c3e01446165027837a03448134cad94d2299c6564def9bde0eca664cac1009e0ec26ebc463029a186a7b4c9830a9626125a8c6170ba62d425d5c56f1d253d96496861d1a5e34cc7b28ea095c306745844de58626379280ace191f2d30962e8849718493b7e70f8ede9adb35b43104a938c2e028c5498136975f2ebc80a8b08964f0b345934d318422083c09850358c3240d473a4b2582ea0c2c1608b249acf187c0ff8d669a170bb41398d0a9a5f34bc6988d4312713c2e30e857909623c2c67a4b91970e2e4272dc0b71cb537362b484c51b9a2b845d58f691bad2a5630f8b2b1889304e7268c129dc3207c7ca4a87850627b266bc62303f239fa538ca7714e2335a63dc1231c152fde62b8bf69d270d247494b5f8c460bfc1398be09d07133c30b85d51d053b76438888698b3175462c4fa18c3a24ac6488fa0983b188c0f98c1c9d0715a41a48ae5159e3a0a684c61f03e60bc471b4c078c463f7460382ff0c3e34242b38edd1f89308640b86190c2e200c6104e358bbe38d45a94d6d9ada2fba7c4c5df09b23e22581cb0307ba2d7a66bcbaf0336335a603c62305fe301a7f8cff10c4540de81b862097c7147c5f14cc38b5e16c456b4ced8a2a33b430f4a7d8c3602dc53e8cc318f62a1c7704a9395262a546644ced8a4a14a46c84e5b9cb61862609c569182532fe65f861695932b246765037880618842d8858519f540d601c8619016a396e1648b54a03b2c1c619901c94e729dc53986170146356472d4fcb86e63f2a819ce5b01ea185a818c61507b215cc65a4ea99d3e3aa2610cdc5184140be4f68e2f050a2a2a816c28b051e04c2815c0a914fd403630e81bb20193dfe30b82bf0d123b5c7bf4a7b80a62e6254eca9d14f62c126afc617057e185c6b48d5f175e00b46684bb78ade2eda814cacf16153f3e7e78622974f0bac5d3502785720b1c15b4d838c3e07c46c14cbf869232fa7e5c3d30a823f2a7afcf5f1611409619f8e909c9f00b472750239d3e177c5b84bc19cee2c145cf8cef832e33ba5d3c2ff174d333630b816d19992cd66c5847706ea1a7c59a4af38b222bca5bac61916ea19145e05021966e30a47754bef97de188280fc6210bbe3eb2770cee101622c2280ece4d19fd406e35484ee968303c405280e0982b387c60a4ecf8c2a2d140be8ecf16812ea60dd8ba8a033187c0f88ce49647389c60889889aaf135c6ab4fe78c463f9c62d50018ade0d242ed9000985f30bc59150178c4609d41868f1c979b3df417f8bcd18312a8e75e8f3895432a8455182929beb313c6fa8cf497e30bec5f84f298ace0db45be4b1d963a188a644cc1f15c2186a61fc2ed023630fa77dce9908de05726d8cdb11df53ee60638fb896ef2ddc6444acf959e185a7efcfdf0c393ffe2b28ffe9fab3f543114e0995623822553caa71e513396672861e99ff161c67f4b538bbe2d4a758ca631d613dd67ba861c9b1f363c3114e179c2e188a5edcbdb0c453f767ee862295e7145c5794c078c46301c6844f1f88ca3c7a80ac0531c6d404e5388a6d1b9d404653b8a731b9d3bee760817d1df53cfe1d88e991e7d3bee2e786050ba63bea55fc0a9057e2afa666cccd0c2d403e2f385e90c5d40365cc8bb89dc32dd453e8ee0977318745dc86451979402e74c847102c12f9e30b85d506922f9a6ddcd4d1549382630b8b370baa38226dbc25b04aa3aca573c61518ae2c2c1bd8c8a9a030dc41da4c65960e3bdc632833f1bc2315c1d74e0987ee3822794c61d0bbe3ca26b9c34908f60eba53ecb7514fa2d5275ccd7b04ea09cc75c8b3e99cb014c1208ce496d71874164803916d635ca7d5c6230402) (q (ReplayFast.packedGroup 6 0xf6462b8aeb15d20be42f64dc9925a3dec6e48fde99cf187c6738053048207c47108bd895cb185c2ea8ae499cf187c17a8053048207c46734ae595ca40a2783caa31e0e3ce25f3c61f03e6014c1208ce6959f38bc79c847518cd326643c887b1932390c2338b5698b33a3c71d4d5d80f63572546c6190c02187431183110c0a375631186150306046c5b08bfd00f6033c5f64ff993da27bc7c782af1ff13b766d3884f20862e34496861d1a423b747cb8f651df2302c6d58fe11c0237544368a8d170a215a5dacbb50c2e316421384cf0aaa2b3c5f34fc7909e3f1a676c5d506920c4408d856915e23f14730852719da419c59b82791cea402c7414fc79f8e3db283dc235045a316a813c30d204d357603b8d5d1ce93f965fe807b17d92a5e119822b18b52d3e13b8e1f169d3dc60b680a905da046c73b8f7115162b8657080a7152e3f92832c0cf20c92d8630a818300ee2d82813c275204d410e6908d2896e738bc6078a8b1d32400a7fcc5c31ff1363e08d8d8e985b09646164beb86922fac5b981629e8f3884560852b19cd2a664f68c1b050a2a6275ac62302360bb475a8ed702da01ec7128ee703fa3952624cba318ad30be0b88e0495d32ba46174e019fc23804624905f1e8e3b9255fcabf0c2d38263bc8e089d9337ec30f89611d92410a809c84f18de303c809907a9d93213c6e18f4b1d924122822c9d30c3e258482c89671a7625dc69f8d271d1e38ec7868c091a92380e4c189851b8632042a98e0315bd37fe72b904f194237fa7decbdd181a39847f9861e9d9341845c18e309e9f3d3c5854fa193a634dc69f891712561874772891f1f4224d47648dab1a963ef46374f6d9eda41145ca4ff79fee259a573c61516162b9c1bd8e9d1cfa2f2263ecc7d1b72347a5e8c5d517a141ee6d78c891e053e564eb8f94969f39d45f64f3d92563cf430e4bd597aa2d3a83cc623061e3ad483bc083010a3e9a55fcf7f157d30b630f81fb18593ad6311811b05ea2ef476b80cb019239dc75a4e119c2218043114ff79fee3e82770c6010c45373e414882b1ce2373c0818ee0a0eb0b541698d0e9ba734e46048d3f13aa35244f189f31ba53b464fc8ed0a0e7415c6d550718af20e4c56b4d5d9cee3572708c6011c2141b62a48f9e9c230c447084eb78aee3ada708c11b0c0a384403a906c9c231814708506fa0be37f46d54d4b93a636ac6d98c6f1d1e404c82f8e3b1b5e3e3c6a54ba38aee14545d1506d9c2201cc5fe4b21844a089c5dc4ca781a23c826edc5ad0b56376c6534fd98a2a3f6257acaf51642323a6dacdb5170d376e1bc8ddaa0d727e45b34ee785d63b9a834cee5208734dc821506785d609dc8044f9f88fe120c3174d9d898e36726f9cdf31f3d3bfe1758efea0cb03345e04d639fda247c5a589351a7e3e3c6a28d551ac5352e7818d4b18113b266488d2e9d7b32046048ebca08734fc82c8d451b66358a770c24d049e18b275ecfa91d7938ee4e98e3a9f630bac7d84db59b6a3b82701cca91c5e380a6e9cc811ba52e165c28db5208538ee4ea8e3a9b5734dc6d98d3f1b553b466408ebd93e2374e6e98ade9ac732047478dad9b5a2b7a60bce031951374e5b38ca89b5b36b46544e3b93a638ec6e98b6719522b7c60b8e399a9238e45ea89e09a8f24ac30e8c911a652c065808d469f2b2c044f34e399c72351a71dce3913cd349e4be898e9a7725ec69d4b7b96f6349a694cb7b1a51320650c8c80995328646544e5b8592396a594c41d165129865308e3a956318043114aaf955e2ac2771c3fd1dc53c6e5c78f1aa0b341645344b8f970e2e3a62ccc590c2d2cfe2ef8b3e95932b2457d8b0aa087410c7ca4a7d981634e27d0c9171f412eb607c8bac9cb7186c72d8a7d006e358a551caa307ce3af25a4c39f08363a0a5b0c05f16c13f8e48b861d125632447f14fa1923e3e82771c4031dc52ca62ea8b291691371e6e38ed11d91418e2b58d849aab25cc6aa4edb84ca06ec76d4c05877230126aacd551a8625ea5a5c9731a7634dc4bd8c1112c2415a6a1cd2f1a862d2a5b1cf6320be37f263fc7a507de1e8a789c8630c3637ec7c78f1318fe2ae45b14a69925618747f68a689fef248449a8ff69e7b324479e506190f6375c43c4c4994ee29d46ea4ab595662ad4624505f94da29bc6ea4a6999223f82764cec91b9d389e57b8d6b160d321648b8b81190a2d2a756cead1c4d2d8e5468fb29b573a3c50c8daa9e4f18842ef8f269bb7376c65a4ae38696334267ec621096a177c67e8ae316c529ae0f98a6b04ee29a282ecf8f1695416e2b684fd09d531e67d98f629e273e3c6fd8f1318f141667f68e00a0af247c8264b8b9f063f1a63ccc7918fd4136785904c9f7b3ef45c54cbf8c2e100465f4e6f8c3601841818e6e9ae3392c6b84ce38c3e06841758ce296d718740d5826b16d5415617a8fb09d7b3af473483ed1e7138067f08e011e613a1e60f8ee49937213c8234d3d924224b46fd893512ce2d2c4be8d3d1a8226344c78c9b12e625da814c617175640a26b8cb071c9a12cc6b8504b861e412a5eccbd90ae23a1a829c921190941465a2848102b539962b582590ac1336e03b811919b53ab64b98eac9bab3754732504f9cae350c796504d9fc23cc46a1cd43126940ae30b816d205530ce6198bb7160d3eae31183031f5530c62b48c30997f) (ReplayFast.packedGroup 6 0x2b3c6d54b7f8c0a188c1888dd499db15d430b86230622046c0c18c030bbe1754676839d07323a6c61480d31dd5300e31181f3180530d662f8c34985f05a46174d9b8692366a578caf10c02188c1888f9aa02b133c2ea901499a705b40638cd29693185c2388b4895e32bc430086229e130e4c784862e9e37213c4008b8710ae185c78d8b7f1c29372e0b88dca9ed7187c0d08f6b00a633a412f8a98a007400c6ca8e991c01373e30f8829105639c46e781031ce6338a578c6050236186430e8af106220bb483280a902da031c15f8fcd177a04c47278a831ee200dc0df802b01c23aac0738b70a0cb18745789065037618641888a8d0726185c08d8a6b0c020bb478e820104ca40f413b82791ee60bf47428d0f1f763a640b881691d4e38141618cbd184608c401b8e7b15823b62832c61d15e2328449687791b4e213c690888f10022e1c6918d3320ca258460583110c0229ac546861919463c7413c827712e6265430b83930ace3a942fe85f91c323e5c42b902713f2046c1768e0f13c218844e98b73102e2e447648863183e2f740be903b173e081c0678edf17d6058c6ae83d702e205a43c68af51e3641a2764c86d1d9238567728e1519113b264f08621125a274c7649044a0cb0c443008a8d0c3218745788f1d04f209dc3bc884f111e20045c3885702360bb47078c11181a4194431878d10da344c7bd861d15e2328449687791b4e213c6908801170e348c6998e191f2e3fb472b83110c0229ac546861919463c744b989950c2e0e4c2b38ea5204e27e408d82ed1c1e278431089d3102e2dcc6d58d2f1bf638a47818e151b8d2dce4f6828516e52afe73a8ede94d72bc430f81a112c6180430c861d06220bb46508a8d1c1e24b43bc8da7109e348453581f317ce18141c986b317ba223c431902702362afc70b8f1d13f209e47768995152e25cc832878d170a215c70c8d231f2e34cc6058e2f102e3822832c18318ea39d48328bec9c5f274c30f8c111a6e34fc436896313c218844968c8920b236cc6d58e8f1c5e38ec5598b93202637ea644c84f208e3b946448dc6952f3df4176861f03e62f7430d861d152e15dc11782291a12338c0288e6517822ecc29185270a722c3401b8cf91d3e32ea672c61f03e20bd46728d8316113d7e5458a9314fe3d7c79f4e01958236fa6b9c39313da27bc78385c10b86315c6b94c3f95062ff2578c605122e1de46d3884f2086348430c8a8d1c1e2bc4300862306220bb408d8c3f1c02397c13c82771f721e345c28e191a5a215c80b89f912e615bc0b68dbf158202a454580c713c2274c4478fcd177a382c7cb81851d3a2a0c742861b10c63d946ca8bfd132a21b453c84cf0bf217f471e86190c3a2a34300862306220bb408d8af1187e380472f827704f2031c5de8e850bfa17e4267816d1b7e2a0c5fe8a79006e213c3bc8e0f1f721e345c288571c16218c43689950ade2b0474e8d95125a245c6d38d211c32223c7cb8ef9208634b47b2861b153a3f340c28f35202e27e40548a8b1a62084c10a8f73165e399c72b8eb519a63d646ac8eb304c62a7a71ec961181638f42b78d95125a18747528fb31d6938f66668cd3057a0a0407a80f11c7a27b47578edc9d6b245c4f0862113a639b47498aa31c863b946b14e018c4618641888ca30c0a031c311811b177a020c0428bfc987f181448b87791b4e213c8218d210c322a347078af10c02188c18882ed02361874310861f187e397c13c82771f721e345c28e191a5a3034431885710da405c4fc8c1112e6258c0b68dbf1582031c05489e1125a274c4478bbd20f23e5c74e89951eca3be42b485f90bfa302c7008dab13da2a8c1408f3e987f188c30c83110c0a188c1768ed7187e031c0b6811b1d6a3f345de8e0b20f22d1474e861b1d6e17cc1c085690aee133c6188cb51cc2148c2938fd5161a29e458384051a06375c78f8c5701ea3a4c6684af18c322a3430086230622046c1768617069217545788bf71a96181449689170ef2369c4278d2110022e1c70c888f1f2e3be48218d2d1eca1804579901713f2188c176811b0622397c13c827712e62bc42b786170c32187454685d510ae0d2470789e10c42274c4ca8393099e3a945d58bb715ca3bc440b8e991722343c81790471cea37fc48f8d630f1a417c55a8e291bfa2ed25fbc4cd176d2ed66428daa95e7186454686010c460bb4188811b15e218845798ca31a97185c3118e5f207a09dc13c8e85099e2b9474c847120e92b962b7861706922eec1b68373166e2b92578c9630c3e185c30c8a8d0c02188c18885d5109e0d2408d82ed13c2188472f9017181a304470b8d7b13f2186c4318f7d15e2352c83b84cf0ad23a4c5da8d0f1d32157c7418bf70b962b745df8cf69a9725cc3bc8801170e215c43686170baa245c6d390431a4238646968623062224b430e89d3132a18142b483930bf217f42679015111e3a4c64c8f97102e3b947b28ef9172237fc48f9059169636ac49a8d3f1a963c1a5dac39108d211b45da4d4b8a1e352a578c61f0c460c4470b8f7d05da046c606861b1cbe09dc6bd81f30c2e18642ea834920f608a45789077193e133c2b48e1f09d23d1c5e34af18c3e188c0f986170baa0d241768569072615dc2fc85fd099e40547eb8af11d2613a429385350a722d947a38b3715fe2dbc5dd8e6d0bde))))) (q (q (q (ReplayFast.packedGroup 6 0x245c6428d431e0637346e44a6d94da29d2645c84f1002218c689861b0c2e322c7144bc39cea2f0a661c5ab0b5a3e7c6614d759d3211c47124a758c3629d46ba866315212cb6596861915e22dfc30086230c0a185c53282bf01520bb408d8dd914e605b406390331ee22a2c6df8c7d15c22a0c5408b09150a18846bd907502ca067455085df02fa3e8c63b861b055a2fba570c0a905da2a2c5708da4965b1804311811b0c02188c1768b2d04e60c4472f50218416083470f904a967f175459f4b2d8c0a180459690210c322bc43008621165a2dfc61690170c460c3c2ef82ed09b2157c2ab855b0bf217f46f19041040240f478e8fb71d1a09e413b8e851a1e3a646de830f1d0a343c74c82010ace18840c1904b04ce387c5878cad00be33241ed83c307760efc0488c63155e2bec5838eeb179936f66de8e85161e2f8c1b6837d160a387c7098ee91ea23d8472e4de3965a186457886011bc61852810cfab0c3536f62ef85d51b7a40827b0c34b1ec130b6311830f05da187c61681a104b207e466b90771f4e337c0e1822504a52cb63028b2d0c32186c578860109b2188c188862305da3ef455f8614965b1814596839315e218843008de50ace405c82085df1eae147c28d85d5204137963008623062218642fc8de50f1a1884578861916fe180430f85df1b9606844478b2d0c46405c78e8bdb13f235ec7be900701520afc69a8fa3168a3e046369070a00f2bc45bf86010c462cb42bc83930c32187c8208bdb200e187c0f984d9034208a47978cdf1c9a3992803c97305fa06841768be703e63dcc6e784d91f7a218c60887791b4e213c6908e0f170a38647cb8d230c4217f44b1899513c2274c4008f1b1a263a8c6058817200e24848268dab1ed62c546b94ded9bda315a775cea5030639d45f6900b1c3e3d7471f8b0b199237b62de8dec965b18145964abf8c460bb478e8bdd04f209dc1038abe965b180431183110c322bc43008615030618842ef8623202e3c746bd827904ee39d45f68b2d0baa3baa6f2c61f0c460c445a7c1830c463c7463a8279169d2f463bc878d1c122a9a628ccfd1e8631445644ded9bda315a56dc4051bcd30b630f81a118592e966338c0e96ff2dfc300862306223e6a5bfcaf10c322dfc5d2860115b618145724e0392ce35544bb8e0295cb188c187811b15ca343c041808517f92b962638e9902da2b9430b849517a12b6e5bf86010c460c3c30c8af10c422dfc56d86010c3e379475c84c70bbe188c30f81f905da046c7fd8e8d1f313fee30b86230c3e07e408d80c702da385c8158ffb1ee635a417e8db69d73188c0fc85d508360c5475c8d909bcb2e946f286010c3e2dfc311811b20f20c3c83b861915b607e431082ed1d1a2bc426385df0c2e17542e78ec119ce186c5968bed168a2ae455d907099cf1864300862316fe0c3c30f811b20ee41e430b8adb03f218841768e8d15e2131c2ef85d50b9e2cb45f681851d82218c30d881712c61de46d3884f1a422e947078de50f1a2e1470c888f1f2e245c78d9057123e364473f907502e205a48218d2d1d42302c40089f913c2274c6088ce718d634e46e38e291e66259c68e8d411a8a320456f8ca916ce27c47868b691a9e15a480a85fd0bf22d747498c989963031c69a8bbd168a32c256dc601202d38b61ea8e2c9ae715e42b48d731546303c7368adb163d37966f286010c4537965bf8de50c322bc46f18b471691379630c8af10c422dfc3018de5098e177c5eb4e0393c218844e98e8f1e1a35247018dd2974b1854300862316fe18645a38af10c322dfc30a86011692378e31182ed168e0c3c08d86171bc6175406980cf019a3ae45d24db79b6e33925ebc30f168e378c30b80d30baa2f5a635c61f18d6306c5438b3b04aa337a7aacf8116152dfe310891715e218644e987791b4e213c8218d21132a13142b48b7f1c1e15e47aa8bff0726398431182ed0622400c2b48af1098a2dfc5ff862306220bb47aa8e6104ea046c65b500393f21814447811b171a32dc7468c5b04ee09e47be8aef0c2e200c0548dc502da031c8018d3518f636fc7dc8b8702ba2a2c5a2861b10c61e3477e88571c322a0c7e390471faa3a8448f8a791e16413c66980f51ab23abc58d88171f82346456b8f3319fa35547568b4b1a823162577c569098a2ffc31183111eaa3984302811b18b63df474685df06923a2474990410baa2bbc59f902101a6106456a8ad115a62eec7df8fbd1d323b146824b7f8c02188c30c861503060c445bf80c70c0a3f325bfc60515e2324448b87791b4e213c8218d2110022e1c70c8d2d0c3218843008b7f125634cc7f189d30c322bc430a86010ef2369c4278d2110022e1c70c862116fe324448b90431a5a24ac699905b10ae15a4262861706922f2c311831102360bb43c7899513c2300c67689f90c0a25cc6ce8d9b0bf217f44478c11181a13f47cb861b10c63be440b8e4910da3e827f1c9611816274c30a905b0ad2131430b83491796188c188878f132a27844478f971fc6405c4fc85df1b362f442fc85fd0baa13f424a8acf1e0e2cf46b189731e3630d46d54acf873a0e648104fa19cae3e8282dc6170692188c188811b05da15a4262899513c2188430f8963180633b460589f90c0a25cc2fc85fd0baa3a244478f1d182231d482d8e211f2e09dc5f38fe31cb2) (ReplayFast.packedGroup 6 0x3a0467f86151c4a3a6430c81830072365c74d8ffd00f6361c7738e771736368c5888ceb203a2ce419f8c7315b2166c2cc8b0b1c8e337474f8bac99ff186c2e886210b0a33fc740c6210be612747408c73080a35c2679cc4506223072630c619062231140f98fcf04f2323483382eb183a18844f08c1112e617f42fc86b30ad22654496861d13f22d243bc8dc5018e318430a878d1c1e0e4c6258b8519e62f541468289051e37144f0856913f2223c30a83931d7a15a46c68e910696333275ec817122e218c3bc8da70c3632745bd8b8d0f1a18547078b851a3633d47cb8ea112c6302c496861d1c123e0c728891f20ae24d46d98ebd12ee259c7c78f13100611dc6338be71f6533ce4e98cf3122e223c5a487791b4e1e3430a8e0f170a346c67a8f971df2218c30d8c9d16f62e3475080c7062237144b98375166a200c5c78e51123e37fc49a90371b56205c7984cf392c6319440b8e08976b3ddc5da4c6593a6223c48b88630ef2369c30d8c9d16f62e3468d8cf51f2e3a846058f831ca2415c6d589ed154631bc1408e45205540de4f68aa305020a1479f4cff8c3618842f98cff1c9617442b48fd707260e0462585390a6a368c81b8d0718ae3194585869919e5311630c8c45062205f469a4c458c322d246468b6d062237140638f9b0c422784622888f122e218c3bc8da70c3632745bd8b8d12c2187c4ca89f90622328c59a8803170e346c67a8f971d42302c6b18e511f063f6c77e4c458c2a060c69a4b6d96921acc30f85fd0bf215a418885d11d222db46228d53067e15642908ef7152a35e477a4c8d991a2bf430b85d506922d2423b83111e3235ec13985690aba157c7418bc51d12378480d8d9918ce2bb62e58aed18022c2a646cafd16923cdc30f4afd86222bf483b86190622031c5de4efb8c362d1431083111692031c0c18efb0c2a0e046469031196a100c20283d718ae12b46fb8c2b1bf2319257ecfab1692157c2ad8afd0c4232147658618990b18641888afd0c42186c6428fb512c2223c48b87791b4e157c5a4861f1b16200c5c38d1b1a522e3467a8f971d42302c4968ef90bfa17e42ab89d313c227e46e280c7209618543c68efd1c1e312c7318e51181e205c69e4ecb8c3617cc30f83750ad23b2c72580c72096185462583811b463f2c6838cf11f92100c7ff8e1d191934f64968917123e24d43c6897310c6186c30e87791eee3c4c69e8d5512ce35144bb8c811fde36b2607c61506ea27b44f78ebb181e2a8c2df84591bd633148368cf29fdf25cc7f74d6392e6274c496861d122e247c6b19045126a3fe260bcadf18de305a642cb490ab631146e0831120ee2ef2798c61510c6186c7988c8512c63ddc59a880295fb0c441398fdc9867360467a4f378c2e11dc1a48569178a0dd479b8c3298c339d40c18d969cff0c3c83b82eb03f2365c09d8e7e9867185c55683490baa30ca701c9731c052a5625085eb0ade0dd454a8c6107f62bf474b859ca037185c59b8e829b0f0d146cc8d87203532fe30b834908ee32fc6128b36978b0dac5e24b4986222d226a7cd4f164534766088d1c96c7304469c4fef9fde2d8c5b44f418c4216c47a04b498c0a2d226b1cd63156a258430f89731ac6415c8374b49969237047924ef78ade162c2c68b071dee4092792cf2516922ef404280830c022ff280fc615203e41c2792c6011f36180479289f9099e15a44ca8b2d0ef2369c4279043122e223c5c68b4902da348431089e1187637047128bbd0c2a1e3474e8e0f15ba324c7cb8ea11fe2187c4b08d8d1fb22b2c605880312e6308448f90571e163d7c8308b431e062e046aa896712ee3af46fe8f1d051240aa7afcb4902da37047128615177a3a7430082ed1ebe3c727f8cb2d0c423fc42d8906115720bc43bc8da7109e410c48b888f171a34845a4816d0ba216146e08e2515ba324c7cb8ea10c2a383c5de8e9d187627843008f2513f215a44ca8bdb182207cc6c08f7d0c36218c81b840310da373460c8ee512e6186440b861d125a247c5e88ef9209e350c6e48f031b663af40548977151631e44b44ff1969205b46e08e250c2a2ef474e82f10c023d7c7f84add8c2a383c3c6877910ae2e1430c4f5f899e15a45a48b2d015236fc1448ac11ebe3cfc7498c569e4b1804779507392c641ca6c9c6150aee364a5a4c311165a185c1a48b490c3e15bc7924b499692180417881f31fcd2d265a48b2d15ba15bc30b83491e492b765968add1d3a185c2ed83490ad20e741cc8c25166e2c1c1fc8e531a1e186256ec56915ba3a643008ca70c3e186483b8d0e994f2b7474c861f05e22cb431085850c02185c6538b2d0c2e0d245fa8e21132a245c3bc8da7109e410c6908801170e3864696888f1f2e3a844b18c0b0c3e0bc43108c3b13c2180442b8c89165a185c1a48bf5093a4054300861f05e22cb483d8bdb181a07cc1148f7d045e186c7a383b3159a18646e6903718ae2c2c1f48cb8991325cc6068c1117ce218c4368c890c023bca644c9f90c32205c5c88c8920ae36cc75e8977169e37544b3878d1c1e2bbc6458dfa994f187430c85df03e6329c62d8d7502c63df430a8b4502fa15e45ce861a9b9b14ec29c8fc495bb15a4300861f0c2e319c1a48b2d0c4216142ed8bf5202a3a0c24e8d8716162b742e58e471efa2f6a75ece8f1a722ccc6a28ebc9a87)) (q (ReplayFast.packedGroup 6 0xf4c5718db3125a177c7a24cb7851e0a4465b4a698c3e328c31182ff13c23df46b285fd12e60e4c4ca86170ace258430e892b14d23fdc2ef84d9181625dc57d85f91a4e3a3c5998fc30c460bfc4f08f7d0726185c2b38375191a3d047ee8c571b6640146f74fc393a63c346a48fc31da13c5631181131e2930165e9861f0726180431186190ace0dd47e28617191a0afc0638d651a6a05b40548b4502fa386c79f84490896301269ccd391daa3cb25e9c6190c2e1804063862304023c3e311830f02362c747878bbca0a7223c3bc88171b6a186430b8dc510062e447bc8ee5191a414c5e9816d1ab53f7664682bf15c629bc7184c4d9aca2ec42b38fd11b1239e255ec61516c2311268ec12902562f027fbc92b1fed2b8e6fe8f4d07aa029479f4def8ace2e246f78e9915c53fce5958ff294fb3d9c53e8d1d157929fe648905c97ab2ccc5ea4a7d982229f2549c617057e0bb40548a9314fe2a2c6268b08957b34fc55e4ba39a7e2e8a55ecd4515792f566a48ed09b673c2c7f08db31d1e2ccc7918f6712ee30247d48d4919022b7c6548bd520d53e4618780c7023605b47c88fdc974735146d98abd99023a3c56f8f0d20d632a255bcab7157a2e8a6dacda71b6a1862835c9f120d53c2e4908f0a990327e46404e579cae34ea796cf2d1a75302e6058d3a9a6f395c69b4d399e5a34e25c7cb8f19253e0e7c18c929f1f3e3c4b44e699cd2185a641cc831e79330e66186149bb7376c30a4c4987aa312272dce5b0c31398e7318c9a986f30dc7634ee79dce188a838d0710c292f465e88618a0ef195c83b4eb79d6e1852553caa70c31299e5338a609cc72e147314cb3861e363a6a3cd2b1a8d388e6918d469acb359431086011f3535961888d649e9f3d3c30f4ba19742388c6594c4d833a31326b2c6010c45377630c80c702da18542bd8ddd1aca38b25abc47516ad358642786190ef2369c40b8db510ae1e347048c9a9b130cf46c44b85970a18625e2c477069215a45e24cdf834205b46af8cde9bcf100c2f985b10bbe16146f34bcf88fe120c5e74da186f236825a6c1f302562d3473b81a71ac12b964b98c111b65323664686010236188a689c7790c2a1e347078d129e37205c30c86151c1e2f4264dcc9b1b8a3c6a6b2ce9d1ac9323664686010c453f0e5518def068a39a2637ce75012139a66f7834b1cd231bc1b880f51f860ec2603cb8f10d938b671686149b430dc41e98da0991b18143008c8d06223bca646cc8d180e2b9430c8b490ad2185c1a48477178a3cdc30f8311030638943108e89073a3a6c61480d3167d2b96603861706222d2430a8b350c3e0e4c7128e88980f301c5728c8d06222cf430c81831b2e3ff403d81f31dcd2cf62b484c70c3e1864063818320963a6c59e4c078622301c30d8fab05d630327d5cc070c3618541c9856915ca3234263861f1f562cf2603cc070c422d2430a8393189615a45728c8d062217cc30c8ecb05d607cc7468f4319fa35fc6098e7f180e18842b48615072632345a4831115ca186476581f305d63a342f98e4b0bfa17e42bd84c70ab641dc77d8d969aff18542bd84c7067e35fc1a885c91bc22b9a765c3930ad2131c30f8b3d0a2a3c5c7654c078c2a0e4c5728c8d0af60c441398c069c4b0bac0f98fe695cb2b941888dc102da3892572c619191a15a430a839315ca265461383111dea0c0c5a48c61155a27846f885fd0bf215e4707878d12e632444fc888f0ef2369c6e280c7170a346c67a8f9720ae309c1888ef50606186c7be85df07262d242b48df116da16147d68fcf1e823d14144828f18ae0dc479f505793a6415c6088fcf206e205c48b861b193a1de46d3886316f62e3468d8cf51f2e3a8430a8e0f0f1a38247318e51123e3c2c72b90730c2a2cd460788031769415e4e989170606186c64e87791b4e218c5bd8b8d1d421854707878d0c3e258459a8c0b10062e3c728891f20ae2d2c7858d3f1c063ccc40b8f76a06f39a41b8903695cb18646468311018e2b9483b8bbc95cb1854572861e955b185461382ff1de93186188862105fe323430a8c271de932361888b490c3a32342b48c610c2e2ab423b8349178a3a4c7eb8b0716923cdc30f831118392c1e744839d160e2c4c30c861503063a6c06780cd16c22c12749cb49191a318479b861f0ad2185c17586b31d2620042fe85f9132a1874188877912e6303460881f31f9e307483382790c42278430c88171722319c2b4861708ee0d245e28cbf1e6e258c3bc8801170e27e41c98c4b1b0a3a0c77880d318c9319e30a8b6119e53a262b4861708ee0d245e286b31d263a242ea8e8318ce366480d85cd15d93f5e2b48fd70726148c80d4cf39cea31160c18e1f02b531866308c4506220bc46064c618c322d24188888f191a1acc6228c6119e618844f08e811df2060c6cb8ffd00f607cc7734ef993a6186c2f98e4b122e218c3bc8da7193a2dec5c68569132a24b44fc86150f1a383c6518fd707260e0462589630a46186440b8dc5170a382468d8e6319ea39447cb891f20ae3a8477c904f16c634fc789880308ee319c7228e7915562ca41de8be49e2724b448b891f126a1e344e988630c3618743bc8f771e26259c68e8e8f1c763c346a78d491ec6320482f8c169d03186c6308cf30c4217cc5a48c8d1c96311435985690c3a0c442e885851b82) (ReplayFast.packedGroup 6 0x27bc75d8aa30b7e32d47cf8563158536a630a85771c9635942f983930c3a2aa46d48c51096a30a457f8d93179e3682561cac31cd1364630a8a631d1a17e430c86011dc23e542bb8393191a07cc5af8d910c3a2f7c6518cde9b2335942c285f30c2a177c7168f271b223d125efc30f1db53dde4018617111e3ddc4318bdf02763f32793cd650b0a17cc30a85df096a38b47938f451dde15146614d918a6a3682746ce8d0c02188a746c6071d19337e30b80c719bd35ee5388b089d1b3e540f986011d1a35ec6c84e8d9d1a3df430a8e0f0f1a1de46d38b851a363e1c4008b8f1a52223c7cb8d2b14c632747ca82eb0c023e944318c071dca3a8c6468bf31db626545af89e11aca357c5d88477194230444b983931b12258c7c98d3f0c2a383c3c687791b4e2e1468d8f8710022e3c694888f1f2e34ac5318c9d1f2a0bac3008fa510c6301c7728ea3182225cc4b18f931d1a0bec17e8f7d191a2fcc76d899516be27846af8477034232840f990630c32205c4968db31b962f9c6e78f769a7f274c69f8f0d132a1854707878d0ef2369c5c28d1b171e34a47cb8d2b05d63e944318c071dca3a8c608897312c63e4c4e98d3f05f60bf45af89e1191a06840f98619102e3f847bb8dcb17ce373a7f0c61520823f82786c92d20b22b947478f0d1c72312a746cf950c02385a7c3cd5f191a2fcc7ca82eb03e635947c38e8d1a3a2c345e28c289f0f3e1c4e986191b8a1de43c686151c1e2e146d38d1b102e38247c18d29111e3e5c6958a63193a3e5417586011f4a218c7bc8ee51d4632345f98edb132a031c5d389e11aca357c23b8ca1182225cc1c98ba51efa352464682bf034235942ef80a91f9a3e8c5a28f8118da41c26a4c92d1fda34dc69f8d8912c641645728e8f1e1a35246254ba59f2a180470b4c4b99022f4c654906b0ad2312c5d24d899aca2ec423b83930ace362457b8c4d17122cac74a85611ba20ee41e08be518ad3f8678589d3132a359430a85fd072613642bc8e2d0bf23fcc4b18fe115ca3a3c7868d4919022f4c6548d7320d53e1e30c861514c63e541758601191a2fcc0638ba7057e2c946af81a103e63e1c70b8d9102363dcc0b680a9177a3d6c17e82871c0a393c5388d7d175e2d040158ee71506359c68481c5164135f623b85f90802174c6b285850bfa0e4c2b385eb15ee31347528d7d1c19357e7ca86170c32180464680c7057e07cc08d816d01522ef46ec8bfd1abe32bc5419054a0a7185c30c80c7191a0afc0d0905314e640ac5de8dd9192a2a0c77f4cdf82da02a46578cde9db706ec76d8083010a2d347d34ba79f2a046c5d34f878ba611dc30a839314c635942ef85791c5a3ebc7a4842508463e1c5858c571a012fce7ca81f30c022fcc6bd8d9097e73e54531861d0c2a359430c8bf30c022d7c1758fa51ede185c23b81f3125626543bc8da70f1a383c5c28d1b1a5230cc4478f971a8e218c4008b351efa418c17d82fd193a301c7728fed072615e471684d90bbe17f46468afb102e17e453f8f77105220ac6438ef1087e2c5c6d08dcb1956373a59ace171f2929fe4e98f9516be27846b285fd07263c8c53f8c91166a35cc53e50638c2a0e4c2bc8e2d1aca177c2c28f4520c6368a7b7cf951aca32340d08f6f1c0e361464682bf1f2a18546b28a630c3218045af81a1072618742bc8e2d09b2177c57d80a919623d547d14e079b0a359453186190c2a3e5430083930c3a15e471685df0b0a3c3a6c2cf950c023df470b4f0f9c2e32c417f8f4497e718541c98a630c3a15e426c8d650bbe18647ca8bf31f2a18640f980c70c023c3a5f9c61708ee18048208b5f17e615542ad8d851c0e2fa473c4bf39aca18047ca8b5f05d632340d0904108ee13642ef81f314c617f41c98f7d0d423edc5f98be1025204ac13b8e771c3e384c2fc855b1d0a381c73c84b118a62fbc6fa8af91bda33641a58d1097d330a42588be91591368e30a83930af238b46b285df03e632342c28f491b463d047a28c571b420de471582431a0e0d447138ce298a3187425a85df155217cc6148c510c39362e82e8995194629f64b18a7c94c7298c300862294c7186c7ca812303e60c0c30086071de92f4e3038adea0cf07f48334f958c323e545e98d6514c6186c3008bb10c46362c74e8fd11626181c08d8e591a1e04bc5334d8b97a6362c30f4cef84ee08146774a6394c63e5460a861894c718043114c158606048c30086071dea30541038a6317f9305618181231dea081c1028e7518292df61c98b7c9f2b185430f8b3517a52c065528b0119022b7c654906b1f523e544f08d511e96396a5e9c6070c022f4c6bd8f1c97a7180431186170c32031c5e9861503063f325e9c6010c46046c4b08bd30c3e328c4b988170ef2200c5c88db51b4e346c30c86171b8a3e0c694888f1f2e34ac3008623180a148478a861b193a218c7bc8ee51d460dd42b380c707262b8c7c98d650bfa323415f89951dea0bfc4f08a69194234d40b680a90306386c79f8f7708f20f5461e8f0b19963f844e98ba294d31804311861f180a148477a88170ef2200c5c88db51b4e346c30c86171b8a3e0c694888f1f2e34ac5e98f150c3632744318f791dca3a8c0638a691eee060c69a4ae38c2e323415f8ae3005a03d46864ccb8c463bd417f89e11efa185c64682bf1aca32dc79f8ccb07aa))) (q (q (ReplayFast.packedGroup 6 0xbc430a857707262cb42e98d6b1aca41047d785f90832393479381f31fcd312608d8aa92086185418786011892187c1788d8f19ae323430f825915620bc45968d650c3235ac80c8229046608bc684900d1582177c6f38f490aaa2df2624cab1165a359430c8d6b191a2c2c6f38fb50c392c2e30a83930ace3a946b28d6b156e2ac459686190aee0c3c08d8b0b18923ca475b8f5d1c562d1474c8ac71a6a058c26780d3172e2d446f94aa99f3a18141888ab10c2a32348218aa90c2e2c9408d857707260bc46b58d65165a16143008ecf156218542bb83931ad635942f98b2d0b0a177c7168f0f0c313b3e30e8ecf191a2ac430b816d02360bc46ef8fe703fe39545494ecf8c3234d40c28ecf168a3e14627902315892aa675f86050c2e187c3008aa90c2a328c1008311191a2ac47668d6b07023594596858502363dcc30c8f911a6a0e4c5a2817b030a2b1464b8e0520452aa61888615194635ac1c08d650be62ac459685850c3a186455485df096a15ec6ab8cb10bfe17ec24083911cd62e846ed8ada996332c47c88ddd1ad9410e75f89730ef2369c558884f1a421e3430a8e0f170a38646b58d65165a16148218c8d1b6232846ec8c1105e207cc7bf83930c0a205c08d888f1f2e2d646b08ea306223e543008fe718b63df455389631f2634dc4ca8cb71bb20bc40f98db1023640246e08618996f322c6d9892d0bbe15e47a48b9d1e823c8462b8b4502c63a647204d379b6237643008bdf19192a9e558884f0ef22cb46b28f7f0c2a36c46ec88171c121e347078c8d1f2a218c55381f30c020bc408d831118b60bf480486b30bf2369c6908b851c3218144478f971ac2410c5ac8ea30c320e4c6088ca112e630ec2b38ff31d4a24b47f68d37196e36c46ec8c8d0c022f7a65bc995163641745728cb71b960a1c7478a71166635146408bd3195241ac7d48c0912ee3e3c6e088010692400461b81e31fea320c4148e711b8e35bc54d8bf115123c026e0cab1165a32346e08ec296372ac45968d6b0c0a223c2fe8f231e0640047fa8b1b19313b0e0b682f101520afc1438ec31c9e35ea7bfcdd91562323408d81f305e23dfc8044dd9991a36c465089730ef2369c558884f1a421e3430a8e0f170a38646b58d65165a410c30f89610c0217f41c985671bb23a9430c881702363824302888f1f2e2d646b08ea3163a26547f9892d20b2302c18885f905da3494705828f151636cc4c189851b863cec7188f4d1c6609242018ee307fa3dd464782c3059a10dc7458cdd1bae04da545c80102360bb44478e291916371c545814b1d323e32705cab1165a046c692828f05120bb44b987791b4e213c690878d0c2a383c5c28e19111e3e5c8218b591d46416460583931ad632346e0816d1c163b0c6df8e4f10c62b047a68b09154e3cfc6d98b1b1e060f547214ff382360c447f94b1d9bb218143008db115622cb430c8c8d0c3e046c1878ff31f693fd66b585fd10f221ec7fa84670a12142c7844fb5823608041878f7319de3ed458e82fd04f20a1c1448e851f76343c12b8c2f1d160b0c66a8b7101ca038c5f64ff38c2a0e4c6b585791c5a3fca6ecc6051bb13b0e08d8ec29bb3180430b8c8d1562046c0b683110c3237646874db192e61de46d38ab1109e34843c686151c1e2e1470c8d6b1aca2cb42c28c8d0c3a24ac2ef8db1072615e430286011e4238b4188888f023635847cb8e231fda3fcc30f896318220bc40f98d811c2e32447f388631efa3d247a08f1b173a390c6388f0320a236cc83b89949fe72ac459685d31aca3ebc20c8d6b0b0a180426c83932082177c2b38ff31d4a3e6c7db8f449b6318143008bbc987f3df47874bbd991a2ac418886170c32031c5de8dd98236185c0b682bf1bb230fc6df4bd59d1e3ea45ea4b5187f22d42606c605062234d26b5cd6b0c02188a648c973182232446508d369ad735ac178861b022a18041888c0c9ad735ac30086229ad7181430c8c8d1ad636c41888ca49b63186430d8d6b02fa36c41888d350c2d35ae4b08c8d0c3e186c30c817d15620c4469a86170c2a35ac30e8ca1111e307c432884f1002344c78187790f1a383c5c28d9f1dca24b47918f671b4e348481f8f9720b2410c5ac8ea31e1634e45968d65102e15bc1c98ea50c02045461d83031e2e29b44ca8fd91b8e25cc64189771a9a349c7f58b331e2a33bc1038e1f1601329630e861b02fa04541818ca51cde31741358cc717862e640dc9038978704545e18f051c3e04b47f44db195622cb430d861902fa04546b285850bbe136430083111e4236c4746807b17f93c5e30d81151e2d35ae5588b2d0ba6186c08a86191aca16142ef84d91ad618047d78311208236c459b8419161e3fcc12880851fa93e5630086070c460c0c70b4ab18c0a2ac2746c12b00ee056a558cab102363a347ca8c750c3218040f990678c0e419c773807b1889324630e8c911a6d3a366b28e8d1dc23e541758a631c9636445d88e950c2a32340f9860116be181c2fc8da917be328c6468569186237a47268ac1161a38dc68e82291de936466c889d31aca3a347708f9505d61854707878d0ef2369c5c28d1b10062e3c694888f1f2e34ac30b8a63070215dc2fe8393193a32340f986010c0e1acc2fc8b5f1f4a27844318619102e031c6e28b771eee3a8c78590531b5232845ef8d8b13da) (ReplayFast.packedGroup 6 0x332255ece8d17f93a7674e8393157938b630c8c0d9946060c6064ca3994618547168c8d0c3a18043038ea5037e06e47c58e0f156e2f6c1148d0900a22ff2716c6151c1e2adc2bb8d6b1aca17cc1c98ab1165a16142ef8e2d0c32181c30086051a163c3c30b4ca38c2a383c55b857707263a946b58ab1165a323465186010a2a06ec65985f91e4e187255bc5771d4a35ac5588b2d1aca323430f856719462adc28a81bb175218741a78de71e9d383e3bc8da71562213c69086151c1e1e345c28e191d4a2cb464689730c0230fc40086051dfa186440b811b111e398c6918f971d463e6c1788c1103e63fcc4b18f930c0e36047f38c8b13c2310c5588615165a30fc30b8d650c0a3e6c0f986010c0e35ac08d82f11fce2f6c7be83930b0a177c2bc8f491e823c845ce8c57168a058c74c8e40988718744968ca1037626546d94ff39f3607cc55882f10c2a3a945968c3f0c2e181430c8801023618041c98c8d1fe6310c30e81bf0cfa181c8048bdb05fa06847738dcb051e01447698e990392071c7208eff1f620f6c0198d6f199d3e6e3bc86151c1e1e345c28da71562213c6908ea509ca30fc30b8605111e348c30c88011dfa398c70c8f971d46046c40b860112e6323430f89611fe617e430e892d194206ec0df8fed20b2265472b86071f36278478a90111a2a2ff458d82071ece25dc6938e8e9e2b25cc3008c3f0c2e187c7f9892d191a18746508ea5037626545588d6b02362cb46b286190c2a383c3bc8605111e1e344008efd1cc6369c4278d21170a38647cb8fed1a463a8c4b090591cae16143038f9b13c219f40df881717fa081c78a8ef519163df46d98983130a370c7188f4d044e089471984030066330467b4c3f956232347528c3f0c3a06fc0dc8f8b0c322ef40f982f1165a031c8048ec31dae2f0261fc605177a35ac30a83930af238b46b285df0c322ac43008b2d0b0a046c3038c3f17b52ef63028ab1191a3a945de861d03762654650892d0c3e159c4b086010c2a383c447816d0c32031c30388171ac238247cd89e11c1607245fd4bbd8c0a187c7f9860117793a9675286010c453a963028ea497832f0473b8d769d4b3a9459890670c3129ce5588b2d1aca180430381830236161430e85df1e423a345f6807b17f9419e08d81f318ea18048334b3195622cc47528c8d0c3229cc08d8601161638a430390410c3a07cc5ed8f73045e08cc17e8bb9185e029c6e58fd316f138a64b1888f0ef2369c558884f1a421e3430a8e0f170a38647cb8b2d191a358440b8e291e16348c751811b05e225cc6488c1103e6181c3008fe713c23b6c5588615165a35946468a7317b63df41c98b191ad616142ef901f1e923c845a28c5702c63a647204edb8c3a24b46508db31db62652585cc8d1662186453986151d4a2c645858ab1165a32345988a730bf2159c6b285d3072617f47528b190b0a05b468b8ac11cda2df41eb83d91606127c26790011db2142c214900f0b392c2e4008b0b188732346218ca1111e1de46d38ab1109e34843c686151c1e2e1470c8f97165a35946b088171c523c2c6918ea302360bc45c19011187625cc6488c1103e63fcc4968f2320ba2b9430386011f2a3f9c43189e119063e3c4bb8bdf132a30245ea4ea58c0a2cc430f8ea50c3232345398db51ef61874300811b2096328c5b086071d6233bc6794db5911e1de46d38ab1109e34845968d65191a2cc430c8a73102e36d470c8f971a46187c2fc8ea5030625845c19011163230ec4b98f7b14ee18744968f6516d6218c65089e11b3e3b9482c8c0b0c02412c4ca86070d6617f469a8801172236bc7818f231b663d9c7b48c5f187225dc63f8d2717aa2a948008d4d0a22320c784878ea09700e45588c8d166229cc0c1811b1aca2cb42c2830f209601fc8108b271e42343c7b98c2f20453a963028ea49d1f3a3c5998d449d4b186430a861f16622c646468a7316161de43c686151c1e2e146d38ab1109e34844478d231c323e5c5968619191a2cc45398d611d46205c1c9861f0ace3a9408d8c43194225845c18b1912e63fcc49690591816181c3008d250c022ac430c8c8d166229cc30f8ff3165a3ed46214d25932a3e6c4f080a71a4a40b444786151c1e1e3442787791e062a2c5e8816d18f6218a816cdb31306261461c854d1eba2df474c8ac120592c2e5858ca29887323430e86191fe629ca53bca7714de04546214e298c2a383c3c68b832022213c3bc8f031c5231545e84c4383120c0c0308c429a8b35945588b2d187635146408b832022213c3bc8adf05da32a45ee906b10c63ea46418dba9f8b159c28a8fc49f132ac46b28b2d0b0a174c30e8f890c32060c2ef8f210c0e3a3408d86011fc93e763008f2b0c452cc63028ab1165a35945988f9d0c32060c75f811b0b0a3dec30e83110c023a1c7ce826b15622cb46b28619007232340c18ebf02362d4c81181a71732016c1768f1d051e09e45448c6e9d0f3c847468fe497172e2c7434f7b95622cb46b2861903063afc08d85850bbe18041888f211d1a3f92598cf9d0c0a185c30c8ebf018e05b47954e879d0e2cc47bd4d0b82360c448204f9d9f3a18043114f9d9f3a278417f860102360c446854f9d9f3a181418890431552312430086151946187c30c811b191a410430e861f1c2e08a4119822f1a1229ec5dc50419562)) (q (ReplayFast.packedGroup 4 0x60c3038e8d023618047f24f2b9e56328c30c860514e53cae30b816d1946186406386051e5530366518c0d0c323a947168c8d0c0a3dec30e81b915622adc5b08e1e95632ac45968d650b0a3a94272861f1c5a2e5c6068c8d194618147bd861d037617f430381b90c32060c2fc811b0a2a159c6b585f3206a35d474d8c411f8a2fe45f78b5b0a6e2d4c6238f5318d12fbe5f78cfb16723aa2606c617181a1862716ce2d03e60bc46518ea5191a046c63a8e9d0c2e181430c81831f1219f40dc826b176600e470f86070c0240247ce8b271ee62fb47ad8a8f02e22dd45aa8d6f039a0b0c11c862d010e338274ec16d1946186406386051e5538b66518ea5191a046c71686170c0a3dec30e81bf0c0e180474e820717f93a76558811b1d4a13945968e2d0c2e181430c861f19463dec30e8c8d0372181c74e85fd0c0206ec4ca8b6b13c232843bc8801170e369c4278d21111e348c70c8f971eca24b440b8b910bf225844b98abd14de40445c18a771716218c7f690591b5e395c7818f231b663d9c62f8dfd12ee31fc6938e8f0f1e3d745ab9000957b328c30f8e2d0c2e18043038c8d1d4a18147bd861d0c3206fc0c1811b0ace2af45588b2d1aca186401c826b191a3a940dc81830b0a3c840668e1f1c6a39d466d8e3f00be06948058b091e22) (q (ReplayFast.packedGroup 1 0x384430c4ca3994618043114ca399460c3408d8ca30c023bca651cca30c02188a651cca3181a18646468ea51e5606e47468c751c3d3a363028ca30c32) (ReplayFast.packedGroup 0 0x1946))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008002000000040002000000000000020008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008002000000040002000000000000020008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  let p : Wedge.Path := Wedge.restore27 z
  have hcol : ∀ i, Wedge.col p i = (z i).2.val := Wedge.back27 z
  have hord : Wedge.Good p := by
    refine ⟨?_, ?_⟩
    · intro i j eq
      apply inj
      apply Prod.ext
      · exact congrArg (fun u : Bool × Wedge.Word 6 => u.1) eq
      · apply Fin.ext
        rw [← hcol i, ← hcol j]
        exact congrArg (fun u : Bool × Wedge.Word 6 => Wedge.pack u.2) eq
    · intro i j
      rw [← adj i j]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; refine ⟨h1, ?_⟩
        have ha : Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true := (Wedge.adj_pack (p i).2 (p j).2).mpr h2
        rw [hcol i, hcol j] at ha; exact ha
      · right; refine ⟨h1, Fin.ext ?_⟩
        rw [← hcol i, ← hcol j]; exact congrArg Wedge.pack h2
      · left; refine ⟨h1, (Wedge.adj_pack (p i).2 (p j).2).mp ?_⟩
        change Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true
        rw [hcol i, hcol j]; exact h2
      · right; refine ⟨h1, Wedge.pack_injective ?_⟩
        change Wedge.col p i = Wedge.col p j
        rw [hcol i, hcol j]; exact congrArg Fin.val h2
  obtain ⟨t, d, sh⟩ := Wedge.projection p hord
  have htl : ∀ x, x ∈ t ↔ x ∈ l := by
    intro x
    rw [sh.seen, seen]
    constructor <;> rintro ⟨i, hi⟩
    · exact ⟨i, by rw [← hcol i]; exact hi⟩
    · exact ⟨i, by rw [hcol i]; exact hi⟩
  have hemp : (Wedge.emptyCols t).length = 19 := by
    have heq : Wedge.emptyCols t = (List.range 64).filter (fun x => !l.contains x) := by
      unfold Wedge.emptyCols Wedge.cube
      apply List.filter_congr
      intro x _
      by_cases hx : x ∈ l
      · have ht : x ∈ t := (htl x).mpr hx
        simp [List.contains_iff_mem, hx, ht]
      · have ht : x ∉ t := fun h => hx ((htl x).mp h)
        simp [List.contains_iff_mem, hx, ht]
    rw [heq]
    exact holes
  have hk : Wedge.changes (p 0).1 (Wedge.tailSides p 0 51 rfl) = 7 := by
    have hc := sh.capacity.1
    omega
  rw [hk] at sh
  have hdbl : ∀ x ∈ CertH7.ports, Wedge.Double p x := by
    intro x hx
    obtain ⟨i, j, hij, ci, cj, hne⟩ := dbl x hx
    exact ⟨i, j, hij, (hcol i).trans ci, (hcol j).trans cj, hne⟩
  have hphys : Q7.OrbitH7.Physical d t p := ⟨hord, sh, ends, hdbl⟩
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008002000000040002000000000000020008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 157, 174, 205, 219, 235, 251] 0x800080008002000000040002000000000000020008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
