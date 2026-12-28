import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16228448889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xbbd702de)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x6d05a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf1ddc256)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2744d895) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd9dac248)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x10a60d418)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xcad8e240)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0xff5f73ec)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844e899) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe45c1380)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1a233c668cb)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x114e2226a)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 3 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 25 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2744c895) (leaf 0x13c848))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc357f2fc)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x15222414809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12e82c)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e27c4d897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdfdb824c)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10fe18268)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62744d893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd259d338)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc5582f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1318b2)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xea5cd252)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x11b62f26e)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16626c49883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbfd782ee)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a453889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xf5de4258)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdcdb224a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622b454831) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x10d613266)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xced96242)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1025fd3f8)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16629451883) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xe75c7250)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239c728e3)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2bd))) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x11762744c)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 29 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc758723e)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xfcdf225c)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe25bd24e)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762dc59893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x13224444809) (leaf 0x111e1c436)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd5da4346)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x132834)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x5602c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xee5d5254)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb6d66234)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x11f637270)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee39c53867)) (.fork (leaf 0x13625449883) (leaf 0x125643274))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbdd742e6)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2bc53827) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xf3de0258)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2844e88d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb024a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc48831) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1338b6)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x121892)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c868))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130830)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844e821) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xe65c5250)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2b5))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x13683c)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23a473869)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11f80e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xfb5ef3dc)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe0dba24c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x110e1a432)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b62744d81b) (leaf 0x140850))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd45a1246)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x106605262)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x85)) (.fork (leaf 0x16a29451825) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb4d62234)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1388c0)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11e80c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a452889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf7de825a)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4d897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12681c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x102a03) (leaf 0x10e615266)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd0d9a244)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x1035ff3fc)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x129822)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x13783e)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x120810)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xfe5f525e)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e891) (leaf 0x144858))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe35bf37c)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62dc59893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19226444809) (leaf 0x113e2026a)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de39c678af)) (.fork (leaf 0x1422744d88d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd7da8248)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56891) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10960b414)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x5d03a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12b8a6)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xb8d6a236)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x16224447889) (leaf 0x12163b272)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 95] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de3a473867)) (.fork (leaf 0x1a22c448889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbcd722e2)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x73066)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12c828)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023c4768d1)) (.fork (leaf 0x17a2744d81d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12589a)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822c457831) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x10ae0e41a)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xcbd9031e)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xffdf83ee)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1288a0)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x15626c45883) (leaf 0x11562326a)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 3 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(prev h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 22 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 28 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12be50278))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xc4581300)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xfadee25c)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x143856))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe05b924c)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x110619430)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x123816)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xea1942a845)) (.fork (leaf 0x15e29c4782f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x105e04262)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeb5cf252)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11a804)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x11c63126e)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11620c05803)) (.fork (leaf 0x1622a452889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x12d8aa)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14167b284))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdd5b324a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14266)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2744d893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x122814)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x102dfe3fa)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15629c51883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xe7dc8250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de3ac738e3)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x63e))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x11862926c)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 23 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc7d8830e)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62b45588b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x12f82e)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685286))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe2dbe37a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1a2334648c5)) (.fork (leaf 0x1762dc59833) (leaf 0x15687c))) (.fork (.fork (leaf 0x19224444809) (leaf 0x1358ba)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124818)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc568a9) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x108e0a264)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x5a034)) (.fork (leaf 0x1ca2d452825) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xeedd63aa)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb7d68236)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x10d18f) (leaf 0x139842)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625449883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2402803004003004)) (.fork (leaf 0x15229c52889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xf4de2258)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e638c69873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13f677282))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdc5b124a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1722dc4c897)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x10ce12266)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1722844c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xcdd94242)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x101dfc260)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe6dc6250)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b9))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x116e2626c)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2644b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc658523e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xfbdf03de)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x145683286))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12781e)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1e62d459893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x11161b434)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd55a3246)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x107607262)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x87)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xed5d3254)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb5d64234)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x11e635270)) (leaf 0x1ea3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc2d7e23c)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x12222408809)) (.fork (leaf 0x1d22c454889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xf8dea25a)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2844f81f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdf5b724c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134838)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd1d9c244)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2c45782f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x103e003fe)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023e47a8d9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe95cb252)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xb1d5c2b6)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x11a62d26e)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xc9d8c240)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xfedf63ea)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe3dc037e)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x11462126a)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de39c5786f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd8daa248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc56831) (leaf 0x150870))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x109e0c416)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf0dda256)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb9d6c236)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x14224446889) (leaf 0x12263d272)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a228448889) (leaf 0x13a844))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbc5712e0)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x72064)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf25dd256)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x2023c4778b1)) (.fork (leaf 0x17a2744d88d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12581a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc54831) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e264)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xcb58f240)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xda19416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x108a0f) (leaf 0xffdf825e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x128820)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x114e22442)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xc3d802fe)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x19222424809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12e8ac)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdfdb836e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762d459893) (leaf 0x154878))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x110619268)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b62744d88b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd2d9e33a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x105603262)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023fc778bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14685c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xeadce252)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb355f2bc)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x11be3026e)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a626c49883) (leaf 0x13b846))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc05792f0)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a453889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x12d82a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdcdb2362)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c456891) (leaf 0x152874))) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613424)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcf597242)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x102dfe260)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac728e3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bf))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x117e2826c)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc758730c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762b45582b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xfcdf23e2)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3545a875)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe2dbe24e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x185703604))) (.fork (.fork (leaf 0x15224444809) (leaf 0x13583a)) (leaf 0x1be36c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd65a5348)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xee1cc33863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1328b4)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x5702e)) (.fork (leaf 0x16a2b452825) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xee5d53a8)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11b806)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11fe38270)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x125643484))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11d80a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xf45e1258)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdbdb035e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c457831) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x106a0b) (leaf 0x10c611266)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22644a889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xcd593242)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf61d439853) (leaf 0x1308b0)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844e821) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xe65c5388)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x2b7))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x1368bc)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 26 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d239c64869)) (.fork (leaf 0x10e195) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11f88e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xde13c1780f)) (.fork (leaf 0x15e2b45582b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xfbdf025c)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe0dba372)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x17e2ec578ab)) (.fork (leaf 0x16a2cc51833) (leaf 0x15587a))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x11161b268)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b627c4d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd4da2246)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x106e06262)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb5563234)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x11de34270)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11e88c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x18620c21803)) (.fork (leaf 0x1722c454889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xf85e925a)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdedb624c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16e2d459893) (leaf 0x153876))) (.fork (.fork (leaf 0x1021f43d83d) (leaf 0x10e615428)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd159b244)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2c45788f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x103e00260)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c62cc51883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1298a2)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x1378be)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 30] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120890)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0xfedf625e)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f89d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe3dc024e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1e62dc59833) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x113e2043e)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744d81d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd85a9248)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x109e0c264)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x6604c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf05d9256)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb956b236)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x121e3c272)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee3a473867)) (.fork (leaf 0x12e25449883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbd5732e4)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x79072)) (.fork (leaf 0x16e2bc53827) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12c8a8)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x2023c4748b1)) (.fork (leaf 0x17a2844e895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xdb5af24a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1422744c895)) (.fork (leaf 0x1e22c457891) (leaf 0x151872))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x133836)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x121812)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021c428831) (leaf 0x1005f93f0)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227448821) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xe5dc4250)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c678cb)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x2b3))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x115623444)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2744a815) (leaf 0x12c651278))) (.fork (.fork (leaf 0x107147) (leaf 0xc4d82302)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e2b45588b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xfb5ef25c)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x144681286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe05b9370)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762d459833) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x110e1a268)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1762744d81b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x109151) (leaf 0x123896)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xde19c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x105e04406)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12a824)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb4561234)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x138840)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a2644a893) (leaf 0x128649276))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc157b2f4)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12620c09803)) (.fork (leaf 0x1722a452889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf75e725a)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdd5b3364)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x10de14426)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x122894)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc558a7) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x1035ff260)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1662ac51883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3cc738e3)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x118e2a26c)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc8589310)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x12f8ae)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x10e1f5)) (.fork (leaf 0x14227c4e899) (leaf 0x146685508))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe35bf24e)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba354668c5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0x15226444809) (leaf 0x11361f26a)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1422744d895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x124898)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578ad) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x10960b264)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x5b036)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12b826)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xb8569236)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1398c2)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13625c49883) (leaf 0x126645274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbf57723a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a453889) (leaf 0x149862))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xf55e3258)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142854))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdc5b1360)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x10ce12422)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22844c889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xce595242)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x1025fd260)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15629451883) (leaf 0x14585a))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xe6dc638a)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2bb))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x11762726c)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239464869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc6d8623e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xfc5f13e0)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145683504))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12789e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762dc598a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x10ea1b) (leaf 0x111e1c268)) (leaf 0x1be36c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd5da4246)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd219c32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10760740c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x4f01e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xeddd4254)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xb6565234)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x11ee36270)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(conC h 6 (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [109, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc357f23c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1322240c809)) (.fork (leaf 0x1d22e454889) (leaf 0x14a864))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xf95eb25a)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdf5b736c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16e2d459833) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x1348b8)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd1d9c336)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x131832)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x10ea1b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe9dcc252)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x10a13d) (leaf 0xb255d2b8)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x11ae2e26e)) (leaf 0x1ce38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 4 (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d632c5586b)) (.fork (leaf 0x13225c4a889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xca58d240)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1422741081d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4e821) (leaf 0x148689288))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe45c124e)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e62ec59893) (leaf 0x1578fe))) (.fork (.fork (leaf 0x13623445883) (leaf 0x114621440)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2744d895) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd95ab248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x10a60d264)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xf15db256)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xba56d236)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x122e3e272)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36921dbc3b711dd0efe480879507550ef61a3888e877723241dcc5050ba50eb639683ac876f12ac4ca84ac876b16e42db817e8767118424743b192021a7c12c43af91f206540e143ad8e5605fa0b8c17111e50eae480845b0f5a1e0a1d4c6f50dee244a1d3c48f132a12321d2c68512090e8e15b896505710e7e47e86e913821b9a1cdc66b113e1fe20e3c1c711f1051e0a388fe8387070c47c43998e6216e4230841484b3240439287a50f11095647e825912ce095212cc25911f901fe03f843d11ed073647c81ed03990e360e688f887170d9c483403592060acc15d803505d6060a1c3c9070b520e16451889086df063c0ca819f11ee140c26e4357839a257c0e3435382d623ca1a8c6eb137a1bba1a3c7db0fba05fa1a2c9070b5226c40bf87db112d0d0e37c86f303090cd647e86b710d21b9a18dc7a30f4e244a188c38711ae23da17bc76905ed051e0a3873f05ef1db40c242f58e1e1c4c0bf42f38dda23f20a3c8ff0e76051c39f42f184d609a40ae42d99b8a3752102c20518010b561028bfe859f08145fe428d840a2fea13ec20517f106ee0dd8b1084f306ec587427783762c3213ac1bb161509c60dd8b0882330464581426782322c02132c11915fd096e08c8afc84af046457d411b82362b92128c11b15c5093e08d8ae0849b046c56f424382362b7211fc00b15a908de1018a7e846b080c53e4233840629ea118c20314f108be0ef8a5c83ef07dc526422d83ee292a0fcc1f9147d081e0fc8a3c83b728bc10381db144108ae1038a1c845324043c089c70f09089e340880a844b0364477420b98261a1460a420597ea00045fb41ff8bc2178c2f285e7030a1c0c383891283df059c47941e191de035400e80da83bb1f843f1817e83b3295452b81d3884e23d208dcad9031e2b6a08ccaf715f2045e08b85070a1223dc08d8904822f23cc08b811911ee142c482413996262c5409c88f083772c140d18b06815f119c05788f8819b2b14561893f1531030e55680c3155d002e0058abf155a2abc0dc800b0402080c55f80cd14de29fc548800b0406077c55f80cd15822a945538a99151a29f41058a6c83732a0c49e8a84819b2abc5568a651266299a005c225019a080c540820114e607fc53181f714a6074c0dd81d903ba07840dc800b1ba637444f1400b801627c20dcc1b913fd07860f08a0883bb077450b41d983b2289a0ddc1bb146d074e0f78a44819b080c10081df03ee07e454a8a9715062a1453f8a6f14e229945338a5f149a28fc06681db03a6287c5108a1b141e025450640cd945e28a451580cd04090896101820103be2aa45558a9904122a4453f8a710417297452a892f14ad082654c8a8312722a12103c2071416062c506420783a6283a102c49f11dd080e53a81a114ed08060ef81ff14c1077e100820303be076c0e98a31146628ac50f8a211436283c0498a0c840707e4520420183ee293a0ffc1ff03f207bc52141ff83ee29420fcca39000628ea0fbca47031a29220f7c1bb03be28d20ddc1d9037628920ecc1dd03b228520eec1e103ba281a0f0c1e103de37446e789e083df002c4f741e1837227f20efc1bb03b6288a0ddc1d90376284a0ecc1dd03b228120eec1dd03be373c6e689de83bf002c4f641dd837227ea0edc1bb03a628420ddc1d90376280a0ecc1d903b637346e589dc83b7002c4f541d9837227e20e9c1bb1402074c0ec8dc91b8e27620ecc00b13cd074e0dc89f4837706ec0e98dcb1b92276a0e9c00b13d106ee4fb81b991d627ca005c8e713c90026004897b001506ce0048979001506be0048977001506a6004897500150696004896d0015001e0048963001500160028923000d068e0028921000d0686002891f000d000e002891d000d0006000891b0005063e00089190005063600089170005062e00089150005061647688e9121d060e47588e7121905fe47488ed1215057647388eb1211056e34b800682af1a5400341538d26001a0a3c691000d0516347800682531a3400341278d16001a092c689000d048e326800282431924001411f8c8a002a08ec51f000d044628e80068213146c00341078a32001a07ec517000d034e289800681a3135c00140cf89aa000a065c4cf000503262278006818f113400340c58896001a060c449000d02f622180068177104400140b98812000a05bc403000d02d6200800681670ffc00340b187fa001a053c3f9000d02961fb800681370f1400140998786000a04bc3c1000502561df800281270ef40014091800e0eec002408f800e0ee4002408d800e0edc002408b800e0ed40024089800e0ecc0024087800e0ec4002408580060eb4000408380060eac000408180060ea4000407780060e9c000407580060e94000407380060e8c0004071873e0022034c39b0011019e1c6800880cb0d140044063846a0012030c2310009017e117800480bb08a4002405b8416000202cc2090001012e103800080830814000403d8406000201dc201001100e60ff8008806b049c0024031824a0012016c0fd000100ae04c80048053025c0024027811e0012012c0670009008e032800480430174002401f80b6001200ec0590009006e0028025000d00660028023000d005e0028021000d0056002801f000d004e002801d000d0046002801b000d003e00080130005003600080110005) (q (ReplayFast.packedGroup 6 0x15763c3890085770aec48142b18562240a2aac2b712050ad615a890285730ae448142dd85ba2412172c2e512090b8e171890485c30b84482434983520d220b4c16911e5057e0af88f08aa7063c26e41b1836223da2a8c77f1201094e12988fc8a9f1ff4481454d8ffe240a2a5c8011205152636a88fa8a8f06cc47045458db223ea29ec895120d002600488e48a6b223c48345338c1223e2298c5c311e914be44b89068a3b224c48344b19122241a06bc0d711dd035606a88ee86cb0d9448341c9839223e20e5c1cb11f10d5e1ab88f8895f12bc4774415831a1052255c4ab11dd0e8625888ee849f180447c423380120e820fcc18f0b56065426e84ff11ed028e12780a3159a03345618ac5159e12fc4778aaf15662a740fc8a83015e2a120dcca83150a11c448040a38a3a08cc5578aad037208cc556851d014607e454f8a87046213540ec822d040e13ac1158a19124a286a0dcca99153a06e40fc40a39506028c54244459972111465d452d91f2180c4d586068a5724043c88465045108e611c823b02b914a6480877f138611fa293c8f3021605d40b8439b8736240a14dc29b02b9036e06d88ee8a4b21ac291c849138a2102275c4eb145908ce1198ab686ef0ddc6cc451f86ee365a28ec233157107660ec8a5889ab1354534451b91ea108c28b45198dae23ea28bc8f50bca171a28acd731aea144c19d8904864b0cdc19289108a2735cc4368d748a232e742f48b9e8a1f32e43b78cba8a1b01f43d488ee889724043ca844b0f021aa40bf450b8b1206240c28509800a060a283cbdb03d62f6227bcbab175a2e745cf8b9112c22e22279cc690df631aa278c5d311ed0cce46688c7120a087c172432d866623f443d832d120913b608a82e287df014c1f788ee89a30d0c268818482df05bc4794499913a226c48944778ed61d9c48941fd86ea0aca0f9c331025a0c5a0f5c1eb03e607f431a88f283e718dc47741eb91f207ac0f988f70c8223ba1e3c8f903aa071216fc19d0336057211fc8f30a0a116211ac8fb016202dc369422f85021dbc47f42098a8615140bf420385be2412100c18b078d077e29f853902fd06ee47d86a110a61b7208dc8f50b96267c2e3411991ee13f42f185d681871c6c38b817e817f31a41318c6a801713b427881bb023207dc57a811b046a08bc00581df0402080c56a8ac315ae2a0c10480bf150a2b1423b8a56817f297453880c3150a2a0c5628ac314ca299c05f849911dd030e53f8a6d14fa2a4c55280c3157508be1178a8d047e03345504235847e033411a8aa5157a002c56b44f182722c7a276cb311645094609c8b1c83ef09442768233157a07dc11a8aa689db2b4c1198ab7155a2abc5688ac512822b0a119c1f715462a8410481f983b62a220fbc1db045e2a3a0edc23309da13c40fb81f909d6076a278c1d914b513b626a8a6a89d713b427588ef14520fbc51544ed91fa13b427588ef14560fb451444ed91e628ac02b8a2889d728a40298a2a89cb2f9c0038be889c730840028c2289bf240461786bd1861136e4808cf50f5633ca1e5cd6908ce35aa1bbc3771b2a128c6c9437792060f2c6ca83771b250f2e1e5890689b336d40d98db6846f36f40048dbe846b08bc549823709aa0804537422f846a13640ec822e89b313545364139962604e447c85471629082e26c8c151826082c111890489b323f460986831829135e4798177008a0d4a26aca6500fe299a0b5cac3158a131c262818482cf23ec3548795079a1b52018c8f302ce00c40b544d38342060a268c6650db9133e2f285e3068513362e488f485fb352417e8d4a89971a84429884689931bec47d44c38e7223fa260c5c111e912f65ce8b9f0bf623d225dc843135a212a1bbc3770946240a1b4c369120d095602382548967241c46387d3111d12b63e587cd02fd129638e8900894722c447a44a18972061202ac6810ec9014e02a805311e5127e481831d05320aca24ec2eb05da060a157c2af055a057224dc7010e160612243c73b11fd12063fc890288ff1e14480446f9a9220846a5446790b623ea22fc103074511662b588f288ab240c17681030571114647c81ed02560d5a1f8c2e512920b7a02ac05507e223f2227c4c90996244a226c6a302fd112e480872f0d461e02224c45b0f15111e48084610e621e021e5cd931b2a0f2c45288fe888b1dec3ba81848887208c4128912806700cc47844418fae1f540bf443f8d4a1b5221ecb4f16c910ee21785d881bb0374477442b8e8623fa1cfc68110f20e7a1f9c29107e507160e288f888530bfc488442791e605c44a48352882735f40d48d7e8823256c0e240df91de07a406f440f852e0db2206c69f0f0d102e6a48d4b105620b40c2440981be23ba203c1850cca1d0a202c6390c7a089206cc8ef1262036203fc07f087623ba201cc8d1941069668081a51a050fe66cf83f8880323bc0f680d887ff25ac1b543fd8bba23da1fdc29706c906be0d78da887f306bc6d343f79036206448943f58d4e1b521f9c37506d90f7e408890487b712bc4c084b0833f23dc0cf83df11e9085e10b83da87bf178c2ee43db8cde240a1ddc3bb11ed0f5e22a841487ab168426e43b991a60ee21e8c8f306620d4a1e7cd4905de352a1e5cd9306f636521e2c6f1130a1bba1e1c8fb0daa270436943c18eee244a0d7cda3035e) (ReplayFast.packedGroup 6 0x1a1a337c66f11ed1a4e27e85d88d232194347c84f10951a3621784b709691a2e1e68200826704cc0ae42ab8fca241c15587d9120917de47f841d115e23fc33585f68d1306141a186770af51a1e481854b0a9a199c277818482a715340a984808d0b13bc2e2467d8cc21702268c4d111f519be21785e507fa26942e9429b903a207c0c2405b80b60a3c1518903114212c214cc29905350fce1f989068553084c10642a785520a9c0ae44a382ea05dc0c143f187e224121bdc4a306f6240a336c907113e1f24258465b8f9e1f440bf46578cf6170232ac6bb0aa1194e3cb88fa8c1719b447d45f791fe1e3c24345f38e0223ea152cd4d054917b66928d3e8bd7349469c428d9a2a33a414645cb997e334a2e4cc95195d14de64a8ca88a1731bc64245079886316226fcc4318bd08b611684de89cb139426f450197462ee227acba3177d0f2e1e58b8c89d72ddc5c644e996ee2e4a138c27116c904e609c8b4089c72c9c5a044dd82722cea26dcb271675136626c85f71a75136626d84d90be6345a26dc4db1a4d136626c828d0bda33aa26cc4d50bd6335226ac4350b96330221ac27d0b9232aa13ec27d0a0e325a13ec25b09ea321a12dc20b09d631c2105c20b09c6316a105c20b045a096c13e8c0a8417082c622422d882608b42748bd088270f5c26e8bba87af0f5426c8ba487ab0f2c26a8b8e87970f2c2098b78879709c41e58b6686ef000447e867d0de21b2432b427184ae09c45a842578272095c59e4139848604e459442db8b06061c28542d98a6e1f140c7850109ce0f520c6c72d083206342d6843507ad076e0ed860a840f076c559820705b62b2a121c1db04860b6455a42cf859e0dda303c2cf0c0d180e30186068ca3351c6ac464f9a8a3562326cd471aad192e6a28d568c93347469946479a3a34c2322ccdf0539190e65b8ccc8c8332d4666463d996e332a31bccb5199518d66468ca28c67319463d463198ce31ea317cc6718f918a613b8c4e840b2f141024627978e0812310cb9b175d187e5cc8bae8c3b2e6c5d8461996da2e0a30acb6f1709002e0058b5c8c23002c5ad460b9566090a0edc60b03b62a2a305ca87153d08de6d6823684f336ac11b42679b5a36c2128cdab1b61028e0518b448457028c5a1400b8146002c5a341f784562caa051c60b04a209e413380a303ee2bca305c22b165d18261158b2c846f36bc11b41af9b4206ba1bbcd9106ed181e6c783768a3f363428f46059b16147a167cd67059d180e6b282ce8567358c15946019ac20aca152cd5f054917ee6ae82a48bef348c26dc5f31a250a76678829c852b33bc14a41a599da069426d8cfa834b069468445f38bda17cc67384db19ed17ce0d28d048bdb33442f5ccbd0b97329c2e4cc930a0f320c27acc6d09d7315c271c20b188109de608827684eb303c13a4265981a099226fcc0904b5082e13e84df09c6301c1058c1689c7138c61244df89be30ca102cbd7040909365ea824c84632f4c11844e5979e08b213ec4e904fa13945e6850717b913962728bea89d32edc26ecba109b32e2c26acb7508272d8c1e5cb4d04e32ce412bc1391649090e564820682730b6c09c827104ae2bac5638242827304e458b42db95620b665438a9a83b3286c0ec42d59432076211bc2d5046e13646dd4237846e370a16ac2d905aa13646dc42d5846e3702167c2cf1af60f2c6b842cf88263612159c2b31af20f2c6b742b38826360a152c2a51aee0f2c6b642a58826360214ec29d09b633fa14ec1a51a190a5614a84db19f90a560d28d0a851b0a3426d8cf8851b0694683427784ee0a341058c1e851b138c616427789be30ea13ac27504ee082c60e427789c630aa13ac4df1871099613282750416306a13ac4e31851099626f8c3684b7096c132820b183109962718c2684b7137c61a4205840a096c2838be484b713945f9424d85aa09342838be2849b13945f84231859e08c42838be0846313945f7422d851a08b42838bde845b13945f6422b845609dc0518aef04c908ae09c8b1a840f081c13a825b049a2bb2103c1391631076611884d503b208b4103822b09d50a2e27a88f480b70a94482829d0f8e240a025c7bb11de0a2c3db88fc8083012c481818f120a010402d82b305b613a408b84dc81ff23e409b83c6813b063c14a810101fd01ae0c6809d00fa01aa207c90706ea103a22fc90305da117a1cfc39f11f90e660c68398833f06540cf436d958a12fc561436792021e044cd8788856f23d42e5898b0b91018e481806100c60ada06ec90706da257c1b340d981b203721d1c3a312050f161e288fc86d70dac483436386c6241a2eec36d120d176e16d89048bb3176c47b45d78bae23da2e3c5c711e917162e288f48bab172c47a45d38bb223da2e6c5d511ed170e00386468adf15bc47945718ae223ca139c27311fd17060008656835306a444445bf8ff6240a2dec80d120916ee40a89048b73203c48245b7800a1a6a2dac80b120916ae4098904873b1b9c47e41b383660e722cac60311f1114e0d084528b271d0447f45918e7a23fa106c0010419163e39f88fe8b1b1b7447d457d8db623ea1a8c35111f915ee37888fc8af31bac47e45778f1224022bac781120115ce3c189008adb0acc481456b831e03fa13dc27b11fd14860d185208acf0634035402f831600ba0b6c16d11e5))) (q (ReplayFast.packedGroup 6 0x12821f7c9010d3e039e3ca857281cb03940738910877b241c1ba83fa80af015c1f788fc8447241c46483bc80771a0c11188fc807300ec01c83528de30f4c23e84790dce06120fbc513166e23cc4788b230dea07dc59f8b5285ab0b5439a451585aa1bc226cc7d90a2a0764377851309b119163ec8644851b14543ec828c854b0b5415245fb85aa17ea0d2c7d903491826289860889cb1bbc27242658dde099213ac6ef04e918a637786288f3f144c0fb413983b2144c09c40a38a26028a13ec1d90dde144c13e8ca88417144c37781d9041508b60ec86ef0a2608b21e5c51303b20f2a1eac51303b20f5221ac1d90dde144c21a425b83b2144c377825b190913760ec851309b9104e28981d908250f5e0ec851307ae2ee2138c51303b209c212bc51303b2095a121c51303b2090a066c51303b2033230cc00b0c31185600586148c070b5430142cf85aa0b3a303c2d50c0d0ace16a82b28c030b5430046498a2a1922323c5150c8d0a563ec8294853b1f64670829c8c17145468c44578a2a346a10bc79f0a8d04fe305821711fd04f609e813f02b9080622b853f04011c8647f817f0e42197c243481188ae14fc345480f8292052c0ae45f989ee2dc45bd45f58bf217d40c2480d8bca046a2c8c591136e163a390c71f0e4205fa405c16912a605c23cdc7910f3516ce2d988f6901323dc46485050bb112fe56284bf1585072647c81e901420722403c79108c615d2400c7a50f151ffe35487fd8f1e15d23fdc59d0b4a23dc0cb81e707191fe662a8c790fef31743f2cc3d188d1f7e63a8c3d0a0d1f7616a8d4306f2194430386010fb706bc3e8c60507f21f423e3c5cd135e13c22cfc59f11e91e5e2f2842f0bad1cce41082fb1209184619883410d4e08ae429884a8017144c308822b166a1bcc3e3800a845708ac00546f38dea2c8228acd0f05563442289cae70a262b9c574810511e1144e481828b15d10b5628a88fd0a2624146ba86f30f2d076647d81d907b20b52377c6ef11fe1ccc47d47d999ca1da467147d19b6608da3e3c1f701451ad635a88fe8f7b04dc3ddc329062d010e0218033005d1ede418882f03091bb647c80a10dd91ece46487d3113119ce0bf81df08da0f9410046598cb219cc2e04129825216aa05cc0b9012a05fa054c0a90ae91ec6235846d02fd1d760ab81250eb91c0e47b88f3047e141438181de8db31b6447b4037809a00da343c7c9113112ae439839c806f00dc0174093812a024c25544af895e0294255415b920623ec0c286870cce056c2c647af920e232c28e44b989720f4c35b8491931212423d5c8fb0dfe213c2c647a191fe182c3cdc425090d1e4e3c989890d091e5e43988f28d0b23d42f186848f2723d42f184ef09991e3634088168f1323ec42d85188f0f084c3bb41458a3205142a4478587b200bc3c1c13511e11e06479804f11e60ce408a813f03dd1dfe47c8625038e04ac47840fd8a6203f42e34777843e08323b7c85312051da63d088fa816702dc059848c876f23bc21c83b6825304a42da476791f2075409b81c687c30f8c1f088f303da23ba385c8fb06861c2c0c2476591f60d0c0c286670b1910ee12e8182828323e40f3814086f3354c6aa83cf1a6a34f2103cd3d1a9d06ce1bc81b283b723dc1a184cf087503360ed80cd040d1d8e6238c5c8ec335244188d4a8deb2d240bd8b4a8dbb1bd447e457191fa1be436e411191e613ec2d581110ae1179e482820312ce0b8a11fc5e711e5029e479823f0a0a029a3afcb490b122d2a3adcb7316f5042647988f709f215c408483fc8e8723cc47b84f90bb204242b847418fc21d02062c42b018a121a3a0c65f0b810cf619e88f28e7f06440c9815c8e7b078c0e3473b91fa15e44dd82f28e73324464c47379692160c5a54735920a34dc1e7864b1a82354c37847339806085c6024731918e0e2448246ef9806182c60242e985d21bba1cdc9030f92214c277839a8bcf1414435823f014f029c2b845e18bc2179a349c8f70bc61a4a0ddc8fb0cd606ea083c10709991cb647781ed01a9179e2f389128e57327438eccb1198d1c5e6638cda8e2b23e40f681418282070a110c22104191b5e36b82f70ec10ebe0f483ae8e270194488467591fa0d0c0c286750af51b5e4c984330dad1c2e33385448dbb1b7447e4703886e13c2380cd2d0df735046a946f58d0221a42bd422f845e060a379cd73067a35d2378c6030c0206bc302825107f209e2376c6ed11f11bbe17389108ddb0754228419f832a23dc3658993033d1bae33d86610f961702374c5e503091b9e2f284528dcb07a447746e396f62e4236ec6dd137623f41f1887305e51b7e28c89b70a891b7647e83e310e615e236dc8fb0686061433381ba8db3179421985d28daf0bdc0c286750ec91a5e47d83d30a321a5c05b898909291b5620c84148da71204083854a8d9f23e40e1894f03910f261e482008d9723dc27c85e30bb11b1608e80d30bb11afe47d88530cd61af62a480b30b19101e47f814705ee108c20346b787a612e424a46b585ee061433285928d2b240c42987bf0d291abe47784b7086212ba0cfc195033e23da356c31d03e51a7647f866b115e121a191c323062d1a6e2a083c711e1067e27c819e8d3323dc282843911a613c21bdc8b306f623fa34bc0b701661242060c5310182133234ac9030536) (q (ReplayFast.packedGroup 6 0x71c208873085f30be439981828e870c441c185bc8beb17d447a410991ee04244c9874292332ea45b884ea8d671acc1f4839c858334d41608d36922f353c6a8846f1a4217aa48ac7b1108d0d066a48d4b105a0d0205fcc6918d602fc21d490f8ada0412486c08b011e1ad2485c9010f1e10320d8c6250a61037e47788f700f607a406f802b805606c2484c71511dd103648087a5081923b603d840891d7239c44c48e992021a9c3c7836691cf16a42d6817e893731a424d8c6a91cb118c0ee47fd92021a9c3fe48e38dca1b3a46bc59d0f6522fe48086b104b119265e586251791028e32480a3114a2cfa051c0a316ad22965a48b4b166e256459a43419a92202c6a5433b86820cec47e8869120902ee05d80d102fd0cb619683290b5512be21c84ae8437086c10645bf8d4e1efc4358853109900de09d80368a9b240c2df89b90a99169e2d388f4912f2c8c20d88f116a62d5437a8b3509b5104647c8411038d20a648080c310510ebe1d788f8910303f40c247718cbe030c2e042238002020c16f873f120e088c47b4345868a14d21e0c8f303be116202bc7710781014e02b805311dd1ed6482850510d616d21dbc8ef0f6a0eda310c9010e4a1ea42a843b58d721aec1da41cb91f2071449d81ca8c3b188430e8b9d173e2e545c48961170d21fe14f837501b91c2623481c28c8f240c4508480839306540e4445798d231ac38488fa853b0a7422b4265853a191a118c23104c919260518b5888af115c324427788ae34ba0d2c1a5197e336213ac2750dde09dc628460b84ea313222ec275189506960d2860a852b337414a434186762414435834111e50e26057845d11dd0cf646b838911ed0cee19d88fd10fe0cf2238c0af08e223ba312c62511e91a264408900863f1a2447e42a7895a0c7a007c00f054d04460888904833f0c640cf48878f3a22fa40cc083110d204645288f48f2f1c4444b4227844e2412191c3830645027e3cb88f6806f027c01b47ff8ffe2402403c80712011e4e3c988f48f0f0a4c3c3477f8c261dfa3c1c61311f218943c181c68e831a943a046eb8d4a1baa34dc53b0d3513b6482838309d91f3e35588108e5f1cbc3e7480b860620622c8c59111fd1b7e40588f289c71b7c47d441b8c12138a1ccc41b086e0e62470c9010f22116c23f40db91de01ec06d441d8b36107246fc1eb03d21f1e3e388f691bb1aec35c817e91b7231c29748d98cd6214c2a448cf8f4a2402466c44703b923160ce87af11e92306483839706c922fe21288b8917b0f4c2be48b98cd622bc3a2477799b60a521c3c9070fc60e1a18fc17f03be13fc2cc8552854f0a9c3bb42e792060c7c17382ba8f5f241c38888a30b3a1eba459c711116522de22087e3120a0e0c483455389ce154a408c3e5102108061f28200915b241440e86790b71221e03b870f0cfe221a2a3c8ad0a8d22d633c823f030921564698855120922ce0ee8896916307ac0e348a589c2178c2ea489791460a862ce8824853f0a7c150815c81f723d407d853090ab235c46580dd0522241a20ec41d10a902ae05580ad02b9225625684ba8c8b191432343ed8d4e23ea130c46f1209097e12f8261122109c612b8271087a1bd459a4285850a143c47f405780ae0fb4479440991de036c49484089127330c448c60b19ae06922d8c8ef00a210022d7c5b10b5e05fa142ccb9050a32ea447cac5158603b425f88ee8e2f32c438b829491171ac442f4889879e102c482426198d209846354887895a198c2e0425f98d631a412f87d191fa13cc47d44c998d225a463542618992098447e45cb8b960a32328cd2b1a861f743288d1f0c0617b40d78d550fa1221648087290aa105e6488832702f20d4a3e8c6010fa11136354844c8af323f43d683eb0af1220e23a84730881150e2a187d71081179e3c8878a8a671a84233884a866b23f43408334849f23e412789970a650dee2e989a10bad0bb61bd88f4821f2414176810f0bcd220642c817f0d72154236ac59b086e1b52113c869044d21f623084190b36215243dc131026a057243bc86b0983077c42040fb935e130207bc2e901ee03ec24e487591ee2e1c288886d97222e9a380c60108ae1c02430cd530c01217e42f89008fb3009c2514469920211a43ec485f8aee26642a8479b91461e6a42ec79b11fd216e0ee86b90b810ee61dc88f690b31c8c393817e90ab1c9c21b841489ef2eb427b8b871721065e0ca81970a69214614d85aa908f2404392883d8f5214a21edc3db11dd20c6056802e8ffb240438c87fc905f240438c88298f2215d2111c59d04450e965ce85f5173d00ee01d83a4820b0414478481985de0c04482818310562062410c4571a590be617c88211209035e06a893501ad20964658898827f04fc47d4823920a16ec4d185b89037011c06c48198006061240ac67f0b810e7e3d2839e8f9f1f3c33e416d91e605b4493816e9027240423287d98f2a15d233ec6a30cf901563d280548ca7194c3c782728f8305fc1a3867f0e6b1a8c2e0473183d61762341c1f503dd0a2e3e088c71131057e478810502bd009e112802701a90416082828b1205167e47780db01b201ec023849c82af163435e8156894323ec33588530b1a1afc0abc15703090c8e48387310e4a147218cc59f032e23da0c4c3190645061e5a48b4b030e06240c143fb896e) (ReplayFast.packedGroup 6 0x10943ce8309060a0c2c19d85c7062217942f1894511e614143da81290e2619fc30681df0e0607ac3b380a5091906a602184a5074e23ea0afc587035104464838043094a240447d879d0dd20c3c185815f06e60f1c36781c503d623d431284250e9e044447d8043094a0e9a088c90512020c3c185833b09aa107446988ef08820ebc38a88f30a0a1ed43e3867f0866077c08888b4874f0ca447e89010d4e1e9442f43738086129447d831192021a9c234415f920e2404374830f061623dc0af8043094a23ec48086a708d1057e1d784d511dd03f61c4894680cf1a9c29f868a80870c4448386e911f2057c47a842511f6177447b89010d4e1e741848305061a0c3c185833b09aa1c3420e88ef0e7a251447980430e1a1a9c1848305061e0c2c19488fd0ae21e9407e4043920a234c48b85050b6a16ac113803b0cfe23f410681df065e0b7c0c58043009a05fc153836f020a19242b6855506ea0dcc18183010b22019c0c183a7050e237c0134311862223ea34ec9050fb605fa188c9010d4e1c3423442bf816a24120afc6e911f6177447b879d120e23e41848305061e0c2c1b283bd06c60bb447a842502be1b5c47d415f878e1b3c0e2862501f604140af88f3084a2404353879d06120c1426a870d0622163c477869d0aaa0afc48283a70a0a237a3a7c463079a123a1f0c34307c11b5e48086a70e1a11a22eec9010d4e241c187830b09aa1c344778469075d15ee2f285e30d69107623086d485e723f417989830af503f619588f3065223f448388f911ea10940ca88f706321e7407e840f06ea0afc19e82bb0dae0f66457879281fb241c47c88f506321a742ee82ed01fa101c31288b1033d0e9e21b890511a61d3c3a587b50882118c3c54161993632b20afc1c50c4a1c540b088ef074e0f640af432d832a23dc482850511a624043c888f506120c1420e891703be0cb442e856d020a07e446e857492bb1e8c3ab85e10bad217645787f110b9251e480870d0f4a15724a2c9010e1a0cc447e86b10f4a217a39ec8f903a21cf249ec4e103f1245e41d8807088123864828d351a7a245a302c60507f11bbe3c8870d0c2919461b883731221192617688af0ad9185622d85138f52157226ac70d0f522382138c945127902be4a280af04e10a364a3865083b3185405789450c920a3437781d90a26135466947dd928e1f7216ac94705a914564a3851489b3251405786150c921362285c6150a1518d630a8634880718542014139815e04e213ec615015e2514324827c845b2514057822c879702bc4a283ca87ab02bc4a283d4886b18544a280af0c9210d226ec0af09b9104e057894508250f5e057894507ad095e0578256819b02bc066443d928a10f230cc9450c31002e4a2800b16da2e120d7c947035d0fe64a383f892b318546444957928a2daa4aac94516d1254e30a8c8a909b1eec482420984122132487c79d0d3919de47e8677063e260c17946e98dd21c3448047db8882140c2da4713920a0f4c1e68185088204a22e3c11b0b8d1ba6480856b0d4e23ea2eec2bb057e17720a3c90511a61efc34085ba807f0c24182830d061e0c2c19d81f30f7623cc48285050f7e24c2017c03f005d03f607e81468c1b178c374456b92021e442328574820304042b540b591a61ed2052c0a5016a15ba2e3c5c7056e0bb448741e5820a14c2074c1e501d2036a12dc4650c19019e2aa87130ada019c2aa420b928a1854057820b0a16132412d47b7928e181c3ed42f985f206843db464789ce191a4a8c7d30a4913d627584f50461253e42987c91085007600e8023084d252647d86a70975132662984c918a9251e4a389051b3623546ce49479b360cf46ce461598fe24043948c808bd325145b586148afb2e5c27b4497892625f424b4107823a041a11ac5e9036e23da05bc8fb046a02dc4e2857c825f150409788f28b1f23fc38687910b1d25165af831916c117e647b8b89172a17e22f9cc690be631aa496cd3d198624b2380ccc70e0104ee4108d40826704ec09949418f221d1249fc50109c91aa623187950d5215ca49ec0af11e2061c447827092772e740da8b9e90db06dc5b88b9f16f621b249cc1e9026e07540508397039d090e0bf88590b8106e612180af95062a140dc80af11dd169e5be8b9112310c6618c85a711f124de22e8c60898723fc3ce8425098524d61ba8297077a25742ee47358e461cd2380c7770e011aae35286ab02fd24ce2d085a302fd090e12180cd097e2aba363c8ff0f1e10aa2fec6250bfa072a361c6c30d8e123a498c3df137e16aa34cc8f70c721a62466c80711991a2e1f4868a806b240c0c1821500691a2e231868a8a5b23e4309852c925f08c45d38bbc925b22446944921924214d2089c7910225220628288168f371e6c47f427b8a2e2202014c273005209ea089c4250e890276089809c8463192411844e58c921392126c6490499189e3248626840b1924102420b8c92082a12dc64904b524a6481837505220aea1a2c34511e9249e48288c90f692496465859d0a69248e47f88a3090d24864d8852e923f21a4425491d807615ea472c9010f2a111c4728574885f23dc31c8505085e1f1a260c87309812096392882487c323f41a883e1063d0e16483871907091cb647780510e59246e39285348eb71f342a94733975613dc288875a8e63)))) (q (q (ReplayFast.packedGroup 6 0x256216ac82105a917ee17485fa8a0314045d3465191e62cdc37a820a842f215c31182168af30d0c2bc45fb8ca20ad2002c43d000a21b40c3451f958a03cc56143f9859e17ec0d7851f04ce0fe411b47db8d9e07b447946bb8d761ae415342b5856a240a3dcc0810c1d1ede09588f2856b0aec4a182b48ba30bb41ba84868b9f18342e885cf02511ece22085228f17263c08c475b834602fa280c51117110fa61f4844089a71404272440b9a92352c20583030602134a249cb89174e246424983a4836f0c0415d41b5973a2e7c1d281b7036a1422390c6b10ced1c4e13b8d40839f07440e7466d89ca15ac280c5af0a0115564808791108215d4403846108810c462cc8310856315544b882b084e32a64591866d087a001413844938ebe10f2247c493091d185e59188f111e62cdc37a86168e0b317432b46fb92021e3c353857481f303e407b46e983ba1b5e0ef85228dab0aac148822b12051a565e0824c8d172d4c4aa4677908a274c420466d95322c8c478843d015e1cdc0b54669920223e41b3857511de11c40f483568cc7237440342db85b62d2a32bcc7312b1192648084710ff9185e26d843c8c1f240423088288bfb3264656432d8f3a0cb22eec3b51a95171e27e881f09de178c29045bd887a2df22d7c43d09d5115e6348c6b08ae1c1448945898a3e0fe22c3cc7312b2326212ecc6904ba31aa2c1c3a712b115ae5a48b4b030e06841b9452b904236242954553977a08c2297c43d16fa2e42295cd411aa618043db451b920e239c1c244cb8f7e08aa209c41309c90fde32588210df614521dac3010606060a1d7c7bf09950cb61a1832c869f0f4c28c42f99a920be46a543118a06154a13dc66b10a609ea187c90509fa20b42de430d9146235a072c0e508110c2661e820a860b262c203427b89de200a11ac5070a1508a632f881483cb16642cd817e83631db42c840d781ae23ba064cb9d046a2e7a01fc03f11e1010e48286790085031e1fc82a50a3d029615d855505da0792021c82b0b7900fe0218903120200fc44f80c9018e118c2c180a48193240401f87190f22010c481830f061623dc064838908ca044c1a7866c81930c2c1878901007e1c640218903105e1ae435d88f511ce0c3418483050f2208a447e889f0f760a2c48240c792021c643c88309060a0c34187830b105e08a41da88fd0f66213201fc9010e1a010c48189010192118423184ad018e23f4358803f11ea14bc153894511e5049e47a82a702fe23cc2cc84e703621142064c901018e23f43588791128d031e01f88f50086240c4808309060a0c34187830b03e61eec4798905018e118423182a70d722062063c043120600fc47a830f06160c2418683050f7624143df81f311e624043c888d30daa1ed433f82a70d7615d201fc9010e1a0c2c1878901120e00fc47b81130f22031c47e852b0b0e0322089c46508b603261d788ee818f010c481830f06160c2418683050f7624140f988f311ee00fc483890109aa23bc1d7853b0b7e23ea01fc9010e1a0e244808791007e23f43588946807f031c1c489010f22010c4818309060a0c34187830b067607cc3dd88f3120a14143df80c911f20fdc09380a111ea044c30d8623007e11fa093c90109aa23ba089c8f5115e109448287910a360c4424780b104f60a6c33483df024e044a1fbc0c7071224043c888f50b32166c46e85748193010c481830b06120c3418280c703e623cc1c489010f2215ac316853b0d761ae423f85af04b6185c307803f861e0c2c184830d060a1eec482803f0f461e9c1fb40c792021c341c489010f2217742c488f70712241c48087910086240c1848305061a0c3c18587bb120a032406389010ad61a9c47d40c791f2065405081cb0c4a23d421288af0622171c24780c701621a5447d45dd91fa1ac44a340c9819224042b586bb0d7224cc47a40c98632010c481830f06160c2418683050f7624142c488f70712241c480879111f217f449c88f5084a22bc188848f016223ec44380c90d29162648084d511dd161e48086b10f5a1572249c0b10925160e2ce88f482230444482456d8a7213fc3ad40b58d0202d2297c6630cad1346212890e894b1e743358548892f191432543a798aa312462e87de87331ee400443878d5e06121b9c5830b120612188c49711f506a65ce8ba68223234c113404386161ba40218111035224043c887190622010c48087190f220c1418481a902220c34187830b071220bc114883b11fa14bc3dd88c712090c461a78311119a12c21a7c9010e3223e418c86cf11ea0e1c2d6859d11ba23dc1b386e4865b138c1e984d0862320ec25841a9914623d2088c6e9022223d402189010f2206a4187830b0fa6240426a879711de0ebc47b41a9920a0ca445f88fc82230c3c1858309061a0c14480879100861c641c4822911fa1eec482882f0d761ae441d89010e32231c47a88a311d503f633b8184806716a42d68720805f00cc01740a58732077441240438352241448386e911f204440ca88f711ea0c6402184a5120223ec187830b083a234c48b80a50c4a0c4448084d511de06a4483804302220d3c37488f90336129447d86a70f3a0c24182830d06160e2407e80ab11fa000413481f3065a23ca188c945038e23cc0f587b5033e1b6433f81df1169029648288f511ee240420e891711a6) (q (ReplayFast.packedGroup 6 0x2b0a240c4210eda1d12146c4e7090109e6274828c84a3141409441a984a209e2002c005035117ee1fe89930d9517c643a85528aff15fc2c089128bbb108c219845286cb25cc1b24593819a136a27bcc61092f31dc2b64493994a14da1dbc819155d0c2e47783eb0c720eda032c30b00c9097661e82da84832cd44798b2311e2195c16d85f304ba090221ec5fb12050fe66598cc6873323441cc42db89be195c3ef84f304e3315428342418ad60f5449f41979a9e0fe2032c8fb00ca240423286fa82631e3c36380df9316164a002cb8911ee124c002891880cb2404032889f11f902e616d8b4880cb24045da833b032e2c8c3cf80a300160ce44798b35167e23ec3c786a706ce15dc55787a5019a315426d85551702187461e826711ea01945c485f90d2a18a422e8b7118c22dec3178b91120623dc1c18c3d11f224043c786a70aee1e9462a833b0daa0d9c37d8471067223cc667895f176a143c6ad884d0a8e34dc08780b90d4e1e3c2498ba70cca1eac25e40b98aa6311c62e80b912021bec23184610bba197c37440b98ff2169c24b865718d202fc12080de80e324b46a74065832e0cec47c833911f6240435386d511ea02e4481851116461e7c051800b166a2cfc3c78367155e033426d8555170218745da8c3d04ce15dc3d28c55009623bc37d847111e6333c2878d5b10fa21342a38463116634dc2f8838303d2043c5b88b7b172e13dc34a845d18c218bc30a88f906ce23bc0f48425155e15dc480838f12be01c4478843d04e22d245a587370ebe07542c5858505ee19a418d8135026222a4032858e8c2b13a45d38553188e1fe462e85a7092e195c63480bf0482009a2f8cb230f3e028c0058b810c3a2ed461e826718aa333c6ad88f1170e2e545d5869508ba31843178b7116f621d42a98c470ff231742d384970cae1f7c2f9825d0cda141a05cc9010f1e1a9c37d88f30d7e08ac45788530cd619dc23f87cb0a92026c05c868505ee22e225ecb9d173e12f42f8831a8bbb240437d846308c21a9c45186e90c2a1772314c9010d4e08ac33b87cb04ea077a24bc903079e34842cc86290c7a125a331c87b06ad18d6465868686e72d241b98b4a8c530f3c6c48603035e08dc30286011aa635044108777198e3294658462789de148230ac85f084a1d1c4a0460f830a0bdc22945e98d4602143b845dd80ee020c42d427580e61ee2102c20504e91756313862884cf081431441af835e099a128c1af04a1169e4a986348b33254c64f456d92a63272051c0a312ad09365e1824c8aab2d544aa432d865a23ea019c9b10065150e43f8906844701dc111453191ba19ca280c6151201044e238811289cb065449c44d5926a241a268c0911219072635988fc801f072447c400d801a003a188c7c5062111fe2cc856c88eb1bbc480447389aa24021ebc4d111fd0f264988904816f1aa448040b1816202da05dc71f0e8102060408075116d026e04d80ba832f0cec482819711f60f241eb8900883b21b4272440199621c021eec44111990f5e353888308ea11cc2a188cc87931bec47d42b18562240a071c8ef01c6206a10cc3dd079103ce02380f30449083610c820c874f24142818110868b0adc6a9430987ae139215bc5dd1a9102d605a890481d303a4477428d8a02169a116cca51959065e48288f111f223ac09588fb045a075415b819711f2079c0ea812b0dda0d5c1468900832f241c46387d311f223a432488ef032e073215bc8f7056e1ebc47a428d91de11c414642b791e208b447d88eb0dda23bc480878f0d4e0d9a146c9010f1e08c63d4847e845b23ec482834511f223ac33181e7176a2c8c3cf80a30bd2255c54c81b9112e25545c0861d040a23ec478812b0dea2414287833b1ab60adc5c485f91782093413a841d07120d5c31288f516e224046678819109a0c142a384250d4e11842318aaf166e185c47e8c550c1e217c1158555119a169c49582291096012c3d187a71a42032c05d8bbd0802149c652884f004e14c42ea8231017e228c454860b0c623624489844f18c217c456287f9173a08b44a98309074e30f431a895904fa18dc64f8c9b0b9619146588cad198e330c3bb828c883b1bec47d4345920e231c3e989010ffa11842318344851b2244410828c856f23e40f3879d0256241419d86fb07120d5c31288f51202151c212841d0d4e118c3a785771096155446682290f461e9c42780cb0176178415b474f883a1d3c220490f91ee140c2cc85d68cc7241447d89010d4e183c19d890f11f5183e3eb89010cc6201c307490f920a2404353822911ee234c42f86fb0a46212c40387a708c202ec42b884f119a1a74281890f11e9222e3d286dc86ff1184231817e813302640bf430592021e9444541ad83be0d5c21b88de81cb0c14486406591de240c483837505e20ad41c5806506fe06b4072490f92ba23da475c8fb11e6241419d884c919b1aac114817e8a8f1e7442b8546910f0bdc44348b5887a13a2331c7d70cc61102458c8f903d20654367489f8f4a1ac442f486d96e20f5a2a3c6230a8d21763c786a70aed112635387a90891213648086a70df6201c2aa846103be1104114482f8c020fe23dac90511a619fc3ea87b48abb118c2ae482991ee234c21c86390a0a1f1a40cc4d512011cae4a9872b0eed07de0fb89549007225c4aa47df98ea) (ReplayFast.packedGroup 6 0x2206435888084131a9c2654175894605ba0b9c6a70411042e085817502dd0126024817702e5204e409890691b324043ca840c91ab0b6c64c45df830a183421985de8b73241440f87bf0b71083e483838306c50836107820c821305fc226810891a332e413f8cba827b128c09e44a5894a23ea466c11702dd153e47e8c55017e18ca2a5c54b133e153a45ec573139a15d245bc859060901e603c89068ee71dcc65d489f877a23fa3f7c9010d4e11a21dac9010e520c120c0c18112210d1e1a38812842b0f3446c41fd827e04143f781fd1205040e4818375076a06dc1d18103030506de4818215036d225e4dc851884a3094448248838d4e253a3eac93f019303243ea487f993219a432b42e3920e0b8c19e891a90c7240c14882e905711f5628883a511ee000c49d81828d330c640ca86988bbb183417b85dd030908a63ea82288cdf07ac0f6823e83b7218c48040fd91fa19bc34981db01f905be479816f125605c235cc7d50d72212a1efc3df120916ae0ca88f516e216aa03cc7c900f121d62228003045d21b63d288638e1a1dc20e3c1eb0c5a071a1dcc6d90685042642c85d8814f23dc47983b90866234c2828109014e061414d86798cf2205a42ec8f711a613c227ac8f7170e144427a4567920e0b7c1de4079914214f2036c06d00f2159a42dc45f086120fe432886f0bc1103e19e89cf081d0a6648382df06c907ce11c81f28203057414c8100893f240c109849e900b34d44028d369037241c1ba82910dfd190e48283830522043a28acc991966190c322864b10361452168c2d103dd204e463885b136214d23e1c8910bff124c66240938872024a1b4c4710bfe0e321b2c90706ca0da23dcc903052210c64818183093a10c23adc1f500a205ca387c903063a117a31fc8fb107e1632057c0af11e10cf619e88d5120910860478087011a10821edc8ef08b61ea41ed439f873e23f20e2c6250c260712070c0a30f3e2c8a06fc0df11fd020e04180e08c6b1c9431a427b915e09ea2ecc7c31025165e3ad88fa846308c44804595826e1ee2215c59511f1055e0ab88fe87ff165c21542298e1e08a21b1c90707fe0d8a29ec9070a7a273c258437b86f623da037c26b00dd0ff647b83fd0bb1129e0f584a6806f08ec01b4217913a085a1ccc63f073117a603b85e8845f08bc65c485b91b6241a347c0150022061a216c8630d1d0b564818d2105a904c609888fe882f105c216425d84ba23ea426c1a30889145e09f82b485c32414172894b05c1026606780988863085415a422f99760a1411743a191de0fec0c28431074103e628b88f481ef23cc0f684d681eb03dc07c80f50939212647d83430d420d3c36d421b841e086a41fc97d0a89145e20f85168ac7158c314c94d02d101be0378628827b057409e804f02e520be48087270609206e6a98d4110421ddc1168cc88b67012c392885e849f07ac0f681f511f216cc127477990a612ea2bcc8fd0d3e15e23b9c7730ef2244a3d5c7bf0f55204e330881484fb1e5425c41d984fa172c0ec872b8a1e32422f5c9050e56060a152c5eb05491fe666288908b4b169447a47e792021a9c40947c591e6128c0c1810d02d90e76029839c8f831c943e0471f84721c7a3cdc8ff0e321e6a2d2c9010b4a1e5447d45a592021c941cb89010f8a15d447c85a5107e16523e2c39711f21194480474191421c9414541079a6a34ac69e88e11aaa20ba060c0c1020e061237fc741120d1bf647d866b07eb23ec42983f483ff1bfc37e81fe8f7304ac09788f30f5721ac424473396f617e45cb873281cf240435380e68cc723e40ea86628ee32174480476f91fa1e943588681073908c622d8230878723ec09f82130ede0f0a20ac5a3082912063ce84808eb71be445e430997120c221ddcc3d077510b621684148bef23fc38d85f6830f061c47844a780fe129c06a44b3920e1c9425944498f2a1c9422443218c4223ba0d9c32103651d3e47a88a10b891bfe2f086ff03fd017e02f825284c7098c10e82528e830e0c1c5472b893a0874172443b84160582131c26308750f7617a83dc8ac707ac2b1471f806e0572380c4d305b505f60be89108b9b241469b83cf040d037e20382f701bd158e08b856303dd142e086817284e309c4285411d81a604742e640e1868e2052030c8ef01c223b202ec05d00c2094a104c8530f7e082213ccb7116f609e447a45958c2611942ca46ef974e093236ac2ab10810f7e2dd89a507bd13de22e84f68d970c6436744c39396130a363cc770b4d1ace49f851111e90f2e47a83cb0d651b162798c3e8d67144449f400788ae001c12f4129920a1f4c09446a98fce15221f4c6b107d21302278c8f311ee241428280a7017b13c405e85d88d0f02843b343bb91fa314c2798234825323dc48288c911e614141dd8809014e02f605e81288cef02fc0d0849a8c1f23ec3ce83cd078516ae5bd8874865b23ec350832c88431084307442b8c5a14ec0d840098f4e234431d800884b70bbc49442379096211429f81dc825316ac09486c5030906be0d782368363184c12d4199988e24fc16d406b8332074c0354157884606c2062c0c502ae10aa14accc3052919ce3058c608cdb31dc39546698eb6126a314c19900d517ee47b84f90bc617ea1f0c3e111f9185647e83430cea0f8c39d43fd93260ff2227cac5089e))) (q (ReplayFast.packedGroup 6 0x15340a980c0910f1c34443474591461c443a241ab916a06aa401c93f11a91b7e59f88028d2723dc46986928acb014c08b85650dbd1f6649888fa80f72e2403d47a1920a1a0443485bb01a6089a1f7c3ef1201130e47f879d027e130c3d042d385ae0b4c3ec47b390d21eca49cc043056924d609f863e90bb195c2cc45f38cae160c2f9885c9267214c2568842926324043538544925b2dc43994635914218d2495c6730ad924a6623871a92430b4c16b81ee830332e465d862d050609fc0c0407b8b7a01ea254caaf09522ab248fc88f017d21760b583ca8e37136c42e451599221452146c7a510bd030e48188af0e36030c256828c881321f4204468d833a066c11c41b58a3e06d215dc903053e0aea06cc8fb0f2a214c42440238e4a1a3200fc01f004603622aac6190aa90db630c836c909b1c4444c436d95320db2265c02709951fde4268d28881b246c206456d8fee15b203dcb91035500ae47788f700f600aa2b1c9050652158a48dc7291201246630c85bd0aaa223c0c349178c2a2dcc399476d988e1db222cc05308b110260bf88590cfe19f2015c02b08112436480845b108d1236262841f0919238627e882d102d1a363ca868c917b312426f48a585de0ad23e8c3391045174e27585af111e02e2284c5d306f614242eb436d91de2ab41b685548937126c47d40bf817e1f4244bc6c70992169a436c1b91645186659a861890bb125c2b684c989923172280c7950a011556591841a862f0e5c14b8316837306e43458555114a0d3a3ecc7d911e506ae5b888f5125e154c2888b890b5d069e0d381ab02e1214649f81870b5d213644888751985208e479805103da00c240ec8ef155a12fc26e48038d161bcc06643ad875a204a400c5af0de613aa170c90506520b8222cc05108b11f7e480844d0a891e4630485f88f17241c1cb88e08ddf0d3c2d7458d8cd61e3c2c6455192021e94393855088a723f43d2845289db2e4437742e3920a045427682e28d63240438c877089571ac425540cd819a1a2c2aa88a50b2518663148b3f0aaa2c8c2c943d791fe19ac45784c307ad14d630c8534840b13a4304861d0bf2081213cc5e504f104e631481388adb31e42b6459998f216622d3cc790b4d182e63b859889b7182c631445d88ba136a3b6c45d18c5154e5d4855281c303845bf465d81c22e02005c0e10015028e0518b7e8c13028c5c044e98146002a057c0af09d113ae05784ea883702bc5be41b98372106a24ac1b90c110336066841a868f19740bf42c390ba24120b2c87b092904a609488f282c70d1c483405982ca058a01ec059007a0b0c15d43eb88b60faa186c719061904b609688f28d671e444804447888e2402343c86d12010da618c836881071a1c47c407780ee020a352c921120d108e2198422887f10fc47d4017802e23ca351c8bd120108a635282288beb02242fa45d98d461c8c2ec468d8d3e200229ac61d0a69194e0ea868c840b1a5410245358a6a0812314c0cd0c11185647b8b870a2212d22c4c1f51209158e482828f05d5132e010818281fb1e2c07e43d590d2132a184c3d506110eee1dd88fa85ab348431e86450e2e0b522a2c9010f2a119445e450991e607ac08b856282670c74099831686131acc18443df911e147c284816a836f240c1ba8015036e0f7a28cc8fb0a8a146409f8652820304cc08042a5854a1622030c8ef014207a403040e391de028407141f591e60ce408a83d103ea01443144083810a0eb4041420f841e241a2ffcc910b9217fa229c8fd0d3e1852211c4230bca1db4229462f91f60f4c058848c85eb214448240c58da60312012c2f509010086010802501b1141e238846503850f8e32b87df0992141a19bc28904670cdc1194129920a21ac09443d191e6014419c868286a318bc355431f91fa0d0c1a8887907c60c7a096c05107a1005e096801b002e004c19587c4892b1cfc04e815c8923124424a45f5812217d23ecc62903dd083e151820e8f5b0cec1a947738d62247a3b2c13f0a910fae31c83ea8d1b04dc208464785be0e5c07f43eb87d61eb434645358e661a52085c8f30256042a21fc8530cc210fa0f1c33d06aa14d20e7c1e3039d111e3ca84468c6302f409086bc8c5f191c48142438cfe090a316c84d045d072647e868110f2072230bc77319710bae482821d05d60b8226dc62f0c6213246304221801a088448287bf057d0d3e0dc84da836306c44808823019a2abc47d87a901cd09e647d85e3099e0d3a0d8c8030b5609e430b876511ee18b40d889008ecb200c13c86170b560c640ca88f50a7610ac48041b18a760c640d888f487df11943d283ee869f0d3c3b2468391e6045434146f99206199c40e84f4800b00142a945978b2e1be41e988968b5723e45da85ab0aa5179e38685e682c7058c3ec454b967e1a2a126c695049a16ac5d944f58a96240a13cc8f516e209e42a984f5032a2eca411c0cd08b62aba338c2ab0546208a00ac0190036005448183750f7114c646387111131024e03b88ef0c7214c43d480928cbb19c432e82428f231e444a3472190e61c82485c7ef11f512d65ca8baa8917122c25a47ef92020e243f789cd01cd23b635388bc91d71a9c3bc470591fa314c279870491c3241c0ca820e91b72404238870d1215162e07b87c485a32d245a585850b16244a166c2cd05a1) (q (ReplayFast.packedGroup 6 0x11bc48d46ed920a34d44a545d39646174a354cd290eee017a2fec5fd032d124e24981a48c0b147c18445f980e215a22e9ca990b5e1cdc27585d3011e05aa2bcc51f098e18b229ecd5308de1d4a208c7a10c9e11bc69b432182d613aa175c7e90d5109861e7826085c72404392830485bb0fac2bc421d911a23920f3c9070e4a24920f1c9071196258a024c049120104f632e85f880931bb4483804912061f2445087d911f223340f388f103aa04ac29e85ad0b521fec1b488dd01420c82024c969119a1f6447c804900c223ec48086ed0892241a024c90112d223c447d86a7119a1f6447c812b0dda241c02482ab0fa61f843f18905022a0ce4175860509461d6c4774049920223ec3ec88f90dda241c02480a108e2211c4774049920225a447887d911f223340f381d502561bb448387fb08220e340c881930c42079c0958905022a0ce40248725093a078c17182dd0526087409e4969920223f437689070e4a0c124b2c1df12a1258e388851c919b1bb448388cd11f62404353872511c9233637688f70eea2402022c17703da01123d8c1ab07711dd648388cb0bcf1ec4483428188c6179a064ccb919760a141408775030e0322409c68f045d1ec639286a48c43241c39287d3102510063228c990c96195c3018011128206bc31684008c0b1ec431044d38c0a06ba064c0c909a5030e48189010ee219ac42980c2916b1ddc09d88918c7a224c3228d290c9e34f46aa8890885f1e8469486d30fa222d204fc1a1085e027c25188cc832f04ec6a986010c7a224c3228d2904ee34f40cb44af8f5212ba07ec0fd11ed258611a85c885ab0b5448246f38de606e24aecd5b0c01039e22d80e68cab19dc2c3446d88da19524acc7250e52206a30fccb9050a187a4abc93f04b915a615985688d5b08e435642f982762082038c2f90c5a01c2376c6ed12021ea447d845b01cd153626e854c92ab32ec38e494f8276224c4a745698c0e15a2410cd53195a181c44981a91a5220824a3cd37120a3294495871d0eee0a7464c8cad128d0e664378398929704ec23787f88aa3240423585508a63228c3e988e70a610d961ba82f106c9251e4a188931a3e1c4c1e787f88fef1b4c44987f68ddb1f6447786ed11e125160318d289287329469b8cad0ea21ddc09d864f0ea62242428c5370d16172c3008d2b0fa2354a3fcc64b12891fde38989428ea734dc4828d531aaa35246a587611a7a0bec3fb42b19a42251a031cc9111fe224c3fc8cb919760a1429b828110a20eea02fcd210ea6240a02ec05d00c6017c15848d5892e18dc38e86450eee21866908903120a34dc1e788d48607326413fc9531a92352c18186410c8a32b43a887770276193c4a986d31a9606bc416868b10ea09fa410c5cd1295142e251850b0305114e439845289b3329426c47dd846a348432085370c8a1fe44a347538ea60de4300868b0fba06ba379c6f30a951dee6908903195a1d443bb8821027634a432788930da632ec0d4877b06831a2c1a0886083031a2c0d7417d8302000c0be48918da622422b4c68b035112ae2b484aa92a7190465686450ea214aa43fc0cd0de604e2295c64b0eee14aa30fc929188e190462e86450c961b4c0d4868b0c02354c09d87770e3a187c65d8cad0ef621fa4a7cd531a52253630385cd0352252e159868a928f34a441043f78c6e1c7432283f6928b1b4c4a1cd53112322440d4491b90c21a2a46ac7a10a5522d66a981af11231804345440188021812410cd2112061d4c1bc86010d1606a43eec2cf0c9b193c3d083cf1a6909fe44986011a520de20beccb9197608bc141827f02f913663208cad0c8a187c32587770c0604ec0d78d530c0218120d2ccc30349031e26c80c684ef09dc32647d184ee350a3d0c8210c991d4e4108d428ea332cc66446419962190230fccb1199113a6274861e8017002c30f461d89d21872382c00b0c39180e6c386028c0b361c30246d39b12180a303cd890c0d1a2e6c4860484830904382417982f223ca0b6c16f02d9090e121817e875b0eb448345978b2e23ea31ac59d0c6917fe3e888f2895712ac47e409380e601d4049440f9236103a057c0af083706e420d41d991ee234c45a41079922082c2ff85371122041c2e581d910ea1e8462a413982721a2a0adc6d302b51b16201863c877323ec61e86c48703107c08d433791ee234c34983b883f70e040fd83368dd72164375817e873b1d4c3a885d682db05b40b8833b073913b647b8b870a2213b228acd211206362464d8cb3198e1ddc41087dd1a52224446a8cc285ab23f42798c53126e1b1c69b8903079e34846c48c470e0a132428a850f194a0b52445c88f0a3e1ee2070c00b0c3a2dc407044f7987a23ec47e8c5309e613da362cc470e09031647d89030bee23fc33588af0f1e214c25680c30189182e00886568be724fc2c1425190d60942264c60b09921662263cac5098e2b0a1e5cb8711ee160c32b85f3079602344454045808a109a339cc5311fa19cc36245f58c1a142200dcb9f0bea2e7200cc01b003202fa4a0c0870112126a048c08f0122126a008c011002602fa362c4970d8a24a22c6c58d11f515362d7854c92771a3c31648d5994a32b226fcc3d04ba137c2cc48b58d26129c08c488b911e19a22a6c93f07750fde3bb8d8907ed054e44588fc828f241443481468183) (ReplayFast.packedGroup 6 0x324461e88fb092a23cc59b810b03ea1bd437989051a6a2dc465286090e6614d45bd869508ba2c8c201834f0356311c49486af056e09fc447820a80bf23c408688f7120223ec3ca86a70d461184231852b155e23bc66780391206356c088805f08760f3c652844b0245017e0868bb5187a2e1c54c849511ea23dc28884e904ce23ec2958aaf11de333c01c8d5b192223cc59b86f50de62dc4304891716f61a542f8845d188e24a4201805e82472ed447a8b71164634dc6488c3d170e2a6424a88f70a2213a413380a30c2a1a5422e84031a4223ec0dc8b7b0be2311c49486af12a6191464c886105b61ddc49f871d0af213aa034c8f3025623bc0f68051084e05440344111821a2ed461e8b871532125447a88f70a2213a4133890111f61e5435386a308c2118c2958aaf0fde333c47f803912060dd46908d5b192204bc088843b0a72077c14883cf002a2c8c45b8859194a06e462a885f0c12245c34a845d0806048c49b804b11f2329447b88ef1a422ed4648805103da157c2b083390e5a009c5b8807f0a162dec3e380110be2234c3a484971a6e32ec357852682472cd41a789190be2311c4948c5d0d5e19140a18c55187a311c62e8a99092a06e430489170d2a24a469088fb106611040918d3710c21af44a9877719321c7449d83ca8287207422a814311a6090c33f8881027e096a0a1cd21153234dc43089530eee326438e8813079504460868bb5187a2e1c54c849511ea23dc28884e904ce23ec2958aaf11de333c01c8d5b192223cc59b86f50de62dc4304891716f61a542f8845d188e24a4201805f9646324461e88fb15320d3c02f85af100501a60e881d711de23cc0f6805112060dd419c8015084e162c0a68027050e218a01cc8f511f600e43e488a1120214ac353863511061c9447588ef11e2111c47b807303ea241414580d1021100e647d8853007224043ca86a70d46210c2318461095900e647d8853007223cc29f89010f2a1a9c3a886a2807323ec429810d176a23e46ad8c91187a2a6424a814300722404667852b0f2a1a9c4778aaf0d460144652846308c212b444a8611166e1a0c41186f3120a34d430487730c3a3154478826716461bd407b834f16e208bc2de8733035601d434a8c471252326422e8937112e1abc38e8cad0eee0a743bd4039821a23e40a180390a5623ea01cc8f1192204345da8c3d170e2a6424a88f511ee1444274826711de240443e88fb0d4e214c3ca86a308c6225459b86f30c12245c34a845d080623e40f68051095a18440f7811710461fbc0e6803906a6070c0348ccf1ab623fc37a84d700621eb40bd814d16e22c8c5bd834f0be216bc6238929127e1abc12e8c99045a1ddc14e811111fe08b43578ccf0eee0a7408688f911de208c47d89010d4e214c42587ef1ab610bc0f78ccf1202356c1ba8291194a32b43bd8d3712421dcc165838b057a1ca449a885f009605a2217cd1f0a661dec21788051a9504464828d350222171c3bd8c550cee2582299cca51959043649888fa803b0144481837506720054148801d02190ade6528d21120630f447d8645064209fc28f820b99320c2416d405f8d5e348411682651206324454c877700be34a4395820b111e15e428f82b7085e329465642b990d21104163853305711f0e2e4877b91261c4c32786d3035e1a2c3008d530a7a098468f475188c22252395c5c90f8508b611687508d5f3294320442f8c7a224c322842e81e71ddc07946ab8c3e1cac1fb461f987a23ec494861f07ed085647d879d0f961f340bf86ab04290db647784bf155a2a645bd887f06d91aa647787a90d5d1a3e3bb863d053a192c3fb446f920a34d423782068bfb10fc0bf45538cae0582251ca99155a1df4400443198ba0d063bb86570bf9018e4ab8c988037006c03142639a6a241469089030eee04ec32783411121093e55784ea82d323f40138262821b10c425187c5021a04bc127816884c7098c0c14321994a3484481822f0641058669086410c8a34d40b0452b92021ea407341619932058217fc6450d510bf66a48d4b05fa0adc17f80ef11190c8638e82b70a5503360668b7b15322e44497855300360c82293c6450689041e69086410c8a34d465687510eee04ec3278aaf11de0cfc347851f020d0cfe6908903056e08bc0cb417998aa30f46238c5d166e23ec47e8a990796149c3bd4031997232ec468822f050600c419f81788f5b119c0a887ad10951c6648087150d4e11a233cc0a30c39110e2218678860734d44828d21120624ac181425591de008412a46d78e3223921a2cd21120624ac623871d18ba1ddc02f813b1a52193c44986d3195a06bc64c868b0cae1804008834488971104292443b920a21ac48086a70f2a1ed4351846308c2110436b4075987a311c62e877a80e7240403a807308c6112a0b0ccad08760fe445a40f382c2065a076c0ed01e6060a466cd351a42132432083f70c8a10ea3bdc77b04b9092e125824701a920ee4808719107609d440381dc8ef7195c48f830881db23bc07680da8e73045c080443b9a6a241465c82850a1e1ce43bd434982d610ea192c3250691223607889108ba72cd44798a9911e22c8c1a785d2903b119c4a4477d953220721a0ccb919760a14369877d068206a23f2c7e5112d1fee480870d06091fa669487d1082222443698d370352))))) (q (q (q (ReplayFast.packedGroup 6 0x23d41cb88f908ca14b42d085a30fbd01f601688fb1202007447986a712021e542a286a311f20e241cb8140805b23ec48086a700fa23e400e802d026e23c2016c8f111f600b422380af003a348447b88f50b3a02745c38a99092a14442748c3d00fa2ed413388f9072e24043ca8ccf192200d4080845b0a0e23bc55781eb03da2dc459a886d0ba62c8c0518b7b122e24fc27685f108ba311c494840304ba1abc64c8645045a1ddc08388fb005a02bc481807d006a23d410b88ff06ea007414b8d2111ee167404e8bb50a222e1c4808795199e324461e8a99079e1c3c4458ca50f421c941d888cb0bf632b442f8c550db219dc43a88930f461e9c11a8d290a6e1f441bc85cb0bda353c15982cf035e0a940638d3716922d2c1b9850510d616142214107920a249c09488c90a0a21ac41b863103bd040647d89010f2a1a8a058c8fb07a602c424840af91f623d447b802d11422404392887d054201cc32d402d920223ec35388f500fa007447c88fb020e240c05788ef072e240447f83bd0e521c64134826b101e0a5c1b1809d0f2a15d4384846303d623dc480887d067a23c401689050f6a110443581e503be13c2016c32912060c74099823b0472040401682c50745041e47d89010d4e23ec47a88ff003a01f404e810711e223e41cb810d026e240428381eb1202118423188f711f61e54429847f095a0a9c42c83470cc219f421f885f09ea1d543a38757023a1bc2086c8fb12021e54351410791f223c409b839711ee24043ca83bd052e1a9c18e872904d209ac1b1847f0aea217c384833d08c611840f584ad08120a9c482867d0f761d5c11d87390f8d02be47d89010d4e23ec480879508b61a8a04ec8fb003a01f447c839711e614ac3f7890880fb24c447d406d8c8a3264376805f845a1dda020c4b9070d00e620c83b2806b2404353821c803f07b419c851f0a150076478890111f61e5435386a308c2118c02f81dd0a5623bc2d987ef11fe00e44818375021a23e447a801d03d222c41ad8355020e12ec40e806d11ea23ec02f821712021a9c392885f003a1e54351846108c6077408384bb109e12f401c8903103a1fbc29588ef021a22c41ae88f907260e3c1aa835b03d20b8c62a85b3199e23fc1ba8d211ab62a6400a8455111601646528035008225444b2812f000201dc04e801f02ba04fc02682b509960b04164825280830774690890311f2356c47f88fb1a6e007c0978523067621ec000878711ce01040bf406d920a10ec463895110d62594015812f00ee19fc1c6813f0da216ec2da8625056a040c27d880b008e1234112403591de01f403681e10069008643a86770e3a0d0200fcc91176a30f424a8b230372182430e8267155e106c2be869508ba100c1e788f911de07a447f88fb071a2dc40e880af125e311c4948c5d048232641168cad0eee065c65c8cbb11a208bc14182e9003e0084192891080b304ac02c410780be23ec3f7852b11de043400e88f903d22404353872510be0b8c62a87950d46118423181dd0b6623d410b8aaf199e00e45da8d5b192230f454c849511e62cdc08581f500a21bd4095872d0de6241469a802716e2329430488c7085a2c8c05f87330a6a2dec25e834f0c661a540d58403125201d464c822d020e32b43bb8b89067e05dc0d3401d920223ec353805f0e4a217c3d387a305c631543ca86a308c2118c0ee88f5042e14ac5578ccf00723484481810d176a356c6488c3d1532125447b8b870a22167446582a109d2226c133801d097610ec4278b23079e178424c844f03720dec315841b0c12245c219874b0bf6202427685f10936329465d8d3708ba044200ec10d176a30f45c38a99092a23d447b851109d2099c02f89010e4a23ec3ca86a70d46118423181dd0542226c465859d10be1e9c3d1852b11de16cc1718217155e1fbc66780391a42240c47c8d5b192223fc4798b3708a201440f686f5025616c439686f303ae009c3678b7100fe182448b801d16460e4c5bd8695120a34d417e85f108ba10b44948179080617842278c990bae1424328822d022e0c9c2e4877702e205f40cb4111988e24a438e84030861017e478805f120223ec3ca86a70d461184231852b155e333c01c8d21021a2ed46ad8c9111ea30f454c84950222050c43686090c3a099c0b4810d176a30f454c8495028621b4304861d04ce2cd401c8ccf11f614ac3f789010d4e1e54351846308c2017c08888f911de22c41c9838f03d22abc47f890306ea34846ad8c9110360a441e7801512b209a413583b5194a217c43d816518aa012c1c6804d044a009c5b881d1030e1ccc5bd8b230d2a0d3c22e89370356100c2b681c30882207442d80f105d221dc28b8814838734dc321895300ea32620b4c90508761104435842d10ee1ae433f8b89027a02143918b2316e2215c2e085d30d2a22dc42f8659097a1b2449f845d18aa03346358583046a100c4948c990e561abc11682fe82872a640868039199e23ec29587ef12021a9c3ca86a308c6118402f8111155e2ed447c8d5b192223fc61e849502562dc465280a30cf2099c02c89050876110443b8b890976021439188150cb22c8c45b86c9019a06e462a8c6b188e1ccc62e86330d2a195c201830280b323bc4808903022a00544ac83390eb6217c0258058822323e447781e9155e34844818bb51ab6) (q (ReplayFast.packedGroup 6 0xcc1cb800711fa23d448088fb0d3e0ed448188530f2a0eac477859711ee09e43d286a310fa1fbc182802d016e24cc4798859095a032c06880cf08a208ac1fe862510de046c06081d308fa107c17688a7115614641fa86db07521fac08f86268067001c47e88fb12021a7c3ca83ab11de00cc45883890d4500ce00388fb11fa23d447b890312021a7c3ca83ab11de23e43f787db005b11fc43e80670dd5009635083d4803b19ac45784e709de00940c2400791f624c4478801d11ea23ec003871100e600b41148530805b23ec47a801d084a1e740038711114601cc47c80750d6200d4019802d121a23bc48087fd08c21a9c32488b10b4a01f46908d5b0f2e0d540f4802b17120d341d88c55155e333c2878bb5187a2a6424a89051a6e190c0fa83cf017e2c8c0dc8791040a1a542a789370d8e222c02c8015194a095c59a818700f61074623825d09be08d438e80f2806716440198749113101d600e88f5000e228c38888fb0f3a1094481866b11721204480890311f60e6c35384a0807323ec481866b0f92214c1a8805c800f2ed447c802d003a23d461e88fb153212542878901199e11cc38688ef155e07a401c83971ab61a9c3fd81db0fde09d44038c550096017403e8d21000e02bc4798b37021607d437a80510de634d45918ca5004e2dc43048b7b069e02fc29a87330356153c34a8c4700ea24dc44b84c90c6e09fc3228c9b0642181411a400791ea007401689010e1a11cc47788f911f600e41cb86a703b609d4403807d00ba012c3f7838f072607a448286430522001c1ba881b04d609bc13482b505ce21ec0b2859f071a01340e88027087a03c43dc400791ea0074480870d11f223ec0168039072e1a9c13a805d120a0e0c321847311de076c403807d0f4e1e8c02587fb18aa1fbc2a38d5b071e0e4c0f48ccf0a1e2ed43ce8425187a2a6464784d1194a0294647802d1a4223d400e870d11f61a9c02e85471ab62abc2878425187a2a6424a8b230372182430e8267000e0d2c05c8941098e18cc20d84030afa18dc34a8645126e027205ccc3d153212540dc86090c3a099c38688fb0f3a10942688c8f0d4e0174482829111de07d43218d210a8e356c287860d017222a406388ef003219dc22b80ed0afe186c31585c2818f18cc20186370c8a21843bb871d092e24dc34a8b710e6502e6386879d084a1344306858f0986121c203876b056a197c2bf84f905de05fc2708520800f323c48282911a42143c61e88fb0dfe24b417683710d2a163c22e89370ed6100c00388d4814b00ac05283a5097a0f4c427870709c5029605f8b891a4231545da849509d2099c2a784030c6e191443087770e3a125c49b8695096a2dc4051409d8cda218203ec8fb0f3a109442988b90d7e085444a82f70e8e1d240fa827b01a616e202ec8fb0f3a240c457866b10a61afc10a848102b500e623988ef0fde22c2016c8f711ea00b447d801d006a1e5a016c8fb1262240447d801d0f3a00b435386a2805b23c400e890111f623d447b802d00721c3447c83970712116c477871511e6118423186cf0a8e1dc40f587fb013a23ec47a88f712061e9c3d188f9072e116c47781370396075c1c48ccf0d9e07c40f58b71038a073c18e870d0a1e1c544798aaf08c2118c5da82971a421e7421287bd194a08ec02e862f00fa08a41ee81e5031e20441b280de80fb2e1c54c849511ea23dc28884e9187a099c4368609122e1a5422e8c55126e2dec2f887e50c6e19141e78d370c96311c62e8b3511e623ec2e88b230ba60dac03e893f06fa132412f871d046a1ddc64d82f8813b24143da886b088207940ef82c280bb240c47b813f0cca197c0bf81e509fe0ff405285e103fe1834177884f10ce057a01fc137063a00fc18b4039920223ec00e879d0d4e00e423286a2807323ec00e803912021a9c3ce86a28073007448088fb0d4e09d46678b871532125447a88f70a2213a461e8bb504ce151c6ad802d1a420e2422d8463155e23c428787fb03b6315402587a30f4e017421d8b230372182448b869508ba24dc0578039126e23bc5da88f900a207b4095802716e22dec2f887e5188e317419c88ef00a224dc6908d37194a18dc3228861068a1ddc647871d002a1324305850a80732cd41a780390be2311c3f28c5d194a18dc32288610eee02e438e405d91de23e447b88f30e5a01440f6845100fe009c04e88f3025607b4028890305220ce4213858b02a2053402e409d920a234c22083dd013a243a05cc4c900fb195c048807c815f08a40ef844a813b10b42f0407d95320f2c32b80190ad500e654c886d0aaa16f45628ac3111e131405c402d91ee240447d801d0f3a23d435386a311f619ac3ce86a711e2214c2c686bf02ce0fd445784250712119422d8461090611e44778215024e03ec2f484ef024a177200ec8fb003a240401680390b4a2434477807d0712119445888f080fb24043ca86a70d4500e60168901003a23fc47d809d0072240c26a826904d601f42328113101e23e203ec9010f2a1a9c3514039813a00b448088fb11e2007401c88f9026e044c3ca86a30d4e23ea01cc8ff003a00b404e807d11f623d4107890505b2240423286130f2a15143ef85a308321c9c01c8415082e123c36185290d821d643ab874b053616dc338818506c621ac27d8742813b01f447d8901003a) (ReplayFast.packedGroup 6 0xec480823911f6214c074403b81e620d416182bf079200ec05280f081e7065447b8905105223bc480887d11f61e5414b819b033a08e4079844108c61a8a079c19511ee1ed40ef89050a0a0afc1e4803b014a066c0ce88fb02ba02ac0c5804d02fe1e141b781fd0a910036006890081e307ac477815d01560134418802f0e7a071c08181d702b2009c1d182870851029613482a8801b240c47a8007018606540ce88f711f621f400680a505460abc482818b0bb20a9a052c0c3000e06540cd819d0472240c00680a511ea23dc43e88fb11fe214c074c8fb0f2a11fc074818b009a02b43c285fc81d30bc40ae8001044203a415340a591ea23dc43e8007063223ec47784390c720f6c2fd86a70f9e11fc1fd804f895a0d1a006c8f5000e030c0ca88f710fa240c09b819b033a08e447d88f30662214c00682ab05460ab4157890500fa062c02785d911a605fc068831111de07b40558831025a053c228883902e5003647f80c3194a324461e8a99092a001c5b8867911ea065405186150baa23cc59b86f3049a1174201895f0336067411c813711f6240c19888530dea1e5468f88f70a222e1c1f681f30c6a03c441180f703da0144117812d0c6e05ec0aa8151164620c40d882f102ba311c494820d0e3a060c13281a1111e003429588fa801b2abc209825d193232b414a800d0b8e03ac3df86f90149003668f8903120a34dc006813b199e04fc32787530d7a17e2078c8ef0a5623ea075c38908ca1142074c13f02cd036e333875d0c7d034647b88f5000e0c6447d845b04fa10e42fa40c391f6241c480872501a2030c47840d18fce23e2061c00701a2240406188fb11fe23d418c80e9037e0e441ca84b301b503a606880070322064c11c890101860c6406984b31209036e483890d11de24043ca83b10322064c11c895b0e4a0c64482856306520a3c353807911ca16cc38786a504aa060c06d80e9004e03ac02682e906661cfa069c31d051e1ef2068c8f511ee23ec48086a7019b2404483872511ca1dd2061c8f5000e240c18c80788183256c3c0873e817f1f2447540bb953223bc55684bf09d5022e59b88f311de12fc251406d8dea1bba015cc9100d9006e54c8cad0035001e47d8931000d00165c48a99164606e45bd8b9111ee23c44978005019a095c04581b48037224c2bc887509ba006a003c8f5120223ec3ca802b11fa1a7c0038259120d02e636483c4805700ac003890712021c9447d87950d4e15d2015c8f101a623e4480846108c6001c4838725018223ec05c8163120a02ec18e8563051e00aa05dc0c1120211842318007120e1c9422d8163120a0f3c69b8aaf01e22ed461e88fb153212546ad86a7042e037c0ee8b230ef22e2425d85e70372348442788c311761e44102844f0d2a106c12b845d1722001462384db112e02ec66782e318aa031a015c45b11de241c23084630e4a058c48286a70b661e541d881e90712037c0ee8313017e03442f3825508be0cf401581828177179c3ca8907084a146c06180ba81e3034c003890111f623c4076c907089218842c488ee81a7001c48088f701a623ea06fc90703ba1dd2069c90710fa1c940f3807303b9034648388ff0f36197c28d40cf920e20ec1c240c7994a031a065c90712a214e429f83ac818f3244623892918ba1abc20084d88187197c3a687448183001c48389030f92001c48088fb120602fe4838725114212c403986a50b5216b4473844d0e5e1d5442f40b991f20e2422d88e2816f107c25b86e680bf06a42d7868b127e180412e8d531932017c09d40a58d2e061204ec5011201026e082886281030944482406d8d5e01b203ec90511a623ec33388ad02ce140c204403388fe00ca02ec70d00b901d60eb81b28067214c084853f0f55001e47d800711fa00cc48087950d3e096202cc8f7086617941bd403391f6001c47e83ef11e200cc47c800711fa23ec02c83970d4224043d2885f0e1a1ca444f405991ea001c47e803300b223e447d8d5b0d42240466783bf11de2abc3fd8305105e1e9447f87290e4602dc1ba817f194a01d443981df09821b543d980dd120a02041e7812280eb23ec003803311fa1fec6528c91199e356c47a80591a422ed42798c53153212544798b370dea1bcc5b8860916f61ccc29a86950c6613dc201807511f61fbc00388fd0d420efc47788f308a223e40f6812b00662404182882f0ff623fc3d280b7194a0dd43948aaf199e356c47a805905220f3c40d80dd02460b5c15c8681029a05b203ac9051a6a09fc5918c99069e1ec202cc8f911f601641cb86a100ea0ef44808729051901d61eb88fa80b323ec01286a110a6241448083bf0f2a23bc1eb87a50d461fbc182882f016e2564391889510b224cc47b809b11e6139c13c84510c4a133408d87f308fa0fd2019c8f1000e23f447d89010d3e1e541d58aaf11de240c2cb8ccf1a3e2ed447c84f318a623d454c849500660e5c6ad802510a6241469b805903d201d464887a50d461fbc182882f016e1c8c499889510b212b404d812f11e62cdc02284e70d2208ac59181f706ae1bd4316886f069e18243128b710b7a030439985350356229c45586950c660ee4339844f080632643578309045a19141dd87770f8501d647d890310a6240434f87950cd609d40dd860f042a030c370822a808b04ac022405991f2))) (q (ReplayFast.packedGroup 6 0x2abc02f803b0c6e01cc3228c99195a06c444989290e2e0ac2009c8f9014a2ed447a8007032a2a6424a8b710146185434a8c91187a19e4133845d080600ac65288ff001a356c01888fb0042333c48183cf05220dd469086a70f2a004c61e828507ee24a40d8401380260fdc49481b08077240c14883750336067401d82de80e723d4003819511ee14445c38b71187a23ec09a804d0362007c0cc405f850a004a00fcb23153213ac2e9888f003d013e481829106ea02b4055803b85e2150c10980e8802723ec43a844500260f4c019402f92060a441ba819d11f600ec16f887b009a00bc3c280339206216c24e84670eca0ad2010cccf12060f3c14888ff06ea348400688fb0d4e1e54003819511ee356c64888f5063230f410b8725117e00d4150885f0362315425d881d11361e9c3d18c47125231744278455122617843158809033e34dc010403191ea001c47c80a5032a23dc43e802b19222ed461e8a99092a2dc433c82670146185434a845d080600346ad88ff063223ec31a802d006631540d88c47125231743578ccf009e347c018819f09f2178c3c9863b0c5622ac45387ed08ae189c32b85810c2e251a018c375187a2a6424a800716e219e413388f5032a028c30a869508ba100c47b81b112521abc47d88530d4e1e545c3819b063200c40c583cd08c614fc10c82f1028a061442a80588063333c47a847f164623ec0168c550c6a21f435387950a222a64153803110b210fc0b5823107a62abc22284eb0be6251a027cc3d188e31744948d37120a329447d86ab0c8a35246a5876112860bec32a404191ea001c0ca88f710fa23ec3538795187a2a6424a8b710cf2099c05186150d2a11742018511170e23bc1b6830b012618e422d84490f5217c462a819f095e1aa462389290082111424d8c5d0d5e2c8c32b80bb193224fc11682350b920a5414e803109260ac2018c47f009d00ae4788ccf11fe23e400380a5033603b44808bb511ea065454c849516e2028c30a8695187a32444798b370de616ac4948c470cf2099c22e840311ee14445c3800d1ab623ec37a802b0062348403489051a6a01cc02f8aaf194a058416d893f0b5e13742bc851f098e102c1fb405f9202116c47d800711ea23fc00680a501da23e40cd89010062356c6488bb5187a2a6424a8b710cf2099c0ca80a30c2a1a5422e840311e62cdc37985ab125200ac034890500e623dc4698d35199e1abc69086450dea04ac0f68c470a222e1c18c827d013e192c59186d3069e017a039c8f9032a23dc46988f3025621f4353805103da0c641af821708921c9401a846900e6217c2d9842d08a21e9c3d180d5004e17843d6807f121e14242eb87c102fe0cec08b8121036e05d2034cd2111f223cc0958ccf0f2a01440f685ff008a07ec1e7822f00fa1a9c47988f908921c94234806880fb32941fb8d3705a60fcc1348729015608c4034c06908a100c601588f30dea23e40958ccf11f623fc00380a501da240402881ed19222ed461e8a99092a2dc433c826711ea065405186150d2a11742018b370de616ac4948c4711ee14445c3800d1ab60c64429863504c203344828d350f7e01f401888fb001a214c47c8007014a03b4480819511ee23d406689050f7e01f469a802b04c218d447986f5199e1a9c3ca8c91176a30f454c849516e219e413380a30c2a1a5422e8403166e1bcc2d58929188e14445c38d5b06320e2434b860d194a036c31680f28063114439e81d7194a03dc01880f281ef23dc001860d01b503ce38e868f195a2c8c64c834f0e01036e47b890511a623cc09581ed01ee05dc19d816f022e175c21982f4819b00ac13088f511fe23e400380a501da2404006819511ee18d41ba88f30dea04ac667805103da32445da8c3d153212545b8867904ce028c30a869508ba100c59b86f30b5624a43578c470a222e1c6ad85ff008a0ce4213822f02f6329438e8777053a033447d88530d4e1e5447b84390f5208c4394885501b60342066caaf16460d3c2d7893f04ba3264656868f112634dc13b85c70da60f7c0d4865110a100ae47986f5199e003447d88f9000e02944808c91176a30f454c849516e219e413388f5032a028c30a869508ba100c59b86f30b5624a462388f70a222e1c6ad89031a3e18d4015800d11f2001c052819519222ed461e8a99092a2dc433c826711ea028c30a869508ba100c4798b370de616ac49480ed1202240c68f8ccf0d5e191447b86350dea04ac6238511170e356c2ff8045045e2c8c1a785af127e097464c822d0eee0332015c02b05b624fc2d7834f164503b6477852b11f5036e06d88fa819b32946568893018f1fa415840a5976a00346ad88f511f6241c05280cd16e203b448080bf1a42188448283cf000b324461e8a99092a19e413380a3164606e4399869508ba100c47a86211a6e23ec4838449155e333c17180c318aa001406340ed91f6241c4778449120103a616382b4819b23c406688fb11ea03b448040cd91ea23ec47b80c392021a9c066409f9a92352c04f888880c7018c656409f8602027a052c8f51206001c18c8078801b003447c893111f5003600688f0807709a43c3400d8186001c0cd819d0472065447b895f11fe23d418c88fb026e003414b831d01a61ab40c48317120a23cc19d832f0a0a20a43da88ef120221f435383ff03be) (q (ReplayFast.packedGroup 6 0xa2414387890135007e54c8005176a2e1c47a88f70a22011c26388f9000e1ebc5b888fb0f3a10940318aaf187a00340188c4700aa0c6402884950146185434a84db09d2099c22e889707a61bf469080130336257c462850f120a34dc1e7802f1ab601a447c88f5000a23dc00980070f5e257c462819b120a00bc6ad83cf1a6e2ed454c849516e2028c30a869511f61e74212804700c62abc0188c3d188e136c5c3851109d2099c22e889707a61bf469088ef0a1e0c6400a8ca5199e01741fb84df127e007a034cc8f0e3618f464c83f904ca192c36981a90d1618046a9813b052a32946564055987a23ec16d893f09d62c8a028c6a710fa01a43f188b30fc20dfc29f8218808f2404002870d11ea23dc43e800d11f2109447d879d000e0c643d7805111a608a402c807d11ea23dc43e800d11f600140288229000e23e43d786a70e1a1e7403f8007063223d400688f700a2234c02c8005061a23ec114850f11f232945da8a99092a1ebc5b880a30c2a1a54353801300ea2abc0188c3d188e136c5c3851109d2099c22e88970c6e23bc0238d210336257c462870d10fa00bc01d80151ab6062c039801f0082132449f8ccf05ee126c322851500aa09c203fc07f0fae11041bf87fe80ff0c6447b88d300b221ac282887d017a0afc04085cf030a0dec02087570ab901f635a804108c61ffa028c0050a1e001c47a88f9001a32945da8a99092a23dc3d78b710146185434a88fb0f3a1a9c0098031187a311c26d8b870a2213a4133845d112e0c640238d210336257c462870d084a241469b83cf005e356c0288905176a23d454c849511f2001c00288f70f5e2dc405186150d2a23ec353801300ea2abc0188c3d188e136c5c3851109d2099c22e889711de329418c8047118a143c00a801f127e137c02e88f912be066c482802f1ab60f3c69b8d21199e0fda028cc8f0af61c6c02888f710fa109445188cb0b1e22cc140874b06f5014666783f6803f174c0958051003d01d6353847480d3228c465884c80c7116c35b403987d6093a018c007036100be11c80d2805700c4483400d91f2001447a8007063223cc0068195120e228c388851d067a231c48280c103ea0ce408a821f11de176c0c68293007100360068d5b176a30f454c849511e62cdc37986090c3a099c37a88f9000a23d4003831911f623dc5c389170a221a5422e802f0b56257c6238b7109b6225c4808ccf0d4e20640238aaf00ba00ac591834f0b5e24fc12e84df194a3484287863d0c8a241454c88cd0e3a35246a58263105a20ac1a4402b91f6001c18c88f5000a003447b802f00ba23cc40c88ef11f2240401586a7008e34842878ccf176a2a6424a8b370de6182448b86950b5630f462384db0c3a099c22e889716e2066c4af8511170e356c37a8b23069e16bc49f825d09be18f40348645191e32641fc87770562224c6528cac80bb240445180351049011e21288fb0f3a22bc34286bf110d00c648083850d4e1b5a017c8f5000a1ebc47b402b91ea23dc00280131201003600288f5000e23e400681950632033c480400d91ee23cc19888f90256001447a8007063200340ce819b047200ac47a800511ee004c480402b863a0c5a009c8fb0d4e21f402e400d920e228c0f1400591ea004c0038005038200ac18c853b08562402002c013000e23e44af800d11ea0c6403c890311f600ac0178905079e34845da8d5b16e22404295800511dd00be48387d3019500ae47d89310026001c18c88f912be06f4015802f07a224142598900805f004c00388f912be23d447d80c311ed00ae009800711f2257c48388fb121a23ba009c013126223ea009c8f1120200ac6488bb5187a2a6424a88f9000e02945b8867904ce23d40ca80a30c2a1a5422e840311ee00346ad831911f621f465280311206348400989051a6a1ed4469896500b200bc0448889199e01040338c550c3e21b42d5402f800e0c6447a88f9014a065401588f700262414469805911f6003443e87b512ca077c282886b11fe32446ad8bb50062240c1ba8ca50d4e30f454c849516e219e413380a30c2a1a5422e8403033a126c667802f0316118c10c82df053e061410989388083077c220893d02fd00be4828441016a06c462a8c47125231742a9402188c60862009c0a511fe32440068d5b11f22ed401580410062240c1ba8ca511ea001c0ca88f711f61a9c3ca8c3d153212545b8867904ce028c30a869508ba100c2888b870336067418c8015199e008400981a3033e1cdc2f1888b03d618e455781390b5624a402388d3009e00ec08c802f026a0134039807f03b23264125823d195a08b462a801f18d21ddc49f87dc805f23fc648800d1ab623e45da80a5005601040188d2111f6001c47a8ccf187a2a6424a8b710cf2099c0ca80a30c2a1a5422e84030d5e19140ce819b194a00840278699155e23dc35387950a222e1c0178285111e1c743bb82b1164606c444984eb188e018a023c1eb12060f3c14883751a4223e40ca88f7063234dc48586ab07ee315465c828511a208bc0178047048e09141248405094e03bc1bd833d10aa08cc172826d00ea0ba2009c8f9014a2ed447a8007032a2a6424a8b710146185434a8c91187a19e4133845d080600ac65288ff001a356c020803111f600846678903052200541ba8d210d4e1e540098d370d32) (ReplayFast.packedGroup 6 0xf3c325813b194a2082001c00511fa23ec34388fb000a23f400e834300063484350801709e6314c5da8c3d1532125447c800700262dc433c82670c6623d40ca80a30c2a1a5449b86c712be23fc648837509ee1abc4808ccf05c61e540a98645120a34dc0d883cf0522017c32583b9194a3264656871d052a253a00ec00511fa23ec343808f02d6021c22288f50006005c47d800511fa13cc6298bb5187a2a6424a88f9000e004c5b8867904ce18cc0ca80a30c2a1a5447b895f0632324400e8d5b00462404667802500b2234c0d882d4804b2ed447c8195092a2dc405186150d2a13dc69088fd11f61a842798c53187a19e41338633126e1b1c47b8511170e257c18c88f3166e1bd437985ab07720b5464c886902a60cdc3b7804709521532011c00505c623f200ec8fb000a23f42798c53176a30f454c849511f2001c0098b710cf2099c31988f5032a028c30a8695126e1b1c64884f70d5e23dc21985e5010e3484288895f06320b8c4808ccf0c8a007429588fa803b23bc557801d036201641dc88d31932241469b822d194a0f3c325877705f1007647c8195170e23dc5b8895f176a23f418c849511e62cdc37a86f30b560ee464c822d0eee07b426e85af127e0eec3958d290fa20de432685690b9a234c434876f0bae014c2b2850902ee0cac2058d35040d000e00388f90026065447b800511fa23d418c88fb10a623c4001866b065a183c4578425010e023c2f2801d0b89000e00288fd0052001c47a80050026005c0018bb511f2065454c849516e2028c30a8695192213dc47d83d706ea098447e84f318a630f433c82670c6624dc36388f70a222e1c0cd895f0632021c04785e5086600cc222816b0c4a2c8c0d883b9193208b401188f5000e0c6447c8013032a23dc0198625000a23ec47e86a1004a24043ca802d11e603ac3514025807e2402011cd5b004a2404667879510fa00b401188f3127e114407583bb015610342e4800110aa1a3c2eb8d3710d20ebc04c876e804b356c0028bb511ea001c47c8013032a2a6424a8b710146185434a84f711f623dc0d883b9193208b459188fd09e6314c61e867904ce18cc49b86c70d5e14445c3895f155a0c2c32888f3166e172437a8435052a069414e8027004a34da014c0d91201000e47d83d706ea23e40ca88f711fa0c641ac836106be232c001802f00b21eda001c8fb042e214c47e86a10686212449a863f0ed225f43cc80290fe21fd446782730e16051c36e81d3000615c424e874f11e60fc441f891c80472a6401c8022808f08b43bb86af04ca172439580c6805f23dc46580330db218940f583570712240439288d8802f240c00388f90026065447b800511fa23d418c88fb0d42214c00b88af094a0cb407c84890845005e4788901002e356c01788fb000a23f42798c53176a30f454c849511f2001c0098b710cf2099c31988f5032a028c30a8695126e1b1c4818c9109ee1abc3508d1f11ee14445c3895f0f2a00b42cb8445164606c401183b9199e24fc64c8645077608b42e4872b0eee031a00bc017120100ce20f880c802f23ec00288fd09e6314c5da8c3d1532125447c800700262dc433c82670c6623d40ca80a30c2a1a5449b86c712060f5c64884f70d5e347c0d883b9193208b41328b23005e214c35088f70a222e1c0cd895f06321e543d280d9005a00cc2cb8279034210cc47980230c4a111449f83bb0b920a5401f80eb08a210340558ccf055a1cac69487d1082214f42b4846f002e0cac022818300e2086c69b88d3066a014c284403f91ea001c18c800511fa23e4009819511ee00cc311861b11f600b447980d90866023c35087950b2e21f43d288ef08b60e6405b83a100ae014c1f386f710ca12b437582f3074e1d3419580d0806723ec42986a10f2a036413c8380805f001417188fc80571cdc16e88fc804f0ac438982610ff1008e4798b3700d9008648087950761007e47b862b066d004e00288fd05c6241a006c8fd10e61a843d280670046118411b81dd0dd219ec05c8734800b23c447d893111f2001c006800511ea065447d8319005500364808bb5187a2e1c54c849511ea23dc28884e904ce23e400380050f5e2dc405186150d2a11740cd895f118a23ec02383d3098e2504287800d084a1e7418c806310fa1bf400986a711de2abc6908031188e136c44b805100aa007c26482290c7a077c591866f09d624fc010817f0882009c6478c9907f20994019800511ea23e400388f70f5e23ec00680470d4e21f400f822903be0084009819b12be231401780ae80670e9c62a82350b92333c1318d5b047200fc019813f071202c2019c8f911ea001421288fb0f3a04dc01f8357027e18943174027800e001447a88f70f5e21f400f88fb001a011c353822903be008422088f902fe07e40828511176a131c3ce842500c62abc5c38b7115322c8c275893f11de19bc28784950146185434a8031187a311c26d84e904ce117444b894100aa132431e886b11a6141418c805107a61bf469080130336257c4628375004e1a7434083c918aa08d464d83f904ca333c6528cad04c6356c09b8239052e0c740c48317093e1ab419780f10e05009e1ba800d03be23bc47c80070336257c47d83d3000623d400284250f3a0a44019803b009e062c09a804d0f0605fc220873d06ae009c05981f903ae)))) (q (q (ReplayFast.packedGroup 6 0xaea005c8fb120224140058907002e065440d826b04d2242c478866303d223bc3d4801c8017005c48283cf009223cc69b8bb5187a23ec667890111ee2e1c288800b04ce004447e8c5309e601b43198c91002a21cc591879f0056197448b8695126e006402488f7002223ec47e8901005a23ca00ccd2100521d8c4978b710dc5005648383971202004447e87a511f61a7c47b8017120a0124479890b0ae221cc00a88fb1202004447e804911e600b447b4015802a23c41e381d500460c640e386750db2103c1824015920e0e5c148837502960524183804f05e20a6401e80dc802323ec48080110f520072008c049176a23dc2888b87155e1864008892f16e21b8a008c049166a2abc5918593187a2ed447b8511170e002c133803f0c32245c34a845d00ea241469b8017079e32940388d2111f6333c0088763117a31540368c911252009c322864b006606bc345803902761ddc38e8b71019100465da8049166a2abc01f8619122e1a5461e876d1646164c47b8511170e002c133845d00ea24144838d37002e0f3c65280711a4223c400a88f3199e00bc0088941012218b42b580250c8a192c01981af0d1600e409d87770e3a00645b885ae80eb01c447b804911e623ec48088eb08fe1f2c0344071802e2414483890b11e2019e1cb80d30d1a03fa00bc907009223cc48088fb1206005c038839700ce065448085bf0a7214fc34d8859014201ce238883d11dd01c6435820880cf005c481890711f624041cb806311e1005e481890711f6240402488f3120a242c00b88fd0d3e01c403388eb0e421f2c478854103be07541ab85510dc901c647d801711fa240402488f3120600b447b406d92021e9434f878f0e1a15da00bc04911e6241448188fb1202005c03388eb0f961f340344017809223cc48188fb120223dc00b88eb08fe1f2c034401791ee01b402488f3002e240a036c8ef120e23dc02488f31216240c47d847f11e200dc323800100d324041bf801280cf241c151878a80c7214c0ea87bf0b2a23dc02488f310d61efc28288290bb2234c47780a1039601740e38319014d008e02488f303aa04dc07f81c7033d006642e80190045017e1db859280a3014430c405d8a8206b202bc75f01ca0dca02ac82911de23dc46985050866016446f86ca80572cd447986190a9600ac557401f91fa1a7c3d2801e80a30274557404f920e0a5c0a58149062a0bc41548566803f016447e88f70a0a21e4340831f0f1a0f14413801f0751013648080a108e2144c4774047843e1c7a022c65d0e0900fe01f865c808317bc210403b91fa1e940e4402f90ba00bc01486451922192c2878040806304ec3d080310072134a00cc01901221f52014c85d0b0e00a4116803a805332940144017802e240201dc6450eee00ea020c71d00661ddc02081ae807704ec3d0803b00720602020c13b00721a2a01fc6190c521b7a01dcd530c0d00e66a9895c8067356c36940319ab6180a017c6c70c8100a62d38640804f100c32040258b4e18da011c3e30b3100760738900803711b4480400990e2002200bc47f10fa1aec48087a90c72116c21c86a30d120f942458200802724043ca88ec800f241c451859d03c500163a48ca512a9000e47d893111e2001447e88fb0006001c47c8013032a23dc47a8319002e006c4698119086e24040338041010a22da00dc007063223d400288f90026065447b8003002e067c0118d21120618e455788fd0616007447d8c3d18a62ed454c849516e2028c30a8695126e333c0188c470772132400d819511ee240447e87a5033e13e42f1831909560e74182401b966a1a1c69b8003011a022444481a311f6001447e84f318a62ed461e8a99092a23e4003801316e219e4133863311ea065405186150d2a24dc3638b8712be32443578c99194a1914116801b0c961ddc694871306f22532011c62b0c7613e447e887311f61a842f1879310a622ac45383a90e7618fc2ad87eb0c4d005e00e800511fa23ec35088f5000e23e4009819511ee000c2f1808912be0c6447989010f2a21f400b868109fa234c434869301fa1dbc01281eb11de014c481802911fe0dd401188f9032a23dc27e88f30256066c0ce895f0632109c166803b009e062c398844102a2238447c804f074605343984023861e089c1558441056a062c1e683c305bd005e667801d000a23f447d801711ea001c47c8013032a23dc480800511fa1e9447d8795199e007435080030bc60c643c980271a3e1fcc1fa8573090611f408d40178d0e23cc482800511f623f42798c53176a30f454c849511f2001c0098b710cf2099c319895f166e1bcc2d588f5032a028c30a869505aa356c1958003011a022448188891a4234dc49b83b9188e132409586c711ee14445c388ff192200543578c990c8a3294116864b195a1ddc09d80171aa60a142b4858b00461732014c9010d42109446d86b304521dfc408837e804f34dc0018761187a00146298bb511ea001c47c8013032a2a6424a8b710146185434a893711e62cdc37985ab0772311c26488fb063223dc1ec8c91193208b447e84f30cf2099c31986c70d5e1ddc14e864b120a02242888b8712be04ec6a985691a9e34f4694872b0776329449f8cad011601140384025903e21a43df878c80471df44a2401d800a0b8c47e4003800623c200bc9051a6e) (q (ReplayFast.packedGroup 5 0x447f806d11fa2404386878f0012002e481890111f623fc3c786a70df6031404a86fc8013240403386a70099000647d800112021a9c2a2400192020034310800d1202002c39288fb009223cc00489510d4e1f4c29c88f10976004400088ef122a0d9c36680768023002447d804911e600640054009801623ec4808397001223c432984e508e2211c47740098016003448088fb11ee16743a08903118e1c9402488f30fa6235c00488f1113a004400f400d976a002c47d8015001a0054478804911f6002c48288f30036243400e400d921a012447d8c3d001634dc482890111e602fc48183cf00462cd439286a700a201141338d21199e2abc3148021042e003400988e510be11ec62a806103ce12ec35287a30f4e1e44591884f11761d643a486950b260c6c1688ca51976117449b807b0ec6009432280310eee00142b6885d19220104334402392021c9435388f711ca1dd200ec901017e240c1ba829103aa1a9c47780a103d201bc007866307260e3c10982b501ea00342d9859e8037012447988fb0016005400cc90111ee0024465859d0d4e1c9410b80350026121442f847b097622643d1884f0932178431585c307fa15642ab8522802f043c2f54015802a002c48688fa802b23c409b81d5002a2414480800b0e4a23ec47780a103d2194c1c6839507220c640c9819100b6005c353801911de07a40508905008e0b8407a85b30b3d006601088fc802f005447788f103aa07a409b80a1071a0c6427280791205005600a800b11ee167402488f31196016448289010e4a23ec4788019108e1ea400d847108d6005c06f401991ee240402488f3001623ec35387251196167402c88ef0142005c4728774802f0124479839700ce008c22988fc802b23dc00589010c6a240a005c8fb126200540058017120e23ec480804911e61a9c4788019000223bc3d4801c8003075405081e900de0d5c3318541000214943eb80688033241c0ca8375072e0a5c27288c10ca623bc23887a91109005600588f711a6241c47d8901009223cc353886b0032002c02488f311f6240447b8907002e23c4008843b009223cc47d89010016241c00b88f10022075441488ef014223dc1ba8014803323f40a987a5099e23c400c8027086e166c1bd402791fa1e9401d839f10d61a9c1f484410e460ddc35c4019809223cc41488ef014223dc1cb8083004601541f040158522240443582090d4e234c282887d0026118c22584410a720174121867f027e229440b401183aa0124479886b105223bc05088f711a614141ba839700ce00dc041831d01fe008c03187b50c8e07ac18c819d00ba084c11f85df0086) (ReplayFast.packedGroup 4 0x2c02588ef00c20a3c07181e9002e0da41914005817e1a9c35888e9001634840288061079e04f433486950c6624dc24b86c50c8a00c43bb800511ca179a004c90511f6000447f806d11fa2404386878f0092003c008890511f6000447f806d11fa2404386878f11e2002400540118c921ac4474800b009623bc14880110706018432180e303d217ac0c188f111620d74032813f0422248c0358662802323ec00c88f2801f241447d800111fe01b447e89010e1a2ed43c7804911e623c40ea800d0d4e076c00580a906ce012c3d3829111de00441c1806101c607a40078643002e12740c183570676259c1018541022e2114427885700ca04fc10881310cc611dc28680d700a6116408f856e802301244798901000223ec47f870d0df6002c0098d21187a2cd43538051008a099c32e8905079e34dc2878c8f199e23dc5c389170a221a5422e8b2300be004439b852f125e24a436286450c9600cc0d7868b007204ec3bb8ca50e39004659a88ff1646017c480870d0d4e014402282670cba245c34a845d11ee14445c3878f0df6143c6478ccf002223fc479852f0ebe015c212847b05ee10cc3734011925e0042009c8fb0d4e23fc3c785f711d6214c17580951129004669b89290d8a19143258033035e1a2c01c813b0eee329438e400d91f6))) (q (ReplayFast.packedGroup 3 0x21043eb80688013240447d800111fe1e3c38680070d4e0d9c477804911e6001447881d5015208a443588f70a0a234c02e88410fae01a2003c397000223fc480870d11f6001c47884e500e6194a003c397000a23ec00088ff00da23f4480870d009223cc47b88290a0a234c47780a111e207540068137006e1d9c07f81c711be088c435843712021c340ed86fb07821d5c04b869c800b23ec00088ff00da315447e89010e1a143c5da8c8f187a333c02488f3120a34dc0048907000e228c47b80e102ae099c002800111fe002400388f7120e23c40ea813711f6000447f806d11fa241419488a312021c3435888e90ffa) (q (ReplayFast.packedGroup 1 0x600088fb12021a9c2a2400192020014310800511f6000447f89010e1a1e3c02488f3000e1a9c435822901520d9c47888ef03aa00240f483570a82) (ReplayFast.packedGroup 0 0x11ea000c00087d911f1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000800000000010002000000000000000044010000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000800000000010002000000000000000044010000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000800000000010002000000000000000044010000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 76, 86, 90, 157, 172, 215, 235, 250] 0x400080000800000000010002000000000000000044010000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
