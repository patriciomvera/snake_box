import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x118e2a26c)) (leaf 0x1722dc53837)) (.fork (leaf 0xc21742d81d) (leaf 0x1ba354668c5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x14fe9828c)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2b44680d) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x136e664ca)) (leaf 0x1c234466851)) (.fork (leaf 0xe21b435865) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x17e6f52a6)) (leaf 0x7506a)) (.fork (leaf 0x16e2bc53827) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x128649276)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xea19431825) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x14c868)) (leaf 0x1ea3545a875)) (.fork (leaf 0x17627c4d893) (leaf 0xf5de4258)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x141e7c4f6)) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfe1dc33837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc568a9) (leaf 0x10de14266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 29 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 45 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 38 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 58 7 (by decide))⟩,(filled h 52 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 34 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 41 5 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1398c2)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe15c2781f) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x15aeae292)) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1aa2d44a815) (leaf 0xee5d5254)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x13be70280)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0xd55a3246))) (.fork (.fork (.fork (leaf 0x10c151) (leaf 0x18ff1862e)) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc558a3) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x13065927a)) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21a433849) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x16fed829e)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x148689288)) (leaf 0x1e639c718a3)) (.fork (leaf 0x18622c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023f44087d)) (.fork (leaf 0x16e2d459833) (leaf 0x11361f26a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 48 6 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 39 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨⟨(bitC h 39 0 5 (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 36 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 54 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 43 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x138840)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x148860)) (leaf 0x1d239454869)) (.fork (leaf 0x16224446889) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1408d0)) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0xde14427847) (leaf 0x15687c)) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x12c651278)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1696cb29a)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12e82c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x145683286)) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021f42e83d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1b235c2c857)) (.fork (leaf 0x1822c457891) (leaf 0x110e1a268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 35 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 52 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 42 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x124e42274)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe61ac33863) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15eeb656a)) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x13ee76282)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ea1d432855) (leaf 0xd8daa248))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0x63e)) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x133e604be)) (leaf 0x1a23346588d)) (.fork (leaf 0xde1ac2582b) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x1776e72a2)) (leaf 0x5602c)) (.fork (leaf 0x16a2b452825) (leaf 0xffdf825e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x14c69128a)) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19226444809) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x115623444))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 33 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 40 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(finish h)⟩,(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 37 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 44 5 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x11ae2e26e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742d81d) (leaf 0x1d239c728e3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1478de)) (leaf 0x1d239c72869)) (.fork (leaf 0x14224447889) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x137e684ce)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x181efc2a8)) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x12a64d276)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1b432845) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x165ec4298)) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x142e7e4fa)) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622bc56831) (leaf 0x1348b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 30 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 38 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 59 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 34 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 51 7 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 41 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x122e3e272)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x15deb4294)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x12b8a6)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x13d673282)) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124818))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x2b9)) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x132e5e27c)) (leaf 0x1b232462889)) (.fork (leaf 0xf21a432829) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1736df2a0)) (leaf 0x7)) (.fork (leaf 0x16a2b4548a5) (leaf 0xfedf625e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x14968b514)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762d459833) (leaf 0x114621440))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 49 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 40 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(start h 4 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 37 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 55 6 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 43 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11ee36270)) (leaf 0x1722d454839)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x157ea8290)) (leaf 0x1da3946686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x13ae6e280)) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3584f) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x15787e)) (leaf 0x12222408809)) (.fork (leaf 0x15e2b45582b) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13d84a)) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a433865) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x16c6d129c)) (leaf 0x1161f7)) (.fork (leaf 0x1c22844f891) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x146685286)) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043c841) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c457831) (leaf 0x111e1c268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 31 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 47 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 39 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 53 6 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(inc h 42 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x126645274)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe619c31843) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x161ebc296)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b22644b889) (leaf 0xf3de0258)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x140e7a284)) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc2b837) (leaf 0x12589a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x134e624c2)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xcbd9031e))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x17aeee2a4)) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1308b0)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x14d69328a)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13623c45883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x11762726c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 33 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 50 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 41 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 37 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 44 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1378be)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x150e9a28c)) (leaf 0x1d239c728c9)) (.fork (leaf 0x15e27c4788b) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1376674cc)) (leaf 0x1a233448851)) (.fork (leaf 0xfa1b435865) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1548f8)) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a453889) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x12964b276)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1a432845) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1656c3298)) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4d897) (leaf 0x12d8aa)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x14267d4f8)) (leaf 0x1c23746a8cd)) (.fork (leaf 0xee19c2b837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1942a845)) (.fork (leaf 0x1622bc56891) (leaf 0x10e615428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 30 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 45 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 38 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 59 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 34 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 51 6 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 41 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x121e3c272)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x14a864)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4c897) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x141852)) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd5da4346))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0x2b5)) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762bc5582b) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x13165b27a)) (leaf 0x1b232463889)) (.fork (leaf 0x1d21c434865) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x150870)) (leaf 0x5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12f82e)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x148e8a512)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18624c41803) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da3345688d)) (.fork (leaf 0x1762d459893) (leaf 0x113e2043e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(start h 2 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 36 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 55 0 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 43 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x11de34270)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2d857) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x156ea6290)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a22c448889) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x13a66d280)) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1887092ac)) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc568ab) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x12d653278)) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14e86c)) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4c821) (leaf 0xfadee25c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x145e84286)) (leaf 0x1ce394718a3)) (.fork (leaf 0x2022043f841) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd219c32863)) (.fork (leaf 0x1e22c457891) (leaf 0x11161b268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 31 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 47 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 39 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 35 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 42 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x125643484)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14b8e6)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x12c828)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x142854)) (leaf 0x1c23646a859)) (.fork (leaf 0x102175) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1346614c0)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1528f4)) (leaf 0x5b036)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x14ce9228a)) (leaf 0x1ee3a473867)) (.fork (leaf 0x11e23445883) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1368bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 33 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 37 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 44 6 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x11be3026e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x153ea028e)) (leaf 0x1d239c54869)) (.fork (leaf 0x1a224447889) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1386694d0)) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b43582d) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x184f022aa)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x13c8c8)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x14d8ea)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x144e82286)) (leaf 0x1121df)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12689c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xba16c2a853)) (.fork (leaf 0x1e22c4578a9) (leaf 0x110619268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 30 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 46 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(prev h 38 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 60 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 42 4 (by decide))⟩,(bitC h 46 1 2 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13a844)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xd619431823) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x15e6b5568)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf0dda256)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13de744e6)) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1cc32855) (leaf 0xd7da8248))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x2bd)) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x13365f4bc)) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a432849) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x151872)) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xff5f725e)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x149e8c516)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19224444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62d459893) (leaf 0x114e22442))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 49 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 40 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(start h 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 37 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 56 0 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 43 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11fe38270)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1be17c2d84f) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1498e2)) (leaf 0x1de39c5786f)) (.fork (leaf 0x1aa2d44a893) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x13b66f280)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x18bf102ae)) (leaf 0x15222414809)) (.fork (leaf 0x1762b45588b) (leaf 0x132834))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x12f65727a)) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c32829) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x14f86e)) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844f821) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x144858)) (leaf 0x1e639471863)) (.fork (leaf 0x12622c41803) (leaf 0x12781e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13583a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 31 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 39 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 36 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13b846)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe61ac31823) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1626bd296)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22644a889) (leaf 0xf4de2258)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x14167b4f4)) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x13666527e)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1538f6)) (leaf 0x72064)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1025fd260)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x14685c)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x117e2826c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 50 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 41 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 38 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 58 1 (by decide))⟩,(filled h 49 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13783e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xba16c2a84d) (leaf 0x1da394668c5))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x15069928c)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15e27c4888f) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13766727e)) (leaf 0x1e234466851)) (.fork (leaf 0xe21b43582d) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x154878)) (leaf 0x79072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x102dfe3fa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x128e4a276)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea1b434865) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x14c8e8)) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x12d82a)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x14267d284)) (leaf 0x1111d9)) (.fork (leaf 0xfe1dc2b837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x1822c4578ad) (leaf 0x10de14426))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 30 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 45 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 38 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 59 0 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 34 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 41 6 (by decide))⟩,(bitC h 43 1 2 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x12163b272)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15b6af292)) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13e2644b893) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x13be704de)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd5da4246))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2b3)) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5588b) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x130e5a27a)) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a433829) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1706d929e)) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4528a3) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x148e8a288)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14624c41803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d4598a3) (leaf 0x113e2026a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 32 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 48 7 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 39 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(start h 1 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 36 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 54 7 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 43 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1388c0)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1488e0)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x139e6c280)) (leaf 0x1e635469853)) (.fork (leaf 0xfe1bc35867) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x1568fc)) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x12ce52278)) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1696cb594)) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822844f899) (leaf 0x12e8ac)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x145683504)) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x20238440861)) (.fork (leaf 0x1822c457831) (leaf 0x110e1a432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 39 3 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 35 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 52 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 42 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x125643274)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xd619c31843) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14b866)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x115197) (leaf 0xf25dd256)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x13f677282)) (leaf 0x1c23646a899)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee19c1b827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x13466127c)) (leaf 0x1a23346288d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x152874)) (leaf 0x5a034)) (.fork (leaf 0x1ca2d452825) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x14c691520)) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1922a444809) (leaf 0x128820))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x13683c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 33 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 40 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 37 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 44 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x11b62f26e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ee3cc738e3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x15369f28e)) (leaf 0x1d239c64869)) (.fork (leaf 0x16224447889) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x13866927e)) (leaf 0x1ae35469893)) (.fork (leaf 0x1da1b435865) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15587a)) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x103e003fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x13c848)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x165ec4586)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xf85e925a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1438d6)) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x1021e43a869) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c4578a9) (leaf 0x10fe18268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 30 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 46 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 38 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 60 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 51 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x12363f272)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xd619431843) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x15e6b5294)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf05d9256)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x13de74282)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124898))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2bb)) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13365f27c)) (leaf 0x1d232462889)) (.fork (leaf 0x1d21e434865) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x173ee02a0)) (leaf 0x87)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x149e8c288)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15224444809) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62d4598a3) (leaf 0x114e2226a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 32 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 49 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 40 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(start h 5 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 37 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 55 7 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 43 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x11f637270)) (leaf 0x1722d44c839)) (.fork (leaf 0xbe16c2781f) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x149862)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2644a893) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x13ae6e4da)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x1578fe)) (leaf 0x1322240c809)) (.fork (leaf 0x1762b4558a3) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x13d8ca)) (leaf 0x1ca354648c5)) (.fork (leaf 0xd219c32849) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x16ced229c)) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c48821) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x146685508)) (leaf 0x1e6394718a3)) (.fork (leaf 0x20220438841) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde1ac33863)) (.fork (leaf 0x1622b448831) (leaf 0x111e1c436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 31 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 39 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(inc h 53 7 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(prev h 42 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x126e46274)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac31843) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x161ebc576)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644a889) (leaf 0xf45e1258)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x14167b284)) (leaf 0x1f23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x13f8ce)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x153876)) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x101dfc260)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x14d693524)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x11762744c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 33 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 50 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 41 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 58 0 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 44 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x11a62d26e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x14785e)) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e27c4780f) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x137e6827e)) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1816fb2a8)) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x1035ff3fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x129e4c276)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d436865) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1656c3584)) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13e26c4b88f) (leaf 0xf75e725a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x142e7e284)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee19c2b847)) (.fork (leaf 0x1e22c4578ad) (leaf 0x134838))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 30 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 38 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 59 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 34 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 51 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 41 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x12263d272)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xd619c32863) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x14a8e4)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12b826)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1418d2)) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd65a5348))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2b7)) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b45282d) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13e84c)) (leaf 0x1d232463889)) (.fork (leaf 0xf21a432849) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1508f0)) (leaf 0x85)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x14968b288)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x11462126a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 32 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(start h 3 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 55 1 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 43 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x11e635270)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1576a7290)) (leaf 0x1da394668ad)) (.fork (leaf 0x13625c49883) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x13a66d4d8)) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x188f0a2ac)) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45588b) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x12de54278)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x14e8ec)) (leaf 0x112a23)) (.fork (leaf 0x1822844f891) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x145e84506)) (leaf 0x1ce39471863)) (.fork (leaf 0x2022043e841) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc48831) (leaf 0x11161b434))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 31 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 47 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 39 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 35 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 53 1 (by decide))⟩,(conC h 8 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 42 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x125e44274)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c61ac33863) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1616bb296)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x12c8a8)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1428d4)) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc33857) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x134e6227c)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x17a6ed2a4)) (leaf 0x5d03a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x130830)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x14ce92522)) (leaf 0x1ee39c71867)) (.fork (leaf 0x13623445883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x116e2626c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 33 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 50 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 37 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 57 6 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 44 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x11c63126e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d857) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1546a128e)) (leaf 0x1d239464869)) (.fork (leaf 0x14224446889) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x140850)) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1857032aa)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x12be50278)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x168eca29a)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x144e82502)) (leaf 0x116a2b)) (.fork (leaf 0x102a03) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622bc54831) (leaf 0x110619430))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 30 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 46 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 60 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 35 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 52 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 42 4 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x13a8c4)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1c61ac32863) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x15eeb6294)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e27c4b817) (leaf 0xf15db256)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x13e675282)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d439865) (leaf 0xd85a9248))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2bf)) (leaf 0x14227c1081f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x133e6027c)) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432829) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x176ee62a2)) (leaf 0x4f01e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1458da)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15226444809) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x11562326a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 49 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 40 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(start h 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 37 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x139842)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x15a6ad292)) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1aa2d44c895) (leaf 0xeddd4254)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x13b66f4dc)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c2782f) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x18c7112ae)) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x12fe5827a)) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21a433865) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x14f8ee)) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844f821) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1448d8)) (leaf 0x1e639c718c3)) (.fork (leaf 0x14622c41803) (leaf 0x12789e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1358ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 48 5 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 39 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 36 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13b8c6)) (leaf 0x17a2d45683d)) (.fork (leaf 0xd219431825) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1626bd578)) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b22e44c889) (leaf 0xf55e3258)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x141e7c284)) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc2b837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee1cc1b833)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x136e6627e)) (leaf 0x1a233464851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17def42a6)) (leaf 0x73066)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1468dc)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44888d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x11862926c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 50 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 41 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 38 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 58 6 (by decide))⟩,(filled h 50 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29f602a8a7d0add2d1e45988c694e724445398912967b25fc59e4b45836607ca5a1c23105452d062058574967f12640f94a7794ee262259eca77130d2cb6596857a9677140c280858e9673088c2bc4b0187260df45804b378a8e150c2c74b3382d22cca59ac22704e52cce230857c966315fc27d860b09f92c6e51a8a5f1636293c23a4b2f87c60d82596c1c70b8a072258dca3516352cae1e183c70b1d2ca64a0825f12852c9e4b982b112e929de4c18a7713092c8624b8b20964b10b42ff84329647173c0fa4b21892a296a58fc3b50bee0eda58ec571075617dc1d44b1b9496297a58cca5114bd2c5e3e381290f912c560d181fa9627117429984e4962304d42bb4af795ee15ea587c1310aed2c3612885c704a52c2e2ba83ef0a9a100a584c3ef0b052c1e53b82cc960b0114190857a960715d42a78402960329941f5836306c12bfe1be83b495fb137c2708a5a95f708c415e82a295eb12ac57a4af9837a06fc52c4af795d2127c57ac4ad14bd2bce1df85f507712bc605680af14b92bbe243848b14b52bb615181bb03722962575c22f09ba15f2574c57b0936292c24f4ae7835a06a452c4ae5934226c250cca1910552b8e50c882895c328644134adf9432209256eca191045285e50b874095b7285c39f4ad9942e1cf256bca170e752b5650b8738951b2a343994ad3951a1cc2568ca8d0e5d2b3e546872c959b2a343954a7f94fe1c52565ca7f0e252b2653f8710958f29fc3874ac594fe1c32561ca8b0d652b0654586b0957f2a2c3574abd95161ab255dca970d212a46548868095732a4433f4a93952619ca543ca930ce12a6e3318a9b150e195255bca9b0ca12ad62b58330956715a406c4ab182fa09f2557c493042e07ca556c1b514b12aae14a829d0afe2aa61bb83bc954f15e414a8aa582e60652551c3c106d20ec2550c35706b2163a54fc83d107e05d42bc4a19903e299c4104a838e2e0dc438c4a7d865e015c2ba4a7f8e1229943854a8d8e4e1ca4544c381070615d406b857e950b1c5c2d8871895031d0c3a28a8f81e60e642b84a178e6a29b439b4a958dba026c36f4a9d953a1bbc36e86df152a2a7454c8a8b0dde285c35186b30d8a2a7437886cd0dad2a5635b85ad0d71285e36f86dd0d32169c34d4a9d953a285c54586b515321a9c54a869715221a1c5478a81150a2a245468a7f14fa26bc4d6861694fb29f43124a7f94fe18ca546ca8d0c792a26544864a950b2a1432d4a81950219aa547ca8f0cf1285e5458a99152e2a4454986c90d961adc35c86b30d461a9434c869b0d261a043398a17150e2a0c32986550c9e190c50c8640942f198c32e865f013a285a54ec6cd0db52a6e54d863f14c2190254dca830c85285e1a3856e95171aa453586aa95332a5c54a8694952f2a5c54c8a8b150e2a0c33286670cbe194c32a864f0c86285c3204a99952619d254bca910d052a5654a8a93151e19da54aca910d092a4e3368a690cdd2a4633d8a630cf92a3e5408a8b0cd12a065428a810cb12a165448a850c912a265468a890c752a365468a8f135a26ac30a4a8f94fa188a546ca7f0c612a2e5408a870cad2a065428a810c8d2a165448a850c712a265448a8b135626a43094a8b94fa1882544ca7f0c5d2a1e5408a830c892a065428a810c6d2a165428a871352269c3084a8794fa187a542ca7f0c592a0e540863515062a144d289a30c192a1653e861a950729fc3144a8195022a0c4d389a50c1d2a0e53e861c950318ac53fc5690c4d29f62b2861894f700242f1800a94f300242f0800a94ef00242ef800a94eb00242ee800a94e700242e9800a94e300242e1800a94df00142cf800694db00142ce800694d700142cd800694d300142cc800694cf00042cb800294cb00042ca800294c700042c9800294c300042c8800294bf15ac2b3858a94bb15a42b2858894b7159c2b5858694b315942b4858494af002c2b1800894ab156c0054a5389a2002a528c46f000d293e2368006949b11ac0034a4b88d2001a524c467000d291e2328006948b118c0034a43871e001a520c38d000d28fe1c58006947b0e240034a3b870e001a51cc385000d28de19f8006946b0cf40034a338676001a518c339000d28be19b8006945b0cd40034a2b862e000a514c315000d289e1898006944b0c440034a23861e001a510c30d000d287e1858006943b0c240034a1b85f2000a50cc2f70005285e17a8002942b001c17980049427001c17880049423001c1778004941f001c1768004941b001c17580049417001c17480049413000c1738000940f000c1728000940b000c17180009407000c17080009403000c16f800093ff000c16e800093fb002416d800a93f7002416c800a93f3002416b800a93ef002416a800a93eb0b4400449f3859600224f8c179000927be0bb800493db058400449eb81ca00124f4c0e30009279e070800493cb037c00249e381ba00124f0c0c70001277e062800093bb030c00049db80c200124ecc05f0009275e02e800493ab016c00249d380b200124e8c0410001273e01f8000939b00f400249cb804a00024e4c0230001271e0028021000d2716002801f000d270e002801d000d2706002801b000d26fe0028019000d26f60028017000d26ee0008015000526e60008013000526de0008011000526d6000800f000526ce000800d0005) (ReplayFast.packedGroup 6 0x2b5c5678ac70e392efe5e38748957b2af45df8a8115722a1c55b8bd2995f0dcc2b94cad846e15fc11784d70af932ae4ae8bd912bd32a626d836707d63142576c58305762bb25f0c8dd11be2eac5f04bf5840a2fd2653c2050af614cc5fa4bb78af612c45db4bb587822ed2652c57f05762a6a5dcca671771328e5318063009a010a650c07d0222052c07f8136993f298c028804295472a8c2b84afb95f6160a53dc29914f608641694b4d969a2dc2580c4e116012c965928576993b0a8c2c14c9b8552160a64cc24d0afd325e2048574992b10142ba4c9387f615ca648c3f90ae5323e2038574991b29c42284c8b876615c2644c1c30af5321e273857c990b13e42bf4c8389fe15fa640c42f0aed31fe250857a98fb12742bd4ab395122aca63dca6702c92ad653e8ab498f3127c2bd4c7794ca032263ac1c50af531ce0e5857a98e307242bd4c6f94da0e42636c0950ad931ae048856c98d3024c2b64c6794c2009a632c24f0afd318e12a857e98c3094c2bf4c5f84a215fa62ec1090ae1316e083857098b309ec2c04c5784ea160262ac2790b01314e13b858098a329941b04c4f824a15d2626c1230ae9312e5388162989309f42c04c4789d215f2622c4eb0af9310e1d7857098830ea42b84c3f876215c261ec3ab0ae130ee276857c94f329e42b04c39832e15e261bc1950af130d62948582986714b42c14c318a4a160a617c4310aed30b61fb85729857138c2be4c298a5e160a613c52b0b0530962938582984702842b74c21813e15ba60fc2a50b0530761a7856e9837298c18c4c1986a215ba60bc34b0add30561a6856e982710cc2bb4bfb885615da5ebca7b05a52a4601683010ae12b265648a910dfa1bfc37a86f30d9a15b405a86dd0dc61b445eb86b700ee1ae2548ca910dba2fec2b686cd0da22f5c35b806b0d7130460a58136981f04142b84c0d8306062c52c4ba98b0615341f78ba8981701ec03c8a589813082c0fb4c078eee0f243bc4b13962615f2602c22d14b1300e052856e95530f045544c0195e628e41e28a5e97ff12cc25d858e97a72f4c3304a9195221b9a593cb2712f12ff6593897697f72a443744a8195021a325dfcbbf0d392fe607680f515592fde2bd845d0992126a5fac57b04162fce22e84a297e3223c0cc889097df1f1c20a87c897db237425788de97d7111c18183be97d30f5c0878a5f17cf29bc52e4be5900a2a5c4014be38faa1f5c3e387c90f7a17043da4be1896a163a5efc4030ae92f760f985ab03f92f6e223842a97b30a742bc4a9b82e6095254ac0d504a52a2e0d181f8960715d41968b0295330a6c075827e952f112c2bb814f02a615d4227856e953b047c08e8a589583086c10e856f065a0d2a561c37f076929fe14f8ba2951b298417d4a178aea0de42078404950b223c0ce889097ab2f545428a17151a2b2c3928a7f15862b0454e8a9715322a2c38286f30e0e1adc3668a950d6e1bcc34480830ad92a5634886a5152a1ae435b86f50de61a6434d8099068a15ba54ac6b30d421ac436386d7152a1baa560cac10d821b3436a4ac38d9a2b0c36b86ed153a1c1a542cbc70e9d2f563b1876117aa1d44542875297ab2b2c3908ad315b62a4e5e3874c95972b2c5498a910dda2f5456186d895271c0c54886e70dba1b7c38086f50b5e1bca548cbd50d9a1b525ebcabf0d792f5655f8ac10d852afe55f8bd517ae2a445498bd315352f5e540868e97ab2efc34f4bd397a615bc32f83070cb92f4e32e8b7f0cbd2f464088a7110252f3e4258a6f10992f362bc88590312216a5e5c907167224225d3cba70afa255c28c8954974f25545c18956964f2c9c4ba8b9b12e52c9e2be8b2712ea2e9c4b94b27964e160a55dc99114f2264a5e4c99914f6266a561cac10d8e2b0c5df8a990d452b065608bc915022aea5e4cbbf0d412a0634485730d162c142b64bc78e862f1c3a18a810aee0e7c3a24bc78ae21d1407b8580978b04842ba4bc38ae614d41b783f6978315d41bf844308112efe34c8a7d0d352c2e2ba837f08862c2a5deca6b14b92eee2c1853507be14b25dcc16d030605925dbc45b09452ed61bb83ba97670ff42b94bb1928209944a14baf8ae614dc1fc4a29877228e45148a5e975b0fd42b94a39876a28e41dc4bab91ba237c5ab84bd0af52ea62c185250c0a14b2556c1b115592ac62c0829515612e9e1578b9b0af92e961538582974705cc1264ba1875a15c25cfc57904422e7601a8194951f2a3c1cf8576973714fc2b94b9984b6097452e4b9780da01c452c4b95847a08ec52c4b9385060a342c64b9188fe121452f4b8f893615ea5c6c2ad04520aaa5c5c4e50af92e264a0850912852e1e57a81db170b12e425f8a5e97070a2c2c04b818b0209ec2e5827496ff00ec2bc4b7d82d607a40ed4aeb95d609d25bdc7c7025e1f225bcc97b059225f2593c97312ea2c9c29c857a96ef1df43c94b75805215b25b9c45714bd2dc6053856e96df15dc1ca843296db16041188b6b852a2d725b4c4a30af52d9e28e8b5e96cb0a5c5ae4b63826615da5b0c26b0b192d7e2c082730bae09da59ac581052a2cd2555c29b15552d76139858096b7259453a896696b316f40994b5791ba078c46f4b559282250c285850d14bd2d4e054856e96a3297c5a7c45709452d362b785a501452d2e29485ff0a5d2d260fb85cd03e5)) (q (ReplayFast.packedGroup 6 0x350c4a28947165224cc49b4d818ae6104418f8c90957b22fc46888e2992315cc64885ed19252b4e3668ad29ab304ec6ac857297932f245488abc9aff21bc4414d7d8eee042c3bc4d7b91ba07bc46f4d79858a05cc0ec85d103bd29061bb8c8314820ef26bbc929126d2ebe2b9857b14660c7c5d74a1f95860dfc50f4d758eee0f5c3bc4d738f3e1e9a5c2c8dd170a237a519ca37146631e26b8c57306d210f45d94a3596d228d45c74d6f8222044c52c4d6d8aee04ec0738b109aaf15cc2078d569ad71ddc1e787789ad320b4599882e9acf23f467f88fe9acb20b422f882e9ac711742774d618f8e10643e44d5f827a04e42c64a1f943e0ef26a4ccd519f2335c47a8cd9150235226aeca7d03b1356e2bb80750af2084c0f981850b012d3e25c8b4e9a4b15d42078d249ab30dbc2b84d578ae604fc09d8bb306d215c26aac6f50de602fc0608a5c98a3314452d4a3d947a2eca6a9ca8f0ae1354646a88e69453239c47a4a21941e282c5108a289a6316040c28d309a9f0a546244d0b806e342a6a6c20503e9289661e8a25187d352e2f68ba09a9333744908d431256351e49c89449a8b086c5ee4d4397962a1c53b8bfd15b62cf45724d418822297a69fc1f90b9207d269ec7a70f79343668685809a7711e4300847a9a67160414b8d329a732e2c51e8c3a96a315d41ba840f192d289e23b8a2708f92bde2bd8af715ea0c7c5a84c7f95ea297c22b8c7e9a6f16040788d358b020a245c04a9985122a62698cd310b0134ce2c080fb16b934c607d829b16b934be1488281189134b62b7807d029630825cdc541173615ea695cc2d14662eca68cc57d1a1e34625fbc57b0a7a2fda5b7c43716dd34a6037807314b1349e08d811919f934961bc8c9696cb03ac5b24d2381fe04045564d2187460e8452d4d1f81da296268ec39d0736296a68dcaf3078e0f0c59b4a8d85fa2a3268cc57d1876311422c836d14bd29366228a4d1715345e2bd831f192628dc63c4d1581f603ac2b88437151e304a689c2871a19344603a8d049a1f14142838a5e9a1b315c2db8c48980b08ac6024d0b805601cc0748c669a1305c463d4d0782ce31ea640c13b02863202682c1490276039c09b4b9b97360ac42be4d038aea033c0958c4e9a03134c57582870af9306e1a08c1a99ff0834264857a99fb06340c78a5899f7136426d8a5a99f3239c4748b5711a222d445f4cf78aee0e5421b8c2e95630a1c2c08227156133d62bf8259056e318a679c56d18da168c6344cf18afe0b140698c98997332e44694cef9176234a676c8bb119933ae44a88aa99d321ac43f4bcf90d622125e8cbd1179d2f4e3e687e2996f1f343f44add8f461ee256cc7a30f7d2b165628792978f2f1c3b74adf8eae1dba5f2cbc70ed132ee3ab8768997b32e465e88ce997332e465d88bc99732a7c65c88ac953f2a7c5f28896953f2f3454f8880979b2f3456f8ad915ba20d25e6cbcd10d92b7e65a8adf196e1fea65accb3196a1f92659ccb119661f3a658cab719621eea55bcab717a61e9255bcac5156e1e52562cacd158a1dfa566cbc7159a1daa5e3cad5178e1d62673cb3909952fa61e7810d17d133962bb83a3088e0d0c2154b2f87421354532837d06ce2cba593c4cf06652aee2ab84c2974f057c0ae4bbf859e0ad2569cad30dc62efc5d386fa95ab2b4c56a8abb0dc92d6e5ad8b2697972f2c5934ce3927e252a670c93d1295337e49f894899bb24f44a44cdb924624c266cc923125d335e47c8ab899ab236c4764cd391b223b2668c8db11d5333e46c88ea999b22cc4644ccb91162282664c88d1145331e563887694331fbc50c4cc58fe22862661c7c50fb12b2e3e287da95931e6c3d74bd597aa1e2a55fcbd50f112b4e5698abf0d7d2b4e35d86d295cb262c5724adb9316263a660ccc10ee52a4e660877097ab33045ea877495af2b5c3ad4cc199822a4c56d8ad315922b2c3914cc195ae1d7a65fcad70eb92b964c68ae494ef260453b4b2792e22c9a5fec96f17f92d6e4a98b5a979725445ad4a87929e2a1a55cc90515712a064818a8094e724045398bcb121529ce5398914997b22e465dc8a91973224c5f2c87d153f2f344344ac790762b1a567c839159d2b4641b8ad0979f20cc56c4bcd95ba2f345e78831153e21025e7cbcf109d2f365e6885c9433200450c4ae38ffe2b8a570c7fd15c12f463fc8ade95bb32dc56e8bd10fee2f944034bd197a2205265bc7e1196b1f2c659c7b719631e845e9c791156f1dec562c767159b2f1c3aa4ad58df22efa5e3cba7178e2b54566871b0dee2b125e3cbc70e8d2e9e3708abb8d761b3a55ec64f15792f263268abc95cb2b945e48abb132d2f265e4899e95cb2b945d38abb13292e9e5e4899c96b72d6c4b18ba712b52d6e5ad896a950f2a1c4b08ba712b12a1e5ad896895732ae45e5890e957329cc48c4a8195022f2c4864a8194e6245a563cac715022a7c4244a81979e215a563cbcd10c92b3e5678ac7153e211a563cbcf10a92b3e5e6886295a32b445678a9f10892b3e5e7885295a32f344304ad995b22b4454f884295a32f3c4284ad9979a217a50cca1915b22f944074ad997a22072571cae315b22f944064ad997a2206a570cae115b22f944054ad997a2206256fcadf15b22f944044ad997a2205a56bcad715b22b2438f8ad095af2f1c3a54bbf977e) (ReplayFast.packedGroup 6 0x364607a8d90990f15f46438603188939361f485729c970d041a18a5a94ff15fc53f829f02e617546324e499186251446a893911ce38846fb4e3f8346084c71f4e478ea62b7c2b887810f0635f43b28cba9c8b15dc03a813b16b315dc5ac8b109c7f05ec71f4e439c12390647188e517da232c6764b7f860e2dfc2b74e3f840607f271ec44d158538ee03a8bd4959708cc11a8e1c9987330c56587c70f921f043da85c10f6538e62be853517152b1e2b985351a5530a62c18c250bfa30a2568c1b11b91375e44784831121335e66b8dd695732ae46eb4cd995723362570cae115a12a4e549878499b733043c34dd79bae336a6b2cdd7125929ce53988e111e52b3e5678d65158e21e271bcacf10e93766567887294e729cc6ec4a8191ee2a0270ec07f1c3938d65ab857b170a0f541e88be09c6738cc0a1856c9c6715c421f85729c37283470d4dbb9b7615f2520ca410afd345e68b85729b2301946c84db39b6616026c5cd8b0b05370e6e1858296cb2d942c04b6f96de15da60dc3e5063a306a689c58102fe344a54ac57f057a2a52718cb9b056538460198e109bcf09bc6f34bb9845606940b38bb898f331e42bd4d9780e2365a64fc11300fe06d464f4e2f87ca0c8c18d8c1a95632ac42c04adf9ad22b7a716c56f008e300a715c233046a2962714c3e71849389e29985829c4b33ec61a4e238b0612242a58d8a9c4323d45404e1b9c3615f270fc03718cd38760408a589c37343c1b68c869493292452f4e19806a2dc270bc21b03fd385603b856c9c27335c66c4e1180ca03a450e4e0f971215fa706cacd158a2ddc6be876496a715bc60185a116a5382e4718e099bb223c45394e0783ae232a6c2c3c51b0927164e289c31aaa15b2514ca29150138165948b550afd380e2bb8395088630ba64ac4711121323e64785f319292e6e5cd85729c0315bc0a58c029bff06242bc4b178f7a1f4256ac56d0d9a2b525bdcb7b162e16326fec57d06d62e2a6fdc3c106ea0ef26c3c2851b0d2f8e3eb8be30f661ef25c6c1a7057e2e325cbca59172e319a5b0c94112862ec45b04dcb8f8e372c3e44c5b8ae204ec62d4caf995e0dc42b84de784be09b42bf8a5d0a16379a6fcc8f512722a046fbcdd7125537d621c851514f137ce2bf8297193131862bf829718c131d613085090afd308e61085a9184531ce2bd8c730b4631d26f7cdef0af92d360188b4c9be315f429984d31bdd2c16582856c9b2b36545348a5c9bdf321c2f78c3a9bdb29a40f48a5c9bd714dc6164de994fa014c5854de794d2297a6f2cd2b1b29378e54b8c96978715cc1f38bc2995f0334657857c9bc308140d78d3e9b5b36b408b8574986315346184ddf8ade02b40248c029bbb068c03a82131b252f363bb8779021a043c52e4d498442014c0ec4da5816202cc2c649f193e229726a1c0ef181d2b565698ad519061b726c1cae71a9932ae5368a5e9b7336e46558d829b7315f4655893b19c636e46a14d679956359c6d2889f116222646a44cbf9956350a66bcd6719ad29ce6b38a729ad335a465f4bd19aca2f425e4cd691aca2f245e6888495a335945684cb39ad22f2465987e8959f35945674cc79aca331a549cd6915252b5e6b48ad6978f2f246b48bc6998335a46604cb19ad22f246584cbd979235946b48cbc953f2f246b48d65153e22aa5f2cbc91ad22f9265acd69179232d26edcbc91ad232cc3f14ac59ad22f245624acd9ad22f245664ad59ad22f2456a4ad39ad22f245694ab79ad22f2455b87be95932afc5644cb99ad235945e48cb8979732ac5e54b5b99562d6a543ccab150d336e6d28cda99b3369466c4a819ace2a0255ccd6711f62ae26eccda5123d375e6d289209667117c599857a9bab0b04149821f02ae2f5a5edcbdb0aed374e547857101e216026e8c57b14b637142298b8e9b9f03fc0808a589b9b2f8c3ce87a69b97106c20c8a5e9b93084c0f94dc78ae204ec0788c0e98f331f43008c789b8b123c2488a5a9b8715346c5c5331b1537062b78069180536fe2c0829b01fa2d72582cb050ae52a2e1028a8a965b15ec1028b2c957b15ec45b8b57157936f622383be9b77134c6878c449b7325144a38b89126a24da6dbc9411b2a250a6dacbc91ad22b346038b769b670a3c0788db198ae176c6294daf97e2220c433886e962b081458a4dad87c215ca6d5c56d0362173c6948c089b531424131857e97ab05fc6d1c20716472c8c0fb4da7886e15ca55fcd69157e369c3b28a831b462f526d3ca9317a92a0e6be87509b4b160448d8cad123935a638b8d690e2e1c646d28a830ae5369606685709ad315f46578718995732ac2c04bc9979215b26b2cd651ad215ea6b3cd670ad9368e56b8cc098ff31fc2bd4d6d8aee019c0a88d6c9b43019c0778d909b3f03c414a827e9b3b301c3a94d9b8afe05cc6ccc2951931365e0778a1c96eb00bc5ba8c6694ff29fc2bf4d958a22143c52f4c838dea02d43794a499492320a6c9c20503fd364601a8a1d8056319a60ecc1d143a305a5c1c51917052c762b8851706de2c725c1cb830af928ee6168a3b192532161e08377076d2c365cc8b0c949329246424d8f830a36361098bdc9a9322bc46288d51a91349669285749b17134c61a4d258a9a34926c4c19b14b92a8e2b883c106d22a8c2f28c8a9b0f0a042c64d858782297a6c1c93b19c6))) (q (q (ReplayFast.packedGroup 6 0x2502570c7d1196d393646b8a289c5b38b42b74f039e063932659ccb315c12b9e1028ae71a7d32fe499857f0afa24945c48cbe9a8f33746a34b7796ee2b62538c79d1bb539f673e8a7117c135e61098d789c8f391c7504ea591363a92781cef50fa13ad62b98ae91c1a28ec75a4b1796ee29bc58b8bcc9db71bd43798edb1aa93c061948c1a9dff336477bca811ded2cde37a86f306ba0d7c59b4efd8a6e160a77dc5e9142d3be64938d669def29cc5bc4a6d94da2a1277acbef0f692ef64a0894316aa09bc1368bbc9de729bc6224ebb9d7615ba741c2171d052e962c181151749308e029815518453bb63da87d11b123bb46e54ef18f8e1f246e5812d02562f9a73cc2171cf13bbe6b289389ddb35d45bb4eeb805615b25fdce1500ea2fea76ac2171da93ba646e88df03ce07b42c64ee78fd639ba772c7811d4139de5568e769dc707bc0ed4ee197d21de276fc8991d493b762c1853707da30926d1c17b1b453b6e5368c4495432a846874ed999762dda76bc1b31b193b5602781d89d873b0c4a14ecf9c42238c7674ed3911e359a768cb770f513b3e7048b789d9b2ddc56e4ecb842615e26ebc88f1122375c240858e9957237446f8d7b097e32aa764c8d11d8f226475288be971f14cc5c74a41943e2902762c8831acd29263f38ae093e32ddc3d487bc93af07744eb89f098f705b463d4cb5996a2f42520ca41149132fe66e8df71a8f351c65f4ec384da09bc52e4ec188ba14cc51a4ebf80d22f5259ec8c111a2390459e88e29d7b0c745744ebb80a6308a522ca5b0656306a5f8cbf110cd31fe63f85e715ed33ae6748cea948f291c5228b689d7315cc18f8a33192139261078e489c53160c29b8e289d6f2d2463c4e958f8e3a543e449ed961e27b45b14eb59a2e297a759cd1715d2297a600caa914be0c0c6004e9d80fa3a72755c7651d553ac61ef85729a13160c15d8d09153a3272755cbe51d553abe6bd8a5d1d5b23740f488de9d572ddc6ce8e929bdb237446f8d7b1bda2e125c7c45d171d3aa62be8a0d14220db46dd4ea7879e0f5c52f4bc98f8e1f4250ccaad03e537260db8dc89c1b0fac1f68dd09b8f032c6e34e7d91ba079c46f4b3d96ae22d25fecbfd167936e60d98d8e96f32de46dc4e939d2639f47064e539ca62de450c4d679ca62de46b34db59d2639f46da4cbf96f232fa675ce5319d533067498e7d19822f22659ce7d1d2632ca666ce5319992d1e7298b46978f39f45e34cb19cfa3a4c6584cbd9ca63a4c73e8cc119792f9673e8be4996b39f47498cb49bb739f47498dda958b39f47498ac4959b39f45664ad39cfa2b4a5bbce9316ed2ade7498e7d156d2b267498ac8957f3a4c55f879b0f6132e67298e931cfa330465c4a7796f229da59ecb7916793a9672988ae9d473a4c3cc4ea19d261e5a74fce531161307e2c18c9b0b7e307a6a0c40f1a8138b60a380b71c593a7610b8b449d3738cc5ac4a9f9d26394c73e887b153d3a666b78d109d2f39d45b74a7194e2163263acc7518c937ce1628df2996f32dc5704a3d95120ed24f3c5830a6a38a2644c247049232224f5c9eb13ce31725bccb79147a15fc4bd855312f92de65bc8574947b25ec163897c97c71f0c5f14b91972215e414a818502e6084c61c4a43948628f274ac415025a15d2749c78d1b5a1e3a6e6c5750f6a1f046e64ba58b062e9464e4e91980a315a747cdf712713a362be85051875347e07a8d1e97a72f4c5e84e8b8afa14146f74e898f8e04ac3e44b17825a1e743e487a7162d3a1e37a86f306be0d742c74e85843601a40fb4e8380d207ea740cb8318a539fe0e081f295ab2b5473ec6b71c2a1ae2726c7a90f7a36226d6cdad1c9a15da73dcdd9110d39e603481f89cef296402881d8974b17645d24e7587c60f9452d4e738af607dc0f984c9036e2da260ec28f18a52bd657a84a5094e3072738c2111c9308040fb4d438ae200ac6a14cab83d212e46554d4982e60b146a44ae395c21f443f349df93be2f12570ccc115c128666608cc30f8628643ea8cc70fd6332c5718b471bb2333c4438e13113a33744588e49197d2f466608bd09cdf33045714cc599823312736ccc114312a7e6608a9e99c715ec29b8b8e995732ac52e4db9926615fc6b289391b72338c4948cbf124e2e244a249e58afe05cc65289e5193138060298e0099530dec6544c558b02089c1448c5493af07744eb81d89cd7160c29b8489186939a60c28e6785362d7a732cbed119535ce3ea8be317de35ca6f1cb1116b2378a6d4c58307de157c2a48c2698eb31d46d48a5c995b32b42c04e638eee0f6c3bc4d619ac215ca6c4c7d30f3a2b726cacda91b29379e4a089430a1a379a542c88f11222a146c44e618b02353c2da8b6c9917322c2f28c3e995f32bc2b94c2d8ae60c741f68c2c9b2b31d46ca4e5f8afe366414a8e5d93ca318a728c29504ad305e1958c169c7b0c1471e4d999b3215fa502ca01140a0e4c1b2837b1ca137ce2bf80d51be5396e21a8441185d39661f583ed14b5395e4478b91112131be1b4840f078231ba660c7f51c661fca66dccdb198239543b64cc199821e1272ac7770ef216ec3b24e53914e06dc4524de79282379c4a14e5199f631426a6c1ab1a99393e2be836f08ba2e2e6158609171531161aa835b14bd2d0e1ee83e707d215d42c182bd03562d0a6a7c2311a9d) (ReplayFast.packedGroup 6 0x4ec2b649e78b06134c21489e70ae53e060db81a31b8615ea5cdc1ab17352c362bf822716193dfe2c081851cc136ee6dd8a5e9c7338e42be4f7d995a134c69b857c951b0e745464f7b8ae2347461e4f79858a39da7bbcf310ae12dce2c0823516b928b62bd8b69145a2dca749c21517ad2c662c18dc51c5133c62bf817319e131c66388b189d572b547554db59b6a3a4c2b84c3782e630da7baca131422320c786856e9787363c2bc4a9395261ddc66d8ad70ea61d442dc87789e0715fc16385549deb3bd42b94e919d221602659ccb3158b2b147814f219e4216026d3cda7178531e61448c789ee706142c04f47836e3d1a60ecc1d0b013c3e787857c993b32742c14c2f985e15da7b8c5831866181c6124c8f991e15d25a5cb4b0b05308654b8c2094f3146c53c4d0b830e342a6c8c18b1b213c967928e46938727044de8bcc938f271c4e18bcc986f0b140ed4e5b9cb615da4e6cc39139a30da76cc58116ba16d46244b6b8afa134c29a8d18984f160c2c08c27184a15fc6568b6a93bf27844ef4eab9d563b627b7cdcf16b93db6613858298bf15fc63185b318bd36ee1b58dba9ed703ac2b84f6987ce14d46194c71830a15e2608cd6f1821367e11381851b3d2cce5998c709ecf33ec2c14f6587ce3d8e29a8c34958f15cc1f3857306de10dc5634ed78b06153476b4bc3960a2f0a5d2c58303662e9258cc57904262a9a6fecdfd163230ea7b0c0eb18a53d7e5c18c5697372e6c29a8c1e993303c41d285769db31d942b88751180e3b6272ece5d1931397e2bf81731cbd33de2bb83e719ed37ae6f585729c730dbc71c4f3d981a3cf25b8c56f015a2dc2690c3e714b633ec1b38d20948734ac5218a5e985b15cc29e8c2d19f5371e2b882891b8d35ce3d38dcd0f8635ca7aecb7f154d3c0e56a8d690eda3b943d48ab71e0615ca7adc235046634a26f9c57f02e208cc6f94c7997062c4a518c1b700d2081c7a34aa38ae20e545514a2d945a28c463c4e7d9cfa23727acc28318a53d5e5b2857e9cf3068c73c4ef599623bd27aac7b51bb53d4e656822918693d462b786df19062f927a7c581044e0a5c62c4f4d841615b25e6cbcd180e15c2610ca7d06923082618c58307de30c27a5cd29040a068c0fa49e993c627a46264f498a9a0c942064f47842e07e26cfc2891b3d3d1670a807516493ce679c857c9e87160c2998cfb1849393e269857e9e6f15f422d8e8a978b013c5e24c7b836231ea6dfcb47199d3cf66c88a5894f310ec53c4c3f886e0dbc61f4f318ada3cc479e8dbf1e6e393c734822d01fa2ab27a0cad51e49393e2c1857d0a66393c2b94f319b7e06142bf82351e6136fe79e8185053636fc5ae80f915593cfe1e28c429e7b15b40c28d8c9e7702140554f398a7a393a79bc1b31b1e15b279ac57d1e67145c1b78b129c9f15f428b8e4e9e63084c6c68aad006e2a9a797c58307ce14dc6134f2d8afa145c1b284db162531862bf80d518c13cae07d827e94f3131c2ae853114f129165c18c4895df2bbc5224c1387ba11146094f1f81fa3c7a4f2c57f05762792794c56f0072055475d4a87929a2a1a6a2c1851a89394e4a68e52954314042818aa0983b03ac60e4f2785fe11d2792cadf180e3b9275dc56f04423aea791ca8f16b93c8614d8dbf16ba3c7e07c8a589e3b084c0ff4f1b836e363256cc79d0f4e2b642b94c27984e182c6124f198fa239ba758cad51d612f665ec85809e2f227474f4f1597a62fbc2b94eb195be3b9263dc18118f53b2e7658581036e15e46c7856c94532e145144e7d91be07b473e4f13842e2a2a76bc3ef18692df65be8a5c9d9715b42c085711d9615c42c08ed70b063c4c75885750afe0fbc6e1857d051215d42c183ef0afe15342b98537186a32b45c085789d232f540bf806f00e63a42765c27117f23b2c5ee4eb18b023b5c78985710aea15fc2c1857701e23ac46e1857d051215342b98537186a32b45c085789e27160414a8578985f157421c8c2e96e301245b84ed78ada15e42e58ed6968315d422183dd16813bd665b8ef519653c464718a809e1f144c2808c3a9c8b15dc0788e4495cb38dc4434a6d94da395a651c11b19452d062ba8375081e2d0270bca3f14bd314622183a3060a2b0a690cd2118a1302e6058e1695b32b647814a7794ee2b925e4c57707ba110c6094eed9dda2f225a0cb410bd62d42786c6f5188a1bca785c3cb079a163a666cad319752b3e44e8ea2993b06cc15d8c9c97ef2a0455c4cf399de390a634cc6d18d233cc5828bf6940b2dfc1db4d8991ae239a58bcbcf1d4a21ec6744eed8f6a15d47768b171b113b8677087769b2b25046ca89429d4f1ddc7538778968b084c5a24a0994120fc45024cc5998a2b3a736ce6d159d331e6628cc695b739b46634a7794ee2b6a74fce9f19993c2674f88c49d473a7c4614a9395263a8a66dccdb1d4539be3f68e6e9d431e0c7504bd1858e15fc2a982c90ae939ce5a48e729c1b17ec7064eb99d7215ea5c7cb8f0af53b06760857a9be737cc2bf4d4f9a9e1602734ce690b01386e5088e1a957b078416281a30426012c0b981de967b2cf455e4ecf99a2384c7674a7194e22f42578c26704d22bc2783c20517ed3b3e45f88d711ce33bc7674dc18ade36946e04b4d8ade02bc5a64ef38dea1bcc7798d549e0b06ac1028d3e9bb7376c5e84ec39d86)) (q (ReplayFast.packedGroup 6 0x89c0b982c513b2077c733857f052a06141138cf10096084c0b982c513b2077c5568f910ae206cc2c18abd0af630dc2468b0514fe3d745358d9b151215dc62a8dbd0ada361455384ab0ae614dc75b4e679a463e1a70cc56f00f638626ceced11b3a2b7a654c3a1195131d627a8c749d4315b40d181b70ae606c40d985830af606d42c08f1f1d4215d40298e670ae235b40aa85370536061479e8b5d15da277a6b6cd6d0ad9399e79885809d4316040d1857b1d42068c0db81b30b0616042b983df0af6399c2bf803918e13a8679885709ccf16040c28dc31cce15f256acad51dca3a8472a8cba94931e742b98ae314922fbc3da8ecc9d1715f422c8e8a9f7b3b945418ad29f7708142b64d99846605bc6cc4fb989e213cc1de4c5f8afe0a5462f4d638a2e358a63ec57b0a7a31f2618c5710a2e30c2606c1730442303261fcc3f0ae133267738bf097ff2ffc6c24b9d99663732606c579181a2e7452c4f9f844a3e7a618c2fd18613d7e7af824b1d0129fe53f857e95a72b4c7728ea11caa33327cbcbe70eda3a847cc875319993ac62b88751180e3ac2564cac91f2d393e56e8cb3198637347274bc797ce2f1a751c89f1d453c2644f8f089d3f227c74f4e379c6e33227bbce37111137666ec8cc89cdb37644444e6f8fa639ba524c7d314912a4e54987aa9f6f2a4c3d64abf95262afa66dccdb0f5532ce66d87ac95bb336c55f4db59b6a2b7256fcdb50f512b5656a8ade9ad32b546b44ad395a62b7a520ca410afd343e28b8d0e958b2b146594fa79f4e16025efcbdf0af53a5e74b85769deb2b1477a4bdb97b615da5d1cba30afd37760c28ddc9e8706142c04f599eb21602733ce670b013e467c885809ed33da42c14df58a7637d27c0c1b31f0138e671c857c940f281c7a14f659eca160a687c36f1a1e117429e84ee986315c421b8c309847085c6114e478b02391c7db85771cda0e5421b84471e8a2f52723c56f00d22f52736cfb70fba1d4c56b8cdb157e16043ce87ab198639b47738d731c8e2b4c36e8069042e3dda7dbce3b0b013e5e6618f969f3704ec7cd4e4f9dce39b27cbcf971cd92f9e5698d6894ff035453f4e318aea1ecc5f78e309cc73a544e18e6317cd310662085709ed73cc47b54f8b9f160b147274bdb87422f6a7aaccb11ea9322e64585709f6b0e541d28d350ae13dde103817f03ed2a6654c8f769eab3c547aa4fb38366363a59dc217151539e61028e7894af295c59d4fb18b0612242a78b4a9b97084c5454d6195b238545924ba385762e8a6edcbd31bb635846e54b6b8afa14d42698b6b14be180c70d4ce98b0606cc64d4f6f9ede1602752cea510f633a27d7c58102022db2581c575089a0dec5814fad95aa391a621c54b1ec931066208c429ccf03ac7334fab8afa14cc7874fa995423c727d3cc051a693e9657e85829f4715fc7158d9a9ef715c450189ff0a2e0bf47bd4db38b0205fc6d94fa191ba12d446f4bf190f615e46648ccb17e237627acc2911eb13e7e0ab8bd69eaf02bc01880aa954b15e41098aa495d703ac6568aeb051215f42698f56978b2f442a78bc49f3b081c0bd8e849f3703c45ac4f998eca301c7ca4f979ae63b9a775c4371dd615c25eecae914663612755ceab15b92bb66568bd105422d2a746c57d08b23a324ddc9bb136e160c11c8aec9993332443d888699772b5465d4c478afa11642828c469ddb3bb45244cfd99fa2f727cac76d1dc9311e623857c9f2706142c04b8b971615f262ac395074a31542b84f9181ea3152700c56f042e38027c7c1471b812a9e2bf82c5044e2a9c0698d9b0af12a9e0398aad178538c63e087d493af27344eb4c6f86ea31ba5dfcbbf1c6127262bc82351c5630344e48aa69f1b1ddc3bc83d307b2163a550c0750ad92b2e5658f86983b30742c04c3387de30ca60ec29b02fa307252bca5706a62a827c5cbd1057e30ca7c3c581052a3e1a7c4c581030a2db27c3c18516b92f362b983e7176529be22c8a5e988f30ec2f88c4699671e7477a4dcb9d123bca5f3ce8917ce372a65bc2ad034e0afc1554ad980ea15b2792cdb50f3a2b7456a8f2515b215cc65b8cb31d2a372c5378bcc9f0b2f6476c49e78a2e30aa7c1c571086e2c727bfc7790eee1f1c3e48e9508362fa26a9ced91aa62d72618c36f1ef531062fc8c4097bf28d45b484b714bd32962bf829504623292517ca2f13ee2a5c0ad4a2f952e056264bcc97145e2f7a5ddc58101f639a27b0c0750ad936966d285809a2730146894da58ada06dc6c785789743283c50585711b0a0bfc5d04af386060f145794c4d891237842bd49db93aa276c6264af195e236926f7cc3b1bde2e0c7b085709e87160c2478f4297532ea45dd857f051203c47a74ba9975230c42bd857d084610a47bf85830a6630946568d310af138460c78e109eff2eec2bf8f7f0af12ea62b681b71b1e15e271cc5171c7130c661881850af12a7654e85829863385459182050ad92be611e8af8977738545dd8579193b06145a24a9d846206340c78a9d19392eee0788583177615f41448c3115d606142bc4c31986238542b68d050222044c67e857308522c8c102857b1e5e37242bc4c31885215d46188ba91c2a15ec2b68de10af12eee2c1842909a62eec7c189e7036e38540788149026e04440898cfd03e6084c2bc4bbb8aea15345dd85729f07) (q (ReplayFast.packedGroup 6 0x3bd455b8f55196235cc6428b1f10de2f3c58b8e6f06fe3ddc75188bf1bb21ed446b8b4719aa33d445a8ef510de3d5458b88bf0af614dc5078a131956343c57b88e7124e232c66c894d16f133d667a8a0b05fe395c4a68c53163a0a444938b7b1dd221ec54f88e7197232f47208efe99eb15ec2b9853719ea297a587ca73045608b470e8b45193e373c5ac89f51c661f7c62b857b1a5a30147988765157e301c7a6818517322e946e4822912da089c4998cad116a2a641098c5f161e36b42b9879d0a6e2a4c68b8f5317a215342a58a7b0f6a232c2b686cd040e023c1008e45011204e46b48eb110ce319c5b087510de638045ce8e4f0f4e1b74773887b17e23bd45388ae5168e21bc5e78b171d4622fc46a88d119aa33e459e8751116a15ec5068cab129a314c4718bf71ded2cf672b8b3d141e32ac7788d0f11de249c7294b3d980e1d4477a886f162e22fc09c8e331cae297c67582ff167a25346298b1d15020a444938ab91dd22de2539c22b045a38740c28b2296f324cc46888e315022de46fb8a731a8e33b47618e95153d3bde65d8ecd006a064c36e888f1bb633ac76f8b3d19da3bda5a2c185045608b470e8b23160a34b45d28c570af60614115822d1c3a372454c8c5f1e9a2d146d685bd022615cc6e7853715d23ae4588808d0ad92c465888f3118022f646294b45968a052454b8f4d160a34b45d28c570af60614115822d1c3a37241098c5f0ada02345b18d2303e52d8e5ac8b67072a2aa457981f3155a29842b9853716c638347594b45830a08ac1168e1d042615b404681371a4607ca696c22b045a387410981851a5a2ab40f94c579772084c0c28c57045a38745a44c5797722a64109818518ae03fc70e8b489c03014c0a58035015534b6109856f00a600d46964f2b830a0a6c7954a99953201d42b64a99953215bc10980531a5a00d47008213030a07dc0f98aad194202242b64a998bae084c0c28b490af62a640c28213169222d42bd81f31a4606d40db8b4512da07dc7a68ad111de0a243a88ad715ba15c41438867050a0a045c185d7174a317c3b28f99180e2d9c7db8cc31c3236b408885bd1ade15cc3ce8a61173214dc2b68d730f4e3ae47248cc7171e0a243a88ad715ba15c47cc87651f6e330c14388671ae6331c3d3857b0ada317c5d28b010a6e348c0c28c07116a06d40db896d050a0a045c185d704260c743668afd14b632ec61a845316ee2f442a6854b10f62da453d87b511962dec7668f1915c2376473d886f168e220c75188d519aa2cd4499894d16ba289c52782ff192a38146878ef8949f11d45278e09111e29b40c8804b1dc538263da8edf117e33e44688e2115722de470488e31c8223747568eaf1dd233ac0e78edb13d2049c09c8cb5189602c436e4a2788ee289c5488e051a1e2e5c49381931da52e3e5c78c9119c62ba44938bdd1d6a15cc2b888911cae11cc1b48a3b18823a6a75acc010fbe2d647738e330272023c0448dd91d6a1b345cb86f3168e32ec01a8b770dba29247aa8ba110de354c4a68a7f05323ba443d8ceb10ce39b45678b171d9d3006223839518013866109818503e6348c62f8b67036a06dc0fb8f4d16922b4414485710bae2e942b98b631c320a242b8875115ae3e6460387650d9a32ec768856d0f3a2ddc0c28213169215ec2b98add1f6e330c143886717c6331c72488b503e6348c0fb88ef050a0a0418f831d13da15cc0c28213169215ec18f8ba50a6e07cc6918c5f16ce06d40db81f71e9a2b445a282890ae20a1c5c185d7088e0e5453c8f2f15462bcc600855f08ae291c53f8bdf16d2294458d84b116622a445958a890772322c5bf8caf18ee2e5a4f6c7df16b22c3c4f68ee7149202240a5814d1dd22d846ec886f0de61b745a38f771eaa2c5c5e78f09117e334446b88e71c422ae46c3818504262d2445a88bf11ae239c66888ef1c422ae4144857118be2e942bd8b4512da0bfc17e8afd1a1e249c6fb8dd49b0f2c744938df71b0d386670c857b0ae614dc5058eb914663ad41f38bad14c20c141cb8b0f195e296454b8a3d18ed38660c2856d1c921b3410981f31a46386462f8b67169215ec0db8b4512da07dc7a688ef05121d442b8828710ce0a1414085d7174a15cc29b8ae918023ed46a98b59129a29fc14c8e33126622d456b8add1f321d947db8cc3180e32ec7688be3198e1e745bb8b7b1e3237645a38ba5036e2e3c493857b0ae614dc5748b67042630041cb8fb51d6a324c6048e0c99271f7c5ac8b0f13da28341818c931492357c0a58b611cae3c3458f8401025e21bc15c86dd15121ed46278f771982381c6b34b639c6610dc5b14e19952e111c5874d87830a2d144b68dd5929a29fc4998d46974b160c15f8ba49f773d347dd8b010af614dc6e84a7f830a2cd46918213030a07ca5ccc10116e933d618f8eb498bf084c0c2857f02e60a541138c5f19ea27345cc4cf5809615fc162829502e6089c67a8cf1030a084c53f856f1baa361c2b7821303ca02e40ef8e191559361e6c38e2d154e15b26c3cd87189129fe109857f030a0b1453f8f5d044e366c544829513b231ec2bb8c551b7a2af42bd804b14d605cc62f8c491db2090c2b88ce91b0a0f141e0856d08ae2e1c5538f1b18122da429b857298f706142bf8173044e317c14a8c9f18923e1c1228c7b1b9d2766109804b0afe) (ReplayFast.packedGroup 6 0x2b1c269845d1f5614d470d89251e3e25342ae855f11de1d4c56b85810ae203ac6be88671e520f9c2b687dd11960a6c6c78fb318c206147848c47034606dc7508f8112da37bc57689e11e1a22d436e86cd15a62b347278e631f4e37645c08b4711aa333c7098cbf1c42111c47388dd1f4237b45f08bab039e295c68184351919364e2c0857101d639a42bc4d419a823d22563c5810ae203ac2be8e690af13c7e2bc85811e3e15ec0d18d8f0ad93c7e2bc857f1e3e15b46c785809e5315b45218f290af1290e2c08a430af615b40d18d8f0af1290e2c08a431e6215e2521ca430ada16042b880eb158e15ec6c98578958f16042b68a43158e08d42bc8c61938a2ab46c74ac78b0215c478485789b27068c7c38213030a3d6c6c94a43948615ec2b685810346363c2bc4a438b023c2c1f3857f0aea15b45218deb0af1290e2be8f811b1e15e27a8c6cd1ea12cee0348b3a9e1716042b685830366363c2bc4e77858a15e46388173042600dc73b4ccf9196334c66788d516ae22d45c04bab97563e847854e359e7215ea76dc4b91db63d52785cf0b1c693c7e0d981b71e5d2c561098b1493b71ef456f89db1da133f60d981b718512a165058a0d1cad26f64de89bf15092a2e0e98a8a966715ec1028da7165a2cca545ca8b00de33f2682cd050b0203f407c856d155a363c2bc4df3858a03ac2b8836f086e2a3c29a83e71be63c7c5318cfb14862b1c5d985171916089c51f8c6114be097c62d4c438b06134c6214d058ada34142b885810af23cc42bd81a31b1d34165bf8d050ada308c50885830a6a0f9c4b686cd1ad235f42bc8d0b0b02061414d8aeb129a39a460e8e81124a219c4778d8d036e3a8455681b103461b745b98e990af622d4798857f0fba388c6e187531d1a3aa47458e4f11963c345668e631f4e37645c08b4711aa33547098cbf060628a2599cda7166638e2682ca110ada15d468285790b060f9c6368571053e16040c28f3116ba15ec7ad8dae9e9f32247a74d058af215d4508858307ce15b46368579042615b4685829f0b0206147848b731eb62ab40f94c6d8afe3e046c78580989b160c2a78c4d0b023c246568f6496d7160c2a68b6a9e0b3dac68a8f050af5311e5ae8e8116be32b462349db938e3bca508ca110b012fa66ff8c08942315b46dc85789d172b547728753178e145c7458a111e19290e21b851706de321a526cc2d16253c1670a8f04990f321c5268a42960b160c2a58e6a9bd716047b58e689847308c2b74b218b06134c5904c5b88b213ba590cb21188536be1098d19830a2d2278ec2051a52061478e4ea59d4a22fa7dec76d1f7928465068a111a3139be1f385829f4f1ed47d34e6397ce2e746cb8d7d0ae21d4456f8e629b2f3b446cb4f09830a350a76fcedf1e11365e3da87bd1b2e39ba572cae51b5d2e064378b809f4f3b447d34b779da22dda5c0cf7717013a462c082871d2132de2c18dc51e5d349e6938cb69cc71ed43de85751e3239bc7318d978f3a3b3254cc86f1c423ddc54c4b6b8b06134c7b44a15941a284450a8b6a9d4706cc0fe4d9d8eca3e5c5f28d9c97d70f145f54bdf97be2caa6d7cacf1b5e3a8a7d3c7bd149126d65f688cb11a126e62c089b9136a03b47d34c0d8af20a546064e319c621e7c6b94d438b020a6c76c4e6d90de39b260fc2ad183d279e4f3857c954715c421b8aa298a73d340fb4bcf90e22f3a770c57707ce2dba4e2cf311a1615c26dacdb51d9a27147704c999a522f52547ca8f193215c2542ca850af13a4e56a8f990ea53d866038ccd1d993e5e3b28f969533239c46a8b819d4621ec4414b4d8ade086c5a64e1d9c3a06141098aa1169138765508213030a15b46048e1d0ae215b409d8ba517022a840c2857b1b92317c7be80f11532084c2b983e70a6e3d8474985bd022a3cbc61a8ed71776314c7d38421083a109c5e88bd91a8600ac6cb8d17195e316c5bf8deb076a0ee45828a8917d2276c6364e9398be06141098a991c3a2e04550857b174a37242b685731ec214dc1f3857102763df40788e931a0a04dc54b814516ce371c2b68e1d0ae206140158c0f036a327c0458fa8981f38742b880f11f4d371e6e38c0f18b632bc5d78d23036606c47978c35172e34dc7ac81f71c9210742138bd116fe08fc1208209179a0ee42c6812f17d207ac5834d239542061410981f29ec306d40f94b819c3a15c4722856c9c3b2a6470e8b811ec2348c109818503e53a4e161814d05323a4a70ec213030a08ac1168e1d168a327c6e78c0514e62e6436e80351c02319c043856c9733317c115822d1c3a06145a28c9f180a2e6462b857b1a5a373c5398f31161e111c1ca8af3177a2d9c5d28dc9044e24cc1148cad0ae61d9455f8f9717ce32cc6618447072a2aa45798c071e9a29844b688b50af614dc7978ef11dae2d2c477855d129a2e742a588cb0ada1b341038867198e3004717831f1f7530066008e571a1e115c4938b69096221ec68d8ccb16fe2d1c6338a1d010e1d443798adf156e2b1478c886f15ca3b12587cc570af608ac1168e1d168a327c6e78c0514e63cc43b28abf161e052c36e8f9717ce32cc661814d028a2a5c5ac89f51c661f7c0c28c5f16ce301c7a68b9914c22e946e4822912da089c65688b5153215b43668207011e0804722808910ce319c3a886f30ae61e7456d8b7f15be))))) (q (q (q (ReplayFast.packedGroup 6 0x2f8a51fc3a3147d342e68585809e133c242c04b4396861602501ca0313fd3d8e2c183df1ec536766ce8be515212ffe1e183c717fd3b762488edc978f2f1c7494f7982e6084c7bc4c038f4e32ec5484bb19af6382a610c21b00fa30825abc8cb16ae3542716c56f16c238b40a38bb118052a965528e2a947f0e8462a8cb70afd315614a8c549e130a541138ed89e4b3c946ba8ac4982f2cbc2bf4f9f85323e7a68ec5830a96134c299848916952fce2bd853317e52b2e5528295030a2b2c5a18a189a0b05cc4e64a19842628626a0cadf0f79284e50983df1a8130f60688c749dd7110c5a84d259efe2f4a647c575064e10446474efb8aea0f7c2a68efb1a4935061bf844d1a812a463de8eec9c3f2e242be4e0f9c1e249259ccb571b11360e7988752954b15e414f8037030e2a92581cb030ae93b0e46889bd1d8d2ec64a0894317623b0c13580bb1b05346610d8d1899b7336c56e4d0b830a06fc0de8f6e9a9306dc2448d4896070fc45814d83817a16325a1c0ff16e53c766fb8ce1171224d2707cb291c1d3a4e6b48e9298873edc6e64deb97fa29da5dcc187155929d67748a7517c12a0e5418ad49ab739840d98d5a9ae3105c6b84b4d8ade01a45a64a8395063e52542c8d1150a3b1a5e3cad315062f1a730ce610afa2ee46f58578977315e4730857d177215ea630cbfd14ed337e6708df7165224ca772c9291dc935966b28cde9bef37dc66f4ee59bee24ea618c8d711d1334e46a8cd2998723544744add95ba330a55fcabf19852f2e4b68bca96b725b45ad4bfd92da2ff25dccbb90b0131d65e88c7493ff27fc6184ab795be2ada7cfc2c31f3d36666cc857e9b6336c42c04a079406281a572cae50af12b7e56a8ade9cc339842c04bc7978e3b9273ccb4719a139867858e611cf215e46308db90af131862c183e71c4615fc11a8c609cf33c2c73c8579030a310c730823b047a15ec0d58f1d0af1310e62181b71b1939e62bd82051cc232b473c856f1e1615fc14b8231046a089c7ad8b430b0614d47b88579030a360c0fb80fd1a162ce470f8e810ae22a44775836f1c7230f468284551a3a109420f8c169cc3398478485789cc315c47308f310af139862b88e611e1615ec1028a3f1ef6307c6d38c891cc22e347bd4c89988606dc6448d0d030a15e27bdca3f0af615c421b836f1ef63c2c5908a3f0af615c421b836f1ef6145c7308b9b1716115422c8e75176634ac6a981850af1354e6458d53053615e2590c5831642310c2698a65036e2a2c5994c8b9916289470b4a3f9cc228fc2bd8c1f03463c2c2bd85711b4e15fc1028b2d1e9e03e45454a3f8af615fc14b8571086e0dbc7bd85171cc228fc2c18f23030a15e2791cf2316ba28946f94a3f8afe2d0c14b85710a2e0dbc21b8b9b176634ac51f81850af128fe7918c8b144a28fc537857f052e0dbc5cd8a951bca279a73cce611e16055473c89c51c2234542c183e71c4615fc06a8aeb030a15e2575caeb16ca39ac7158bc513a235142bc4d15938a3844730815500d2345411d823d15f22e540268ca31a8615e410d80391e76302a6a1c1850af134564e28d151a8615e268ac1850af127162b88e791e6215e273cce790af539862ba83dd1e1639844e285751a2a15bc2228f0b1cc215441028579030a34146a68c4319f606dc56081fc938b15ec7118db90af1353610281ab1a9a07f470a8ac09a2b3c2c2ba8e6107ba34547118579030a35144e281bf037a2be47904d15967615ea730c5751e1615fc2bc81851cc215bc68a857b0a7a3cc42b88fb10aea15fc2bc8e610ade34542bd8f6b1f113ec62c18aeb1f6134562228185052e0f747858d15088a0f741188f051f0d34562c1854f0a6a33ec68a8b5d1eb632b46f08c3499f7160c70a83410686378467d4e61830a3c2c034821b169215ec79885711cc2313267dccfb1ec9307e2c181ab183d3c2e2c0856d1e16327411a8a430af631842bc4a43948616045508578993b290c2c0857f193a3cac2bd856d1cd215f479c85711b5e15d4688811118c215e26d7c3e70afe3e046c785789cd315e4521858101f639a2550caa11b5d3cae0d185810ada363c2bc4c9d8b02290c2c18c9d0af13c2e7858f2b158e0dbc21b8ad90a2e2ea47bd8a4d0b0215b45218ddd0af12936526857a97532ea4521856d0276160454e829700ea3cac5638f0b01f608146d38c6b020631625d4ca430b022ea47958ac70a2e3c2c1b7843715b215ec5898aeb1a0a37fc5468c2c953b290c2b68ac715b216042bf8f390af637742bc4f0b948616047858a9d1a653c2e5638a430ada2b642c0857f1e7215ec6ee8578958f15c42bc8f090b0132765508c9c95b32b642bd8deb0af12b662b68a4315b2372c2bc4f2b8b02290c795857b15b236bc2bc4f2b8b023cac79885789e571604521857d0ae20a247958578948715e452185810ada3cc4563857a948716045218f0b183a08d41198e76983b15c478485789e173c2c60e857b1c7e15e260ec5810ada3c2c60e8bd50afe01cc0378d131e7130767858571183a15e2785cf0b0af12e362bd8205034608a41568b8d1a4e04647518f4b1a0e059c0e88c729e173c2c2bd856d0b022b1e0d18d8e97732ee40d18e6901f23c72785c5811e163cc42bc4d93957e330c3ce8a929e1715b42c08f0b0af6068c6c785789e1715e47858d930afe) (ReplayFast.packedGroup 6 0x15c42b785790b02282c6dc85829df7367c5e18b5b0afa15e42c08e1d1df5282e2bc85811b72367c6f58bc3141615e42c08ddd0af614dc0c28f1b0a9a0f7c226821306fe01d46c58c350afa2c7c2bc8581030a01d408080ff14312c7e5b38b1f18120c0c1828a5f1d7a2bf25e1c57f1786367c6f5857915f60f7c2bf81731f7a160414a8185089a2d0c7848c5f044e2d442b84b438af216046ee857b1bd62bec7de81850afe0a545a1857d194230b41b68cad1b6231e4799857097872f0c2b74fbd8af215fc6f58afb178616042bc81850afe0a545a18fbd185a2db27dec5790b0206142bf8295168601d47de8b5f020228627dec5790b0237742bd8537030a3c6c6f587650dba3e5c74f8fbd1b3e15bc45a82130afe0a545a1893517de01d42be8925194232b47b188cb185a3a0479985710ea636cc22e8ccd10ce30ec7398c0911de1b345288ec110f6271c7538f0d1cae331c55b879d19963c6477a8e7b17023cfc6bf8f1719b238847648ec71dde36544688bb0978716042bc8185052a2d0c6508233178606d46064afb842616046ee81850afe0a545a180750b062bec0d98d4f04620aec7d78ba313ca32945598d0903fe326c4f980db048a08245df4f338afa15e42c08ddd1e6615ea616c5790b02061403a8c2c994315e42c08185052a2d0c03a8f87185b040450c4ad1884e0e841d18cb696ef1e745bb4d819b0215ea7cac7650ea233343ef8ad70ae2301c7ca879d1491367e2c08d9f1b7215e26cfc5750b0201d42bc81851b3e04ec6c78ad1036a30b46508f3c985b16042bc8185185a367c07885831efa3e6c6d0857b0a6e3c6c5a5857507ce2c1470e857d08ba3d7c4998e3b142a01d45918cff1d82395c3668f330ea63eac5c48867124a150c714855d0abe232c47788b51bd61d946c9856f0dba3e5c6218cc71d0e35046ec887b1cf62b3c6688f171afe36dc6ba8acc9ebf3d7c27a8c3a9b4337742c04d9f8ae230b42c085790aea367c70e8f389b3f16042bc8ddd0af530b62c08579030a15d403a857f052a30b409d80f11db208cc6cf8da11821367e2bf8c2d0af216046cf857d0b0606146858f1b1f36309c6ee8580984f0a5476c8cad0aea03c403a853707ce309c740845d18762d2c52a8d390abe10a4210823302762d0c2b78f030b0601d457a8ca716453c0e7bc8f0304263d74591802b0ab230247398f0718d22c9c7608a51063a2ad46228c18985b15e42c085751c3a3e6c2b884370b06342c2be836f1e66280c6164d0b8b0215e46ee857a9ddb00ac7154f9b8aea160403a8f9b0ae23bb42c181150af2342c2bf8ba51bba38d2776cdeb0b0215d403a8f9b0eca1d4456b8571180e3e5477687df190e2d64719813d027215e40c28e7115ce38e42bd88b51e722cd45af893305220a645bd8b6115c636e41098ee91bee302458e89269bef15d42c0829916b204f4738829116f637dc5ea88669bef1f7c2ba85811f361d4456b8f951c9e310c7738e370f3a23bc3da8b811cf237dc7108d891d4a2f4c65d8ecc9c7316046ee857895cf16042bc818500ea15d46438f9b0ae215fc59a8f870afa32b45738f330af52b9e2c08185052a01d459a8b4315ce298471c4b1d8af615c42698b1d1b4a3b0417f8d0e990f160403a80ff020215e40c28a189c7315f429a858100ea3e6c2b88b5916ba38cc6568e39190e115472c4cd79e7e28346614c318952232a668c8b5159e33442bd4cef916a15ec6778c311c42335c7218eee99a333447638ec91bee2fb47264db7970a36dc70f4f618ae21d447b04afb8b06160408a823115f60a544dd81bb1edd3aae3da8eab0aea1d946928dda9987232c45a857b1aa2330c7618caa9ddb1ed47764d7799a62a1c5c489351aed3bb63ce8d3c9e7f22d45c08d7f150b22d42bd8d5119862a145c24d4b8ae20bfc1e28d4b1e7e15c24edc9db1dd9271e7688adf138e35ac7794eab8eca33347558f751b69276e4ed8d6b13e12a6e2bf829515353cfe17f8f3e9b030f7c29b8d809d93232c76f8f171bee38845ab8cc3116a3b225a8c57f0aea2d446378bd104be318a6f3cde716aa377c5b883c5152e28126f5c5790b0237ac2ba8e611c8a15c46ad85831aca15ec5dd8d310afa32b47994e1f9aa238846fbce131bed37ae2c08deb1ab6160c1ef8d650af6387c56585809c3f15fc6e181b71b1e15e26f5c57d177615e24dacd89136a30c26b2c5811aca06142bc4d6580ea081459149db8dba2b4c4ed856e9ec7160c2a78f62990f15f41b78b1d0a2e0bfc6434b5b8a0e31ba685c23115f60a546854acb81f62b2c2bc4df79d1e37dc5ad4f11968e23446a88e131c163c447728d6496b7334c5ad8dea9acb3bbc6b289331652387a6b2cd6518c13bbe7778ce1179629dc5fe8cd3150e383c6bb4c619796334c6304d979d1e334a707ce0f124d2afe5498abe9d3f3edc55f4fbd9f7a3eda524cb771491336e3ce8cda9dbb3b742c14ea5979e3a92668ccd11cca3a7a785cf8d09763a9a562cb29126635da566cacd178e3e9c56287df1e161d926a0cd69178e32cc6e687b5159a35046cb8f7f1e313d5677a8f5510e23302505ca0b14252a0e6b48a831d253ef67cb8be71f792a1e4a38a8696b725145ad4cd3928a2a1a7bbc8711eed2f2e4a68bca9e2f3c5c6694e9f9d3e334a5a3cb4719a5334674f8cd095bf2b7c5f14ed19da2)) (q (ReplayFast.packedGroup 6 0x27e44fb89fc9e0f3c1c2b64f99963e39847cc4bfd97fa27ec5e54b35966a16024eac9d50ad93d7e27b8f5e93a715b44e985829a5f34bc2c04b7396e616025edc57717b6160a73fce7f167e160a7c5c2bf1f16160a74bcb1f1d2d304e58f8c12943b063c50e4b7583162dd2666cccd0ad93cd679a85829dc32c7c7704e5b963e396a67bcb1f19ee160a5e4cb1f179130be58f8c2f0b052dbe58f8b6e942b28542c14e478ada391c2c14ac99ae62b246644d299d4a3c425fac1b1034615e45fa856d00d206cc03a85770afe07c42c0856f088a34a470a89cf16e62a3c68f8b250ae210dc2b94bf58ada15e42bd81b3036e2fd45848dc30afa29dc034856f088a01d470a89b90ae23b842b94a779a5215b2609c577086e304a5fecbfd14ed2fd65258576963f2c7c2b64abf8f3a15cc7308765157d2a4e3ce85731cc21d945494bfd93f62ff279bcf370b052ffe79b85829e9b160c1e28f4d0a662ffc5fa4ec19d82160a589cb130b053dce7b985829c07380c2c14f459e8a160a5f9cbf30b052c0e58185829a9335242c14ee19dc2160a6b0cd610b053eae7d585829a4334842c14de99bd2160a796cf2d0b05282650485829be337c42c14dc59b8a160a6e8cdd10b05329e653858296172c2c2c14b019602160a592cb250b052a6e2a1858297f713642c14c6389be160a61cc5210b052abe557858297d3151c2c14bdf891e160a5dbc4d30b0530ae26d85829e1714d42c14f8f8aba160a51ac55f0b0533fe2ff85829b7713842c14f379e6e392c58085729e6f3cdc525844716de15ca79bc3e70ae53a0e5568e829d8315f426985330a2e3b0479b8dba962b2c5410981f71b9233fc51a49fb8b0215e46dc856c94933d043b287dd19762922589c57d0a2e2c4a5edc3f317b52dd607a8b7493fb27f44fd8f8e9a0b15e414a8d04943b03d40398a1c978f15bc36f8c83178d330e5ab8cc29d4f3a9c78584b71f193c2e7538f0a949715cc58f856c94a329445258c2a97ff2ffc2bd845b176e2f7a69dcd3b17d211d2619cc330b052dce14a8b729e872c7c2b94c339ee630ca712c5830a6637147124e619cc215b2776c1a31b1d3dce2bc8f731dda15bc7a18577088a30e42bc854d0afe15b42fe8c6317f60e942c082951eb62d72631cc391e8617f4776856f19ca15dc631857915363ecc2b68b150af614cc6148dc5195215ca7a1cc63187215e454d8fb30ada17f47a185811bba15ec78d85331849318e2be8581187215e42a78213153615342bf817317a20a540c282271cbe318c4eb81a319fa15ec29b8572987315e42a782130a9a15fc0b98bd10b020a540c28c71187215f41138e5f18c62cd44eb4c398b0215e4109854d0ada15fc5e88d8f036a06c461c89c91a52366c4ee8f869873153c2c0854d0ada15e46c781a30af606c40da857f18e22dfc0c2821302e60a544e68c390a3e148c776856f153615242a28bd11b462c8c7248f4d194e11747608b35154a145c69c8dfd17223c9a552c5711db2347c7ac8aa51b623a0463c8d39187611346578b9114a211d452f8a23182a27bc0f781ed033e297463a81a11cba03445d38d59028228bc5eb8b92982b076c53e8c1514a613046738abb09992cd60c2857f166a089c4e58d9a9ddb16047768bd10a9e15342bf857902e63b541098295030a31c45cf8e2b1f46318c4eb89cb16b93bb65e8854f0a9a15fc2bc81731daa160414a8e5f030a2e7c7154a9b9536160276ac1b51da92a6e2bc818517a215342a78579195a2a6c72f8d9b0afe0a540b9821318e2275c5ae89cb93ba272c5564e5d8ae215b42bf8e5d1dda27ac62e89e318c9380e2bb855d0876380a753c4b109663a9a76fce6d116a15ec4658d7f1dbe3c5c66b8ec71c4223446778ab91dde33ac70588dd11be3ab45d587791db52cee59d88b500d215e45c08a879b46219a7d9c5790ada3ecc2c04e61963e39842bb4df9936a37e27c1c57105fe3e0a7ccc5710ea22b5c7cc8c070eca1f7465d8fa6958b334c5628a86977321ec5724f618eca3d827a2cb1f0aee111c7a28bd493b72d5c66b4ccd963e15dc73087650ea61b746668f970ae21f744ed4cd79afe232c66b49db8f6a276a4e9cb1f0aee0e5421b8f4503e927560f781db13aa274c04b4b4f969e15ea69fcd3f17722c8a58fc5810af22c7c6dc8582963f160458f85791bba15ec5e181851b3e0f7c2a68f7d1e3614dc6dc8c34963f15e42c08185163e3a742b88d9f17863af45ad857d081e15e42c08ddd0af60dfc0c2807507be153429b8d571df60e546e98de29df73bec5b3810101fe286277dc5711d7a3bec6cf8bc30a9a0f7c58f85791bd637ec5da8a9716fe3aec6108a169d3b3a742c14ebd963e15e42c081851d7a3a742c14ebd963e15e42c081851d3a15c42bc85811bba15ec29b81851e36367c5e1854d07be084c6f5837f00ea362c2be8ebd16ce302470e8a0b08862c2c5688a791b522f0464b83bd143e104c6c28b2b096228b2505cdeb0b0215e40c28bc31bba15ec78d8d9f07be15346c5857d1d7a2d9c1bf8571141601d41098537186a34046c08de71cae1d943a88ad71f323edc60386df199a3b445f78b771e32219c7ca8e6d0fbe38743d98e9f198a376459a8933124e1e747668bd311de2f3c6684ebd8af216040c28075020203fc50c4b1f8ae215e42c0856f163e3bec6dc8582963f) (q (ReplayFast.packedGroup 6 0x1ecc6b48cdb0aee15d42c0844511de1f745ab8a01073615e40c28f31042636346c18f1b0eca32cc7188b0306f63b9c66288cb17d62fc46558aab1b7e2b4c2bf8ab11e122a625abc5770aea2d5c1a1839d182615ca5abc56d0afa22d42bd87b31ad2336c2ba858111de1f746e28b570af2061479882131b1a360c3b28bf5196638c45ea8ee7198a219c5f88aab15a615fc6388d05044e0a547c38f09166a272c5868a9903aa35ec54288cb15612b4e2bb83410af615d47b98fa516963bf42b94aab8aea304c2b94b57872a15da506ceed0ad9330e6618a0d16ad3cde6dc8f369e8336e47a04f8d9b723d025f9cdb91e813a866dc8ea09a7b36e469e4ea79b723a9c5f98f8c9e9b36e47a64da59b72369256dcdb915b53c466dc8f109b7736e46dd4eeb9b723baa5ffcdb917fd280e6dc8a02986736e46194b139b722c4a5edcdb917b538966dc8e249ee736e47b94e039b72380a79acdb91e693d166dc8f449dbf36e476f49d39b72274a76ecdb91db928fe6dc8a3e9a3b36e468e4b039b722c0a6a4cdb91a912c166dc8b0496d736e45b54cb79b7232da770cdb91dc135866dc8d609f5736e47d54f699b723da258ccdb91631281e6dc8a069daf36e476b4f719b723dc25a5cdb916953d266dc8f490b0533de6dc8cf69a4336e46904f2f9b723cba796cdb91e593db66dc8f6c985f36e46174e299b7238a2504cdb9141137c66dc8df09b8b36e46e24dd19b7237426c5cdb91b15370e6dc8dc29ecf36e47b34ca79b72329a585cdb916152c066dc8b00953736e454d4bfb9b722fea631cdb918c530e66dc8c389f4b36e47d24efd9b723bf2557cdb9155d2fa66dc8be8961336e45844bdf9b722f7a5dbcdb9176d30ae6dc8c2a9c4f36e47134f0b9b723c2a61acdb918693e3e6dc8f8e946b36e451a4cff9b7233fa737cdb91cdd2736015856c9ea33d442b64d8395aa360c7494cab91ba32ac5c281cd139a0f045554f979f2e360c5694ee59dca3c746bb8bfc936b26d459c857a95331d4456a8571197615cc5f78ae3180e27c26cec7b51b3937366e685731cc23a4a6dccdb90b012ac62bf857d124e2ac4709886715322ca25a0c57507ba110c2b88b6f1c2a2d0473f8c530aea0f746a58c8f18fd36e62b68db90af13d062c08f310eca301c52587511e823a7c3ee89fd15ae32cc7688ee7198a15b464185730f3a39bc77e8437154629244778f9d1a8a38dc0c280690436219c0db8c53169239b468b88b517723e0c72b8e79124e384c6f48e5710ce16044778f3114960e545248b01086e3bf43b287dd180e2f2476b8c631c961b3436f8cb11e2a3a944da8e2119be33cc43d8cea9bd337a42b680690b02061410d8b49116a3e744338bb91d0a082477e8e6f1a8a06dc7b68c531ce223bc1ca8f310aea3a8454b8af315ee3a3c52f8933169e30da750c56d0b02363c75087651b2615d40da81b114961f740c28e850412132475f886700d239c47cf8de919061ed477688b5036e084c4778cff0dbe2f9c7cb8b9d1dce37642b9879d1dfa27e47168f3d0ae21d447cc8aa31ec2301c75c8b3b1cda395c73c8f83124e2dec7098d2f044e24cc66e86cd17fa29c46fc8cd296f71ed42ba88ef16f62f4c75289b51c422ae466f8cf30d9a2a7a4fcc5730ada01a42c08d8f1d421b7c7cb8be7173a1d946c98575036a06c452587dd1dce37646f4821313f2061474282091d7e219c7cf8c830f6a3bb445a81b711de28d47c78cff0afa24947608a031c46329c3a98d1f1eb2232c75386cd1e4a3ba45388b3b1a5137e67528df89f0715c45db8f831a1d3cf64dc8f3c9d8315b42c081851d0a13246c78ea11d7e01a40db82131dda2a5c1ca856d19fe15f47608e271b163e4c22e851705fe288469d4a97836a06c469e87b50aea16047988c070eca292c3ee8185034622d42e7856d11de28d47c78a97088e110475d856f0dbe00d40348ebf1bd23a147cf8be71f2e2ab4738886713f208245ce8e4f14ea3b9c3668e3716762a142b7806916a63e7c6418ebb006a1b7c0c288b50ae61e7479c89b9180a1d446978a711b822dec5788ea505722a7c677893302e6034c7284d3d8b023cc4603876514961f742b68d3d088e1b7c7cb8f511f4d34f63da85750b023cc460383950eca292c3ee81850ada3a4c7d389fd1a3e3d642b9879d1e7210dc69e89b916be35845718d3f053239c41048b7a9d1f3e7c02980691d1e2ef45b081471ead3a3e66e8bfd19a63a3c710887b13b53a0622e8d1f1d013e4e5db858117b213c42bc8d8f1dda3e4c0da81b10af6358c22e8d1f16be3a026b1c5810af23bb42bd8bb70ae2358c1b785729d033a0461d4cdf924e15f47728cdf158a2ff273cce791cca3c5a6ecccc51bb22a1c2bc4a49980e29226cbc8cb1d5e3542542cb811cf12d5e4658b5715093c1e18e8f06968f2d1c7328e789713354466cc9251c423364499857f0afa24945c48d9695b72c7c3ee8adb1c8e219a74bcb1f0aee111c7258e969b4b2c7c2bb8a35089233da501c57b1dfa2c7c2bb8e6f0ae210dc1ca857d1e6a280c22e8da50a2e0dbc7b3831d18fa0ffc5288a371915367658f87dd1cc21d946ce4eeb963e15dc73785751ee63baa5f9c4c517e52ca6493857d0afe24d45948d9693fb1d4465d4a4186fe29024fbcc5f0af9365e66e8d9717f934ee69d856c9d5715b47308eaa93f3) (ReplayFast.packedGroup 6 0x273463e49b391de15b466d8af30afa15cc62f86cd149615dc5018c050b0215ec7808925116a39843b289b3136e312474f8adb0fba3edc3ce8d731dce38dc5ea886717022d1c70982131b221b74039845d1c4e061479a8b4b0ea63aac7398ea5186226d44688e2119b23b9414a81731c163a046bd8c3d1d5d33367808ccc986730cc666c6cd199927362b68cdb0426317c5798573140627340398a610af616045258577180a15f46568bb718562fec4fb857f15de3c1c60d8173058a275453e8e5f16f92f562b6807317a931267308e929c5715fc14a8e2b1891366e66d857f058a084c2c08295030a2d2c65681f31b36272c5ae4b098aee2c24579857d1ad2370a62fc56d1dda1602579ccdb15e6317c2c04af395e615dc58f857295e715cc2b6858115e63bb42bd4af38f3a3984602844715e639bc61a87530ae22b542c08af30ae22c146568d34960b30142238af31cde30d42c08b05151e15b477e8abf15b62a4c3ce8b1f0fba39842c08af30ae2301422381851b9a3b9c71b8c2f063e3bb478d89b91b1e38bc5568dab17f2298450e8b6715fe374256ac7b5163e1f743b28ad5180530d661a837f08223d22547c56d11de2a4c3ce8b1f0fba1d4c2b88c051cc206143b28a8f18aa28fc4998f8f146a3bb44dc8d8f16be3a4455688671b223eb450e86dd1ae6064c773887b1592223c3668ede985f39bc582856d11de301473086cd1cde111c6178b1f0fba2bcc3a985710b0206143b28eed1e3626e469a8f091b1e3cbc556822b12662fe451a8d91143a32645b386dd16fe219c51c8e5710f63b7a579c56d11de301473084470b0206143b2839515e6274c2bd88b514961f747498fb714ce15cc3ce8e6f1dfa10dc7708da5185e2c046b984531ac20d0c1a08c6317be3b9c43d8ac91f4a2d2c76b88cb1536084c7a28b151b1e219c68781b51956249c69e8bb91e2235fc7638e571ae2375a57fcb7f15fd299e6028a670ae62c062238ee116020d0c74b49d38ae615b41028c05088e16040c281a313a5398673085729f4b3e945824c058ae6336c2b68c050afa2fcc2c081850ade01a45f3857f046a372c2bd8a031a9236446bc4be799b615b4602857d165e2c7c3ee8e6f17e632b436f8be70d9a2f1c659856f00d2320c6e5857b116a280c5828f8108ba232c7978b6b196e3da47a38d49146236741d18be90992219c72d8df515b930162b68bf3195a16040c2856f00d2089c2bf85731b9615ec6028efd1d422abc76b4d7999b615b40298aad1af13e7e7cf8cda95bb23bc5f38add15b63ce47d5875315be3b9c71b8b8117c22d1c5c44f818ada39bc2c081850ade086c03481f31f023a825f9c56d0b0206142b780690ae639bc5f9857d1eda34642bd8a031b923b647b982951d4215fa7b6ccdb17e615cc73785810ade3db42b6856f00d2372a7b6c57b14063db46a48bff0afd3db666d856d0ade36442be8f0b030a3db42bf829500a633c46248d799af2329c7414c4999b633c45564bf38ada2fcc2bf85810ade01a468c857b1a6a3122602c56d0ae616040c2856f00d215ec5578f2e97ff15b42b9857b1e5e15bc2c08069030a2aba5f9c56d19b616040c2856f00d23464784857b0ae22fcc62f4c358ada30d42bc85811dda15ea61ac56d186a15dc2c08b091ee62ffc2be8d8b036e363c2bc4bff97fe30d42bb858116123dcc60283950af215c469a8f531dfa15ca602cc0517b23b2c5618b7f186a15dc2c08f730af231c45208cad18c63cdc2b68c350aee1604602818517b23b2c5308e3d0ade01a450c89b91f1a15c279bcfa514c6160469a85711e6e15b42c08d8f036215bc79e8c489a6b15b46c78bf91a6931265f9857097ff15b42c081b71b1e15e2602c56d0b0230140da8d8f0af1301661a85771ee615e46028d6917fe3bf42b94bff969615b42c08d8f030a2d7c5fc857118c62ffa602c579180a30d42bb8c490add35a62b68581030a3c6a624c56d0b0201a4109818503e62d7c5fc8f8c980b15b42b78581030a15c41448d91180a3122765ce610ae530d658f857293ef336c7d28f6713ed31462bb8b1f0ae5336e66d8b1f0ae53d0e7a1856c99b7336c2b94dc99c4e06146e48d8b169615fc65682951db1336e2c0856d0af2336c776857a99b715b42bc8577030a336c2ba857118a215b42bc857700d23bf40c2857519b615c45848f73155e30d46568ecb1db131462b78f1b1e033bf42bc81851cc22c247b98c351e0232b476c8bd9052a15fc6288fa499b7336c730857299b7336c6b487dd0aea3a4c5718c070eca1ecc7a889f095c72b8c5f7857299b715b42ba85771612336c2be8f731e2615ec6b4856f00d23e5c7188aaf1b1615fc2c08e27186a32b476c82950af138c62c081850af13e5e66d8f13140615ca66dc5811e2622d42bd8d690dbe2f9c66d85770ade15d458487dd0af221ec7cb8cb31c623b9c6628e031c6e2b945a385730ada15ec79883950aea110c10d818500d22c247b98efd16de3a145578f53186a3bac5858c631b7628ac52d8f4114363e145614eeb8ada15d4584857b1dfa3dcc7a98eeb1b4a10dc1ca8185116a23bc2bf82951e1229145d08b41170a232c5588f4d187d3c4e2b68d690ade01a47894d698b0235a450685789ad315ec2bb8575072a3dcc5848d691412389460985729c4b0d0c1a08e249ad315b42be88b50af6)))) (q (q (ReplayFast.packedGroup 4 0x2a0c7808c431c9e3b9c71b8ed91a3a3c3c4658d8f155a2fe47ac8b7316961b747cf8b3b1d0a2d1c1048cd91cfa35425a5c8ef19b615b4525858118be15ec2b98a61195a3dc40c28af30afa15dc76c8d1d1b1e2ab45018bf916e628d47308f1b1f1e389c5a58a9b1d4e301422e8f0f177236e459b8582977338a479a875315ae1f743b28a831e02393c6218ee71c6e1ed436688b517722d1c66c8d9719863a243ce8f549db315b462f857314c22bcc2c08185140615fc14a8ed91eb608d450c4f7199b615dc7378af30afa389c6028f711ed23b746728a0717a2348458c8a8914ca2cbc6cc8f790afd32b62b98c5f15e6280c2c081850afa32b45db857f052a3b62714caf3140616040c2857d1c5232b45db857f052a3b62714c57b1c5215b42bd8af31e6a1d4c2be8a031c4e06142bb8c050fba39843b28f8f146a3c6c6c78a831e022d2c0da8e2b153632ec7538fa69c53336c5798f350aee39bc2be8e27180a38a46728c331b8a352460b4a618ada317c5798573140615ec2c08185149615dc6028a611b222874666857d1e6a3cb45fd8e96999b3c6c6664a1d8ada16040398185042628740db81f2943b15b42c08c5f15e615cc5018a1d00e629842bd857d08ba292c2bb8e6f1c4e301422389b3176e30ac5fd89f71b36392c18e8c391902) (ReplayFast.packedGroup 3 0x372c776857b19ee11746c781b718a233fc0da8e2b1b162edc5258b4d1cc2111c1ca8b131be20e9c7dc4cf78ada16047768af3140615ca6e5cf431b96336c2b68a4b169a33dc70a8bdb00e601bc579857d0ae63c2c2bb8e6f1f16084c67285811ee2281c65b8dc51ece2bbc2bf8e2b183605cc6ae4dcb8af615b4776858099ef336c2b6821314962d342bb84470ae633dc2b88e6f19ca1604579857d16ea372c2bd8f71176e30ac7b38dc514c63c1c71581f89d2739847494a4b8ada23bc5258577180a1f74579857d1cc21d942c0818518be15ec45a8e270ae6280c22e8a611c5232b479a875315ae3dc47c78a351e36)) (q (ReplayFast.packedGroup 2 0x39843b28f431d263a7c2c08eed0af6363c0da8e2b1612310c3ee8ee7198a38dc71485729b7f36fc66c8d5119b638a42b94cdb8ada336c3a985811b1e3d0c3ee8e931cc21d94776857b036a38ac5848c431dce1ed445a8a4b137e27046aa89bd13862b3c59d8f770dba1b345384cdb99b615b4579857d0b02) (q (ReplayFast.packedGroup 1 0x16046c78c5119fe2bcc2be8eed0af6389c0da81b7116a06147158d1d1b16232c67b845d17f23d7c6df8af3149629a45c285731b7228526dfcdbf0ada) (ReplayFast.packedGroup 0 0x15e42b6858114962bcc7768f4300e62dd450185729e8715b44778f431b96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004006000000080001000000004000000088000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004006000000080001000000004000000088000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004006000000080001000000004000000088000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 91, 122, 156, 175, 205, 206, 218, 234] 0x40004006000000080001000000004000000088000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
