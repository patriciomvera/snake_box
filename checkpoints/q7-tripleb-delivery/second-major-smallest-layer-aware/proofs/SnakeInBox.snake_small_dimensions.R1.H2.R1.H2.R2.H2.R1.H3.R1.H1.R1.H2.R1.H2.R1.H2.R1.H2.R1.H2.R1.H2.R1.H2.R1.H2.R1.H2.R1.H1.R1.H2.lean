import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e25c4781f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1025fd260)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xcb58f240)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13f84e)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x117e2826c)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xe5dc4250)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x14ce9228a)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10d613424)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12581a)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x14167b284)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xbc5712e0)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x13b846)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf3de0258)) (leaf 0x1ba3346288d)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x15deb4566)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(prev h 49 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16629c51883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1328b4)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd2d9e33a)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13ae6e4da)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xb355f2bc)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11fe38270)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x12a824)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x13625449883) (leaf 0x148860)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea3545a895)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x13583a)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe05b924c)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x13623445883) (leaf 0x146685286)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc3d802fe)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x12f65727a)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x164ec2298)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15222414809)) (.fork (leaf 0x1822844f899) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1318b2)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xcf597242)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13866927e)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3ac728e3)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11be3026e)) (leaf 0x1f636c6589b))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xe7dc838e)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x15069928c)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2bf))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x110619268)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdcdb2362)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x143856)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13c8c8)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x1616bb296)) (leaf 0x2023fc78881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 5 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10ae0e264)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x10b139) (leaf 0xd65a5348)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13de74282)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x11b806)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x13a844)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x12b8a6)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x159eac292)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1622bc568ab)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x114e22442)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xe35bf24e)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14968b288)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc758730c)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13365f27c)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfedf63ea)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x14227c4d897) (leaf 0x168eca592)) (leaf 0x6d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 5 (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 79 [80, 77, 75] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1035ff260)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13766727e)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1378be)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xe6dc638a)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x14685c)) (leaf 0x2023c4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10e615428)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdbdb035e)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14267d284)) (leaf 0x1f63b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x11d80a)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12964b276)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf5de4258)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x15eeb656a)) (leaf 0x1f63ac6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 12 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xde19c17827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x109e0c264)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd4da2246)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x13be704de)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xb5563234)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x121e3c272)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xeddd4254)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x1576a7290)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2d4568a5)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x113e2043e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x12789e)) (leaf 0x1111c5)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x148689288)) (leaf 0x1da3ac5686d)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x11f88e)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13165b27a)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfcdf225c)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x1b627c4d88b) (leaf 0x165ec4298)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 77 [79, 69, 109] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f891) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x106605262)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd159b244)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb155b2b4)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11de34270)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe9dcc252)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x16228448889) (leaf 0x152e9e28e)) (leaf 0x1f23d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3345688d)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xdedb624c)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x15226444809) (leaf 0x145683286)) (leaf 0x1f63ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12d653278)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12e82c)) (leaf 0x1de33c6388f)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x1626bd296)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10c611266)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xd85a9248)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x13f677282)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb956b236)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x125643484)) (leaf 0x2023846f8d1))) (.fork (.fork (.fork (leaf 0x19a1742684b) (leaf 0xf1ddc256)) (leaf 0x1a23346288d)) (.fork (.fork (leaf 0x111195) (leaf 0x14a864)) (leaf 0x1ee39c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3946a8c5)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1368bc)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xe45c124e)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x14585a)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x120890)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13466127c)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x1005f93f0)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x13e26c4b88f) (leaf 0x14e8ec)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 33 4 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨⟨(bitC h 9 1 2 (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x11620c05803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x150870))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x102dfe260)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x121812)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x136e6627e)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f63ac6d8cb)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x118e2a26c)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe65c5388)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x14d69328a)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b3))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10de14426)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdb5af24a)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x141e7c284)) (leaf 0x1f63bc768eb)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xbd5732e4)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x128649276)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf4de2258)) (leaf 0x1ba3344684d)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x15e6b5568)) (leaf 0x1fe3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 44 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c62cc51883) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10960b264)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x123896)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x10a177) (leaf 0x13b66f4dc)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xb4561234)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1398c2)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xecdd2254)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x1566a5290)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c5b897)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11361f26a)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe0dba24c)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x144858)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xc4d82302)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x13065927a)) (leaf 0x1ea39471865))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0xfbdf03de)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1656c3298)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xba1340e80d)) (.fork (leaf 0x14227c4c821) (leaf 0x152874))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x105e04262)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x122894)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x140850)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63cc758e3)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x138840)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1298a2)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14785e)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023f44087d)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x110e1a268)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdd5b3364)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x15224444809) (leaf 0x144e82286)) (leaf 0x1f63ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xc157b2f4)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x12c651278)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x19e1442780f) (leaf 0xf8dea25a)) (leaf 0x1de344678c7)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x161ebc296)) (leaf 0x2023e478881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 6 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x133836)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x124898)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x13e675282)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb8569236)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124e42274)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xa21342580d) (leaf 0xf0dda256)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x15aeae292)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba354668c5)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x115623444)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xe3dc024e)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x149e8c288)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc8589310)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133e6027c)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0xff5f73ec)) (leaf 0x1a233c66851)) (.fork (.fork (leaf 0x14227c4d81f) (leaf 0x1696cb594)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨⟨(up h 79 [80, 77, 15] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x12222408809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1518f2))) (.fork (.fork (leaf 0xea15422815) (leaf 0x103e003fe)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x137e6827e)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11ae2e26e)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xe75c738c)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x14224447889) (leaf 0x14f69728c)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xea1cc32863)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2bb))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xdc5b1360)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x142e7e284)) (leaf 0x1f63bc7586b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xbf57723a)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12a64d276)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12d8aa)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x14b8e6)) (leaf 0x1f636c5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10a60d264)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd5da4246)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1418d2)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xb6565234)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x122e3e272)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xeedd63aa)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x149862)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2dc578a7)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x114621440)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe2dbe24e)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a288)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc6d8623e)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13e8cc)) (leaf 0x1d239452865))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0xfe5f525e)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x1b62ec4d893) (leaf 0x14d86a)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f821) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x107607262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xd1d9c336)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13a66d4d8)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xb255d2b8)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11ee36270)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xeadce252)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x153ea028e)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be33c4f88f)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xdf5b736c)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x145e84286)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc357f23c)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13d84a)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x19e17c27847) (leaf 0xfadee25c)) (leaf 0x19e31c4784f)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x14c868)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10ce12422)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd95ab248)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x1428d4)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xba56d236)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x126645274)) (leaf 0x2023846c8d1))) (.fork (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12c828)) (leaf 0x1da3446684d)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x15d6b3294)) (leaf 0x112a23))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1de39c678c7)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11762726c)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x128820)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x14c69128a)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xca58d240)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xb215429845) (leaf 0x1308b0)) (leaf 0x1c234467891)) (.fork (.fork (leaf 0x13e26c4781f) (leaf 0x16ced229c)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 49 4 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨⟨(up h 79 [77, 71, 15] (by decide)),(inc h 53 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1025fd3f8)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13666527e)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba36c668cb)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11862926c)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xe65c5250)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x14ce92522)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10de14266)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12589a)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14167b4f4)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xbcd722e2)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13b8c6)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf45e1258)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x15e6b5294)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1662ac51883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x108e0a264)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x123816)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13b66f280)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11a804)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x139842)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x12a8a4)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x16625449883) (leaf 0x1488e0)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c4f897)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1358ba)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe05b9370)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x146685508)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc4581300)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x12fe5827a)) (leaf 0x1d239471865))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x164ec2582)) (leaf 0x4f01e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19222424809)) (.fork (leaf 0x1c22844f899) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x105603262)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x122814)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1386694d0)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11c63126e)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x129822)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x14224446889) (leaf 0x150e9a28c)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x63e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x110619430)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdd5b324a)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x13224444809) (leaf 0x144681286)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x12be50278)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x1616bb574)) (leaf 0x2023f478881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 5 (by decide))⟩,(up h 128 [126, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10ae0e41a)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x124818)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13de744e6)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xb7d68236)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x13a8c4)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf05d9256)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x15a6ad292)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1722dc5a8b3)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11562326a)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xe35bf37c)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x11218d) (leaf 0x14968b514)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xc7d8830e)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13365f4bc)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xff5f725e)) (leaf 0x1a233c66891)) (.fork (.fork (leaf 0x14227c4d88f) (leaf 0x1696cb29a)) (leaf 0x72064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(bitC h 5 1 2 (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨⟨(up h 79 [80, 77, 71] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1035ff3fc)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xcdd94242)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1376674cc)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c6b8d3)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11a62d26e)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xe75c7250)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1468dc)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x20238440861)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xd619431823) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdc5b124a)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14267d4f8)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x11d88a)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x129e4c276)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x14b866)) (leaf 0x1f63ac6d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x109e0c416)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd55a3246)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x141852)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xb5d64234)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12263d272)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee5d53a8)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x157ea8290)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3945a8a5)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x11462126a)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe25bd24e)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x148689510)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc658523e)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13e84c)) (leaf 0x1ea3a472865))) (.fork (.fork (.fork (leaf 0xe214426849) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3286308e)) (.fork (.fork (leaf 0x1b627c4d81b) (leaf 0x165ec4586)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨⟨(up h 77 [79, 109, 13] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c48821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x106e06262)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xd1d9c244)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x13a66d280)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11e635270)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xea5cd252)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x15369f28e)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x17e2bc4f88f)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11161b434)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xdf5b724c)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19226444809) (leaf 0x145683504)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0xc2d7e23c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12de54278)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12e8ac)) (leaf 0x1de33c6384f)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x1626bd578)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(prev h 50 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x20230440841)) (.fork (leaf 0x16a2b452825) (leaf 0x15787e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10ce12266)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xd8daa248)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x142854)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xb9d6c236)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x125e44274)) (leaf 0x2023846e8a1))) (.fork (.fork (.fork (leaf 0xda1342580d) (leaf 0xf25dd256)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x114195) (leaf 0x14a8e4)) (leaf 0x1ee35c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be35c678c7)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x116e2626c)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xe45c1380)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x14be9028a)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc9d8c240)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xba1642a853) (leaf 0x130830)) (leaf 0x1a233c64851)) (.fork (.fork (leaf 0x17e27c4d897) (leaf 0x16c6d129c)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(bitC h 9 1 3 (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨⟨(up h 79 [77, 75, 95] (by decide)),(inc h 53 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x102dfe3fa)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x121892)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x136e664ca)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235c6a8d3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13783e)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xe6dc6250)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x14d693524)) (leaf 0x2023c4748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b5))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10e615266)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdbdb024a)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x141e7c4f6)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xbdd742e6)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x128e4a276)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x15eeb6294)) (leaf 0x1f63cc758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(prev h 44 7 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 12 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14227c1081f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10960b414)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd45a1246)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x10c177) (leaf 0x13be70280)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0xb4d62234)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12163b272)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xed5d3254)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x156ea6290)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f636c5d89b)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x113e2026a)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12781e)) (leaf 0x388350660c818a30842044)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1448d8)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11f80e)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x130e5a27a)) (leaf 0x1ca38c62865))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0xfc5f13e0)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x1b627c4d893) (leaf 0x1656c3584)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844f891) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x105e04406)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd0d9a244)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1408d0)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1388c0)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xe95cb252)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1478de)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023fc4087f)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110e1a432)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12689c)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x19224444809) (leaf 0x144e82502)) (leaf 0x1d638c5586b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x12ce52278)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x19e13c25847) (leaf 0xf95eb25a)) (leaf 0x1a233c6384f)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x161ebc576)) (leaf 0x2023c460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(prev h 50 6 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1338b6)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xd7da8248)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x13ee76282)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xb8d6a236)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125643274)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0xf15db256)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x3283504e09812a24842014) (leaf 0x15b6af292)) (leaf 0x1ee39c6b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da394668c5)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x13683c)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe3dc037e)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x149e8c516)) (leaf 0x1e23bc678af)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x120810)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133e604be)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0xffdf83ee)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x17e2844f897) (leaf 0x14e86c)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x131832)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xced96242)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x10c175) (leaf 0x137e684ce)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c728e3)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11b62f26e)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe7dc8250)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x16224447889) (leaf 0x14fe9828c)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bd))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10fe18268)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x142e7e4fa)) (leaf 0x1de3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xbfd782ee)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13c848)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x19e14427847) (leaf 0xf75e725a)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x160eba296)) (leaf 0x2023f46e8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(inc h 50 4 (by decide))⟩,(up h 126 [128, 110, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10a60d418)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xd5da4346)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x13d673282)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb6d66234)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12363f272)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x12b826)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1498e2)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c578a7)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x114e2226a)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xe2dbe37a)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x148e8a512)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc758723e)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x132e5e27c)) (leaf 0x1ea3b472865))) (.fork (.fork (.fork (leaf 0xc214426811) (leaf 0xfedf625e)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x1b62ec4d88b) (leaf 0x168eca29a)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 77 [69, 93, 109] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f821) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x132834)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd259d338)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13ae6e280)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11f637270)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xeb5cf252)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x1546a128e)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1de33c5788f)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x111e1c436)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xdfdb824c)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x145e84506)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc357f2fc)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x13d8ca)) (leaf 0x1d2394718c5))) (.fork (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xfb5ef25c)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x14c8e8)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xda19426845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10d613266)) (leaf 0x1ea35462855))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd9dac248)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140e7a284)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xbbd702de)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x126e46274)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12c8a8)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x15deb4294)) (leaf 0x2023e47a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee39c6b8c7)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11762744c)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1288a0)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x14c691520)) (leaf 0x1de3ac678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xcad8e240)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x101dfc260)) (leaf 0x1c234467851)) (.fork (.fork (leaf 0x17e27c4d81f) (leaf 0x14f8ee)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 49 5 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x358a705c7e9024e20ac0914e098fde190c69e86469c0f0c142694e058fda1f84701822d1ac205f40e14e038fc208b402780909c031f841168053012137fe0fc81f71ac137f60f081e71ac937ee6218c529b5736ac5574df99b562ab26fbcdab155537d66d58aa89be736ac5534da39b4627226f8cda3138d37be6d189c49bdb368c4e14deb9b4627026c8cd91137537a66c889b89bcf36444db4de59b2226d26f1cd91136536566ca899e9bc336544ce4ddf9b2a266a6eecd951331376e6ca89969bb3364c49e4dd79b2624ea6eacd931271374e6c989369ba3367c48d4d999b32242a6e7cd991211366e6cd88fc9b1f366c47d4da591da36946c788de9b9b369446d4dcb8fb60eda6e4c7db06e1371e3ec80d89b8b1f7402d4dc38d3a1fc26e0c18d0aca1fca6dfc57d0e2136f624e885f093536ee3f0802d012136e6221849a9b6f128421984849b6b35e4295851f0a9136ce20b8419100536c63f9855b0e461be26d7c03d007214f42024c8b991635826d6c0ad0fc536ae5518d6f154936a64d0843b1345362e28785110a2614546b3860b0c1a200a6c2c7e902c211342814d87809e0132637c7ed038631bc0e54d95932635b44ca4d91935e26c46c6c44f08a21fa407287f49b13272c4e68d9788da1f926d1c9bd1aea26fa6cec967013a25a26d3cda712f2259c4b48d9d1b4e36846c989791b4624b449e894f1b4e25ec4ab89609b3b250441289429b4725a44b38923103a24926d3cda71b46364c49f8da1126236744908d991222365c6c48d8d1b2236546c38d8518a2313c4504d859b0a22ba6c3cd87117936566ca88c69b23364446a4d8d9b1a23926c4cd8911e9365e6cb89029b47364c6d08d9f1b32366c4a989551282250c49e892d125e248c492891d121623f46d18d8f1b16237446f88d9119a335c4654da391da239c47480a31b45369e4ab89649b4b36944648d69119536966c588cc9b470fe43f14d93926635cc49a4da19b3e367448f4d9f9b3e36846c98d8f1b1623bc47888e911ba237c46c88cd19aa232a6d0cd9b11fd367e6cc890c9b3b36746cd8d97120136766cc890e9b3723dc6b888f89b3324146b589069b2f36246c988f29b1336346c488e29b1b36446c688d29b2336546c888c49b2b36546cb8c4f189a227a6cbcd85115936566c388ba9b2736246c788e09b1336346c488d09b1b36446c688c29b2336446c98c4d189622726c9cd85115536466c388b89b1f36246c588ce9b1336346c488c09b1b36346c78c4b1892226a6c7cd85115136366c388b69b17362445f8d8b1b1a311c62288969b1b36144524d8b9b0e22ca6c4cd891b16312462388989b1736144534d89916a361e3ee88b09b0b1f644514d838012215c0054d81801221540054d7f8012214c0054d7d801221440054d7b8012212c0054d79801220ec0054d77800a204c0034d75800a20440034d73800a203c0034d71800a20340034d6f8002202c0014d6d800220240014d6b8002201c0014d69800220140014d678fbe1f6c3ff4d658fba1f643fe4d638fb61f7c3fd4d618fb21f743fc4d5f80161f5c0044d5d80161f540044d5b80161f4c0044d5980161f440044d578f9e002a6aac7bf0015354e3c4800a9aa31e1c0054d4f8d82002a6a6c6bf0015352e35e800a9a931aec0054d478d72002a6a2c593000d350e2c880069a83163c0034d3f8b1a001a69ec58b000d34ee2c480069a73161c0034d378b0a001a69ac583000d34ce2c080069a6315340014d2f8a96000a696c547001534ae2a2800a9a53118c0034d2788c2001a692c45f000d348e22e80069a43116c0034d1f88b2001a68ec457000d346e22a80069a33114c0034d17884a000a68ac4230005344e21080029a230f8c0034d0f87c2001a686c3df000d342e1ee80069a130f6c0034d0787b2001a682c3d7000d340e1ea80069a030f4c0034cff87a2001a67ec3ab000533ee1d4800299f30e9c0014cf7874a000a67ac3a3000533ce1d0800299e30e7c0014cef873a001a676c39b000d33ae1cc800699d30e5c0034ce7872a001a672c393000d338e1c8800699c30e3c0034cdf871a001a66ec38b000d336e1b2800299b30d8c0014cd786c2000a66ac35f0005334e003835d00093346003835b0009333e00383590009333600383570009332e00383550009332600383530009331e001835100013316001834f0001330e001834d00013306001834b000132fe0018349000132f60018347000132ee0048345001532e61a08008996f0cbc0044cb5865a0022659c32b001132c61948008995f08f40044cad83460012655c1a1000932a60cf8004994f06740024ca583360012651c175000132860b98000993f05c40004c9d82de000264dc16b001132660798004992f03c40024c9581de0012649c0ed000932460758004991f03a40024c8d81ce0012645c0d5000132260698000990f03440004c85819e0002641c06f00093206036800498ff01ac0024c7d80d2001263dc067000931e6032800498ef018c0024c7580960002639c049000131c6023800098df010c0024c6d80820012635c023000131a60028021000d319e002801f000d3196002801d000d318e002801b000d31860028019000d317e0028017000d317600080150005316e00080130005316600080110005315e000800f00053156000800d0005) (ReplayFast.packedGroup 6 0x20540e34f838fd204947ae828118f634aa7a7ce2f1e9e359a7c0c6690cca200a7bfc6130c2e389e71387f69efb0ed47bdc7e10132205404a4f798b4e3dde1b585c89eeb11bc2388d629ee714ec3f5815b02c21fa42a087e29b3b046408b8d609b270f2c2024da1889a124a6cfc2210cda1fba6d3c7f3048e0af41364dd784fa1fd26eccd6906cd365623a84731ac536463f384db10d6135a6d1c7e9088a14442824da58c3618646b14f6f9ede36946d18d911bc226b46ca8dd91bae369c6cf8da11b26263c4be89911282255c6ce894112fa244c04187e09b3b246c4978d9d128625044bf897d1246249404d83f10fc5367649e892b127625444b08d9d12e9375e6eb894b12ae257a6ecc9571bb225844bb8da7132136966c489d69edf27644f44d9b9b1227526f0cde11b3636644bb8f6f1bb2258a6cdc98d1b3225c44b38969131625fc413897c9b333dbc4ab895e9ee337544a34f6f9baa375c4a64dd59baa3dbc7b88d991b363db46d24f719ec224627b7cf5912513db6473838911d13dae54a8d79152d3da65678d7715a13d9e3f88add0b6e2b7a7b2c7f1172e1abc5ca4f198fca3c643f98bf70ee22fe278ccbf71dde2fe273bce77182e3c3c60a4e778fe639dc60b8f19182939de73b87f69ba330cc6c08c349ec730ec6c18c3c9bb3375c4a88dd91eb236844964dd79bae3d8c7b08dd09ec73d644954f6192261f9c48a8e470fc13d7e560857f15853d7608f87e89eb710e42694f599246393c4924f579ace35cc6b24f558aba192a7a9c44309313d463f98d391a661bca7a7c5590ba13d363f685cb0ba20db46998d669e973c643c682f49e9317a42f18d3906fa359a7a3c5f71e793d163ba875d0eb53d0e26c87e69e8310e426c4f3f97ba0a845ef4f3d8bfa359a79dc7610eb53ce66c68e4f09fe047a79bc59b0ebe1d6a79ac1f31e6717d43f64f318fea090c147827c9e5f16b43f84f2d97ba0a545ef4f2b892e3c8c6778d669e531fcc37c88790df53c9e3f18d051a1e101a792c4d10fcd3c8e2498d19092d3c860fa81ed1ac93c7e29e844709253c765258a4d0a4e1f9a78dc1270fd13c661818f0f0fe53c5e17887f69e2b1b343678d629e2712043f24f118c3a1fc2787c7a50fcd3c2e3f681cb18de1fcc13a826d19563c2a786c02b01253c2e64b8d649e130ae415f88009e0f15f43304f058b5616c46b14f038fe609146abc26f1a570a2c1468d649a9335246958d5710053c0603c807b1ac13bfe12e825b1ac13bf63f184091a02101277dcdfd03893be632187ee9def1bd43f94e598cc2396432b4ef58eca1d843b487f30312070a779cbdd0e4e2f7a778c6810d0a359a6a6c7f110ce1a4a696cd2d1a9a200a777c2c70ece1fb2776c2e105be394a775c283105209f2774c6a70d62200a773cb3b0c5a2cf2772c4b9096e200a771c59f1ac539de60a8c171cee1e5c3f74ee18a3614644014edf8936216c24c4edd8cf619d46b34edb804e1f8276cc6d50da6358a76bca01142938fe2338e3e9dab15e4769c66110c6196a768c0b10fc53b3e32587ee9caf15f43c08e569d27090c7494ecd8cc2219432f4d318aea34c432f4ecb827e1faa764c2a310013b1e3f1815d01653b1621784269d8711243884ec199fe341c2054ebf980a35f46034ebd906604fa75dc7e302ae02ca72ccd051cb13ae63f581551cd13ade12382f49d6b16643494eb397ba2f7c39887331acd3ac60b180b29d5f02cc3f14ead9ace15643254eab8d5a38da754c2430fe53a9e235875a9c9f393c1e687e29d4b2ce45a64e7d88d61dfc2cd8e7c9d472e846bd8ba29d33308474c4ea18fc605740564e9f90920bca74ec50b0fd13a6e12382ec9cdf39bc6154e999cde30a2740ce810fdd3a5e390871f10053a562d185c89d270c0417a4e918e2e1fd2746ce8d08153a3e3f68d3f1a86171a746c85b08193a2e3f4811b1d161f9a744c18f1d113a2e288850a9d13158c3f94d1f8fca120468f847e9d0f1f946938d2308f93a1621a8d669d0715bc32f4e818432210410d4e5d9a16397273fc4a3093539f644a875a9cf7128c25388029cf32f741478bde9cef30541858c169ceb17a442f85e69ce71fb42e488810b8d39c633b88029cdf30946bf8c269cdb1fb42f8876b0b9539ae354865e9cd31fac0888e529ccf124c43884949ccb17bc2f888029cc7343c6b34e618fca11fc438847c9cbf15d42ef4e5d9a7a359a72dc65f111a196272ccd451acd395e2f088810bbd39560a087ea9c3f387c3f74e53827a1faa728cd7f0661393e02c83cf0fd139360a387ea9c970bbc3fb4dc58fd20f3c6e24e498356069c6b04e4780a60ed43f74e458fe609b413a8c970516359270ec1af1c3934de32b8d370cb9390e07182789c8312c425b8e049c7f11242494e3d9ada10b423784269c7715e432b4e39828e20dc0a04e378cbe21fc32e4e358cd21ea432c4e338a5614b44014e318bc621f42f34e2f8be617b46b34e2d8fd60ce408b80ff027938ae3f6836d0be61732714c2511c4f0c641754e258d4a1aac4014e23863a1eec3f44e058cce3812710c69b0d2a200a70fce090c8e38163358d669c071fb47018e051c3b06b46b04e1b8fd20c6402b811e9c33127443784969c2f0c6418d85069c2b1fa43fb82eb18ea047a709c0b5016e3592708c7a70f2a0bca707c55d0e461bda706c6110c2a)) (q (ReplayFast.packedGroup 6 0x31546b480391c9200927abc1f50bf618140f68f56a1971e142b550c98f7a15a2863c7bd077139de0b481309ba305a40304f198476017a7acc2db01b537c66f8896d1eb23c644c24deb9be237ac6e8896e9d7f3afc73b50a19d7e428284fd09f214143165ec8beaa1872f6c5f450c197b22fa285fcbb7179142f65db8bc6a1772e146c750b996c62dda85bcb6116ed42d65b18b74a1672d845ba50b196722d3a857cb11164d42b65898b26a1572c4c59450a99bba2bf26d5ca731b55429e53a8daa9bc3292452e4ddf948e29726f4ca4914bd375650e8a309edf3dbc5064df19be237544a44df1928a25726fdcc2d1bf5366e6168c30a14b42944fb4f6fa14a3dbc4fc4ded9bda278a852d0a51b3637c46f48ddf1bc226aa852cded13cd428e6f689e49bf730bc6fd4e6f984639ba73bcc131ced42866088e769f53303c7d44ebf97ea3afa84fcbf31d7d37365f88dcc9ecb2fbc6e64d8f9726363a6e7cb911b9d3a8e5c78ea31eca2e6a751cea3174d42765a9909b967e4266597909796323e565818f5f9ece2bba6eecabf1bb9379655e8de49bcf2aec6f34f69956e37ba7b3cdf31ece3da455a8f5f15893da67b48ad29ecf3d9c5704dab950a36aa6fcca831bf137de5408df69ed729f46fa4df3a12a37cc7b58a7b1f2a2a2a7b5cf6b153142565329093949e424651c908f944642365098f6d93fe376e4f68de39b1227726f5c9831eb1362678c8d891bd6378c4d289811bb536266c489ce9e3325ac6e8c94512b1374e46c8dd29ec7235c6e94dfb9bf63d8c6e88c389ec73d8c6204dfb9bf63c646e88c369e333d8c61f4ebf9d7e300c78c8bfc9d7f3afc6054dcd9b9a300478c8bfa9b9b3afc6044d8f9b1e3d945cf4d8f9d462eaa6e7cdcf1eca2e726e7cea317513d867b08f6517313d867518ba49bbb37747b08f5f15993d867b48ada9bbb3d9c5744de59bca37747af8aca9bbb3da456c4de59ece2b9a6f3cde71bca3d7c5644de59ed22b5a6f3cf6715c937be6f78de71ebe2b1a6f3cf6915a937be7b38ae29b5736ac6f78f95152537be7b58aa09bf337e46f78f95152137be7b58a9e9bef37dc6f78f95151d37be7b58a9c9beb37d46f78f95151937be7b58a9a9bdb37b46f78ddf1352379a6f6cd8913a53d667ac8ded1bca37744d34f599b1227426e9cdd31eb23d846e78d8f1b9a3db2845cd990fc142265c58b8921122e241178b8aa113370c3f7508786320c7478387f4a10b35bc2d485770a9d3d4e2508f52a10735ac038805700993ade3fb83011d6d3b166b68ec4a10335bc0bf824502ed41fe6bd867d0d8541f66b680f501c2035a745c1111d153a3e3ae87730eb536de6db87e49b0b055c6c24e299c521fda7ddcd3f0fda350c7dd8e8ea0f71fac765882d028541e63f384db10c2136283bc7f705ea20dc1774ec19d821f8a83ac2f30fed41ce17587f6a0e30bd43fb506f84f21fd2836c5090fd141ae28287e8a0d3135c3f3506789aa1f9a832c4db0fcd418e28387e8a0c3140c3f4505f9af2152282ec4870fc9416e10a87eea0b335bc2a750579afa1e2a82ac6f70fe5414e38987f4a0a31c6c3fa504f8e2a1fd26bfcd7f0f8141366bb8594a0971c443fa50498e321fd26c0cd81067d411e04a87e0a08b35cc1f250438c921fba820c6450fdd40fe6b78176a07b191c3f7503b9af61b0a81cc5d10fd940de2e787eca06b09b43f950339ada035a818c2130fdd40be10b87eea05b08643f7502b843a1fba814cd7b047d409e6ba8464a04b023c3f0502381321f82810c0910fc1407e04987e0a03b025c3f0501b83861fb280ccd690049405e0e087eca02b1a4c3f850139aee0692808c2750fe5403e13887f2a01b09bc3f9500b84e61fca804c27b0fe9401e14187f4a00b0a043fa500384fe1fd2800cd7d05b93ffe6b880449ffb35b42134ffb82421fa27fcc1230fd13fde6bc816c9feb04943f44ff383961fb27f8c1c90fd93fbe0e287ec9fdb1be43f94feb8df61fca7f4c4830fc93f9e23e87e49fcb12143f24fe388fe1f927f0c6fd0fe53f7e2e487ec9fbb17343f64fdb89a61f9a7ecc6f30fe53f5e05587e29fab02a43f14fd385da1fda7e8c1430fd53f3e0a287ea9c7338e43f54fcd88161f8a7e5cd6b07593f2620287e29f8f10343f14fc5880e1f8a7e1c4090fc5360e6c183429f830a4414b88009f7f1f94235876509053ef66b684c90222109c22387e89f77220c2e64f718fe61db47878ef69b3300b43f6836f0fc9377e6ef8d99130e26244bf897d12ae1f8405e87e312ce25b44ad8f711282250c7d3c3eb0fe136666cc89671f4e1f844ab895b1ee2250403b89429f732d9476e8b669f6f06c40d98d609f6b27ec25489fc9f67092c6b04fb19b060cdc1a14faf815e1f8a7d6cd690b3a0e141b34db9894236e270cce191e4612946b34fab8cfa1a0c4014f6d9eda23aa6cccd9912e139de73b8c1a9f5339dc60c4fa79b3225ca7b0cf61122d3d667ac89269f4b1fbc2af86a30c853e8e3f383b31f3d3e862e587ec9f3f1f9c28984d69f3b2c540f48b169f37292c28b8a4c9f331f9c288843309b53e5e5b2866d16cd329e3f681c3194e07127caca891ee62a1a7c9ca5914b6292c5268a3f107228da7c8cb150bea2c5a7c7c5010fd13e360e387ec9f171f84048881f011d3e2634e86990fda06a40e14f8781c60a027c2c7ed0396) (ReplayFast.packedGroup 6 0x1fcc3f68d6721f6156c6a19038a4273b6c0179018a4230b3c15a4dcb8fce14446e5520f8fce144421b8f42a41b15f438e520b8ede481a904c7e50eda10e473052079dde1fca902c1812401480e3bf83870bbd41a63f2846b1a1934867ed8d2120d148060cb903ea3ff1d7c3f951fd9a72412a8fdc4130822200a6dec4a1088236f28d1c7ed1c5e468a81bd037207147e618c82f69a1b1f9425084331b6e216482e4d039a0e340c8f151878fd605548c34d039a0634347e251f78942359a682c657230219846828d66a3eb128c24b51f38f5e47c61e58656a3df18042f14cff97ca2f9c73c8bcb17a1341e6838cff1f8947b65e88be0a3d70b148f24e51a2c60c1c72851e98fce144c1d991e2a3cf1f9c295850f20f147961848d80a33b36648ce91e38fce419c43490689be3255c6f84dd39b3240828cfd19f0fcd3d8e7b18d991ba5478657a8b08a3bf27ec25a89fca3bb2f743a18bde98db411c6369020a28f17cc8a351db9c0a3b4c71b85730782359a8ecc4432092349c24d51d78fea375c4219004a2670db4899914aa3ab1f9421984b51fc9474e33583c10cb947465df8bd0a39f15cc6b351cda2e23fa28b7c14d22dd469e6d0844d234d472e5108a28a39317cc8a551c782ba39528d5cf7523553bc65b28ef116cd34266828cff207934466888d092079346e8318d1b1f1d47163f384330a563d0a77ccecf1a163be28e1c14d0fca1d946db51c18bc621ec2f251bf86fa178a8dec7e70a22466a73ec7651cf946ee4fd84af13f946e63fa8bcd1cf243045ea8be522c946de5588e89156546d65c490e7171546ce5588dc11565458e1449162a36319846828656a35f292c2908a4ca35b052c0a48800a35710a47fe51a9889a1dec6d091a799c2126a8c8c50f232146962ac90391a823b3a8d1cd671e9e156481bc859206d46861c387e2a21b1fa4288910ca33f10e43f24f418fca05347a087e6a33b391c810519b8fce05347a184330fc946664bf897d018603246b24d239a463d0a8c9d1930fc5465e0af82d51b05465678a8f36a32705747ea51918a2a200a8c7cb5d16e146365b88b809e5733346648ce31e55462e558910f156546263f5815d230f03e47295185833240fa8c1cce519ba3f128a6c7e522e245343f551818ade19846a085e8a2ff45dc702865ca2fb055c734517b9c5e359c8bcc56f0bd145de43283c32275339e7f18ce71fc945d63ae8763100545ce7df917190d23c4a8b7c7e506da1d942528f12a2db2f0c8b5cbd517c945a62be87790bd1459e6cf8d64a2cb427c7b28e6f1f52366c74c8dfaa2c70a1c400516199c633b47e2515f82221fa48988865222d45762ba85550d9a41628adc5131acd45662899044a27f44fc3fa515782be20028aac52b017a417a8a9c46708d2358a8a8c7e50eca10e42aa8f751fd1453e5148a3ea29b3f9c7f4814d1b2e38e28a3d14710f645328a5c7ed06da452a8a6c37f0efe17928a5c76522933e8443a8fdca28f0dfc3bf85e2a28b0ec47e551439a8a197a72bc3871cad398e3f183cb0cba34dc7318fcca2830ecc326513f850e0b2c802513d8a260f0c83151398fc61ad489c513b9c0a359c2b78660a2731f8c1e583871f9144de2ad86091fb944d677b8d231fc144ce6778f12a2631fa4220851120d944be6948d1d20d944b63f2843320f2144469287e91fca365c75c512b8fda1d7c894c55f224f3f7c67490389d5b1fbc70f8e0507663ab2892ce051ace156482151178222445c3f451238fde157c3d18ef8a2430f1c7e5511f85920ad288ec46b0fc9446e3f5814902a238e288cc7eb0292053c7e8511788823a2a88acd671a8634ec7ec4f0f8f4e3c3c3f751139fb634247a151118c0617fc4014fa58fde1e8c7d2510f9b82062c3f74f3d9e7a1484292910e9e7b147c29285270a423cf4401510f8c02359a886c44520d9442e06680cb100144263bb84a7092d441e2ef85e31a6a3caa882c36b1bb1440e36c87f704b21b5c3fa51019fde20fc7f850ff8fde0ec43d190e18fde157c87050fd9ace38bc2b885e8a1f71fcc7f08feb0ab610dc6b34d3f9fd634fc77b50f98d2e1a7c74b4dcb886e419a87ac7ef21ea372a7a7cf4f0fd943ce36390f2a1ef1c8c3928d66a1eb014c3f050f38aae42127d9c2491f6543c60a981651001321e0be903e9d273a4c3fb4c899912321c83950ef830240fa876c25704aa3582875c30105ed3bae77587f49e1f3c3c18587f2a1d300a407e9018a1cf08cc35187eea1cb15d482c50e3a1c61a7411787eea1c71a843f64dc19b8215843f650e18fde1a6477c50df8fc2408c40c901ea1bb014482350db977a2f4a86ccbbd179d3d865d88b8d1ec1435e5b48b7aa1ab2d045ad50d396822d52868cb1b1661433e7b38b04a11b2bc45824f6995e22c2a7b5cf6b1ed142565288a669beb29445364df39eda28ea6f7ca251475424e5128a409bb7376c50a509993be27d26c4cd8913dd42764ef89eea137426c84e8b6aa137425c84d8b56a12f425c84c8b42a12f3e5484b8b329f2b3d7c7ca8b1c9ebf3d9c7af8b069ecf3d9c8498def1be62ae27b3cf6715e5424e8498df5212a29fa849d091212629a2848d08f2122294a847cf6d211e28f27b6cf6d211a289a7b6cddb1eda285a6edcde31bb6280a6f1cd891bc627c26c3cd6b18b637fc6c34d899bd636244f050cd98ae))) (q (q (ReplayFast.packedGroup 6 0x208c7eb4fbd9f7a1f9a995c2c505862002994c7f30f2234fa993c7f71dfe3f4a992c7f706723f4a991ceff207d4c862af87ec9a9b40546a68e5500fa1f82900c25324014c7e5c08dcea63b0e1c249531ba2061b447e9531981ee4c5e01d9018a62b358c6ca8447097e4c3a989c7e100524072988d0ed24014c3e2188ffca61b129424c51a98ae646a46b353038f6a4c0c3fa530ba01a40449578eef1fc547e608891f8a61348846b15025a03a20848124fdb849a093c6b052d18fce4b447ed53078fce14bc21c92d124794b4e3f287f325a649f42388f14a60b4b4c3f953038f761ebc83b82430fed48866618cbf097e4882980c07f010235827d3cfa70fc14bfe84490bca5fb2bb457a52fb9de61fd297cd2e51e6a2002975d2eb1f2e1fba97bc7e31f5e205c75752f596da4bce93b8b7d1d454bc639c8bdea5df1f8c01f8ea0a3ef12948fb52ed9a4e359a975cb65044a2d9a974cc6718ca46643f0518d96ba46346e74eb39cf23acc3fa4f35962a3cd458b52e79e2a155c82c52e5962e2c540f892e39f221fb2970cb15108e2c5a86bd0d7236d3b8e2d28ee2a5bf1acc96ec3870bc545e63549178a5b70cec3f587cd0fe14b663f186b31f914b5e831886d20d53c3e78787e6a5ab1fd414680df23ad36fe3bc8dbea5a710e43b08ef6a5a321cc79252cfa2c603040638d2a995332a46b252cd8fd228d47cd92cb947e29526f5c7e112ae37aa8b6cf651d1245b2964c6b30fc54a9e92b92a6994b41bc6529004a58f1284220849aa58b1f9c28891e2a5871fa466f8d1b1cc54b0630f86231ac54afe0fb817d034e480295ec10118aa06bc01492b2a57700a480d52b9817202ec7e08e12a56f02240458ca71c253e4e52d8f93146a28fa95acfcf1042394a746ce8d0fc54ace6b08f0120313b2614d88009f5b11a47d64f3f97ba2f7c79f8ec8a563292c9368a4c9fdf1fb47c6883d1fdd3bee3f682bd1df54abe21d87e4a55b01c40398d60a5270a3c15287f51aca1cc494952ab96e22f945c08bd51b9e4aa67448bc2a54f0ae47849283045208dc814502d907a40b2952c7f5059e41ba951c29d0e4e1fd2950c3ef07da358a94fc7ef030e4a6294ecfd5103e3f5a94dce4f0cad37063548656a21f443c6e087eca5331fbc8158819205d35ee6bd8802a52f1fd4828886f209d391e72387e0a52b48d46b88d649df71fb40d48efaa52735c46b34f0b8fda1fcc0c48f0aa52315e482c528d8af24a327fdc7e91fea206c7fd528f8fc200ac116901ca51b15ec837528b8ebe43ea783c6a91e0d4a262cf905898f336b463c8fd49f4f01dc7d387e2a50f2c0458f8b211f222bb48465285a072449c6a08d66a2430f9c890524fa49e044c3f451f58a6a47d288fc2b7223d4a0e05c80bb10014a066568d64a4ff1f9415e87f308721dc47f1527d8fca10e43b08fe29d371fdc1808e9aa4f73dcc0ab8fcc9bd737c46f5922d12cd3d861c19104a1771fcc2aa8f70a37335d46b35159a2b2359a928cdc124a241628c5d18b237145968c59164a113422485d51b7a36e42247b04ea3a1123a8a851cda921453dae8d98f6a9ecf36a48d98f631ece2c2a6f3d1b31bcd42466d48f63212229b26f2d1b31bc942a68d990a89bdb36a46f650a59b52429284bcf63236636a484b8b549ebf36a48d98f631ebd433e7b18da92366433a6f9cda91ec637ca847cda91ec6423a7cacf631b5246cc7ca8b309b133d8c6d48d88a4f33d8c6d4909114cd376e6d48f631bb5378e6d48f631bc537ae6d48f631bd537c66d48f631be13db66d48f631eda29026ead2491ba9427e8c5909e9d7f462c75f50a1a31642826e6d18b1b993d968c58f64a17f46dc85f50bda36e42f26e7d0891b9d363e8448b871b1d49de8db8bb29d1346dc5da4dc19b823a243f7527581ea03dc6b0527381c63fd2938c0ff02023582937cf93143e28a2936c5250a42359a935d04110ea40f27abcb151eae2c5a934c77b0fe9391e72387e6a4cf0f0c32d52658fce0ecc2918f24a4c71fac07c81551f9d49863358d010cb9497e5ee923517bd49763f5815700ea3f4292dcf631b52378c7da8ed6a4b3438c80a525783c60794400525586ea0da46ec52539f3a2c245758af49f1f41844398f8ea4a3165c2ce8d62a49f13143f3524d8b361d6a925c727053e1fd26d7cdaf203146d61f590de9edf155c77b52499b5227649248f6ea36f2eb48818bae9b531f946d487e6a3171dfc5ff4f639ec61f828d9d1b30fde462c8db87eca1131f8484491b50fd949266f690a4a24b44943f74fa187ce0f147e5516fa2de11ac3f24d3b8fda0dac7bc8d3b1f41491e16682b4a48b0fa41c09104a4873ed44ed5241859a41ba91fc7c70fe148f60a6919f1fb548ee69a8d410cbd48e60188edb203148de69e8d330cbd48d63a187411acd48ce1138231100148c66b18d95245f0fa41c08dd8a45b25fc05e897ca3fb47f4824522b8fe61fb42ad90391a863f627decd63086236543f38d631e2a3ef2914ccf319ae358a913c7e3244b0f9c1f48d62a34b1fbc8d287eca447350469a8658a2e71f94252846b22e548866b18ed9089638f290fc08b010e416a89ed13d0fd148763d787bb20e1486e6a08d350cc148663f28d631eea10b46734ceb99c233ac7e25137a26e1fb290bd0e32029485666b8cd51f91337e7e68cdf1f91450e69c9142a1f7) (ReplayFast.packedGroup 6 0x376e9af93fb1bb5378e9af8de29be34d7c6f84ed7a7f63b5a7b6d3fb26be3db26ead3fb1ba949269fd9249143a28ca737d4031cdd3a66a018e98a83f500459a541da7f6286aa0dd3fb14315066a008b36a82f3b64225904aa82b1ad41c185dea8271fdc83888351fa550463fa84430e4a3a428adc51122b53e563da9348a01f1ad49014cb5a06a32d48074f5fa7f650049af8f5f21a250147ca5235a54635cc91a5107870e3bf4883540f870e1dfc24b4df59bea37daa06c845202d502e3b093ca9f6738747d9540986da359aa03c55f279950169708b00a807500c3fa8c1d0f6e307aa01cc1d19de307aa00cb2b0fe218945964f93948a3e4a9ffcd8d19de1c3c8eb4d239a52348a9fec517025a1fa29fdca0f249e2842937c7e9146e290c93753cf8fee4f3c83950e7a1ce1fb29e0cbd116da4f029fcd2a917a94fde2d485af1ac54fd67108ecea57708b495d53f38eca3a9a9f8c7f30e463f829f2c22d27c9369e3f981891b4d4fbe23593caa7db42349f5d0951ed53bee3f68d6500563bea9f4c7f303120c0480853e783123fca9f2c02b03993b4e86990d69a8b292c0958a4ca52f1fd42b992971a8a3b4a9f1c97f12fa107c20e8802a7c34d7c3f18969245a378a9ebc5ad27ad4f7e32d888b0cb14f766b192c120b14f6e6f5935f92823e9c4a153a1945628fc9d0524fa49e4d7c3f553d9870e1ad42f553d78d6617aa9ead27716194f4e18082471d3620d483852898c3e4a229e8c5a10b4e358a9e7c84d1e2d4f363f786991d9d4c963f5924f264949162d29244a79722143ad50498ef61b143ad507da1da41f2748ce9110fe41229e4d2af25a14f1e58a8f21162d4f166fb8a5514d54f0e58a91b9162d4f069798bbea77f0ecc6b34d21889a1c727cfcf9f1a41320682d8c81205537de8528df69ed742947b54df9a14a37e2853d0a5214d36ae8528daa9ebf42947af50cfa14a433a7cad0a51f294ef63f98301048640429ddc22d0fdd3ece7d993b9857a0ad29dbc5ad0fe14ed63f581551ca54ece7118dbea7631acc88352638fd60ce493153af81c60a129d6c7e3007e464a9aaccc719860e1c9aa53ab8d9e4c3a8e5ca591f263e6c8e54f4f8fda38bc7a7836d22914a8e951924b1ac94c361bf930ca75349b43f351878f6a0f249ae520ba4160af479452638fd6498c4109186a74f27ec25d89fca74b15bc3338ecca35f46bc3f353a3962a181458b53a194ae287c6f75295a4964a52976cce725da3f9289cd1390a7a1f8a9cfc6350c623f629cec5af070a177a905c2c124161fb29cdc7f52096223c82953978d5a4e5a9cccbdd17be1ccc94953978fe248946b185a520294e5682e88591fc94abe95787e6a7031fc434c9380a727474c89d539186fe129424b4e258946129c7125295a5464a52647c7e902ae3fe46478f5c99233244803538f8112022c80d538d9c0a4d1c1e18e36a71701d43f153898fe6369c15e8c97992e40429a1d33b26854e1e1c08da0a70b43dc2b99050a48349043fa53839d5e393c83553818fe21aa475a537f8f8e1fc29bec7eb01f63ae29bdc05525ed4de63e387f0a6ef3dcc7e85375886614442509026a6e71fd416b8e429ddf3bbc3f987610fc94dc63f287a3260d4dbe28a906aa14b29e49138a76a17f42fc852936d13e542968528a08a6db27ec4fe883113d54a4e5ee929317bd4dae3bc87f4a6d31fcc21c855f1fb2223c77b4d15882a106c6b34cfd99fa34546b153678aea0e0c6b15365832640fa9b1c57f032e177a721c7f50632390a9b0d2ad1b0d41563f9905510ee3faa9afc4c70fcd4d7632b88870cb14d6e7b981572342125a75ec7eb1d7a39529acc7ef1b8640f28bed17d0fd534866908d66a6af154c6d29058a6ab36542495353870e36829a8cf7302aa418a9a7c4a71ce319c4738534d8ef647dc235849ea6971f9425084351fc94d263fa844d0ef6412a9a3ce051ace15cc3304da18a7a36829a2cbe11b994d0e3f58ecb10463f3a6f4c79b1afd37866f08de9149629345218a37107228d29a0cfdb060241da6f3c11124b9355677b8d551fd938fe3c08e3e9d1333b46718fc6a25b44b43f3530ba6161fca7c1cf830fe942268448e889b1f363c74450bd9b1e42f26fbcdf71bcd42fe8528a0a9d133a2485f4ddd9d122f12751cea316d22dfa6f2cde52366377457f51159bca2bea93bcde515f13a8e75192769b9f2e0c6e7508ba116121a677c7bb06421fa2913c7e50a5e1f9a950d2a10fd601f472a815d244d3d0e3f387f30fca10e43b891131fca3d0c6778d2522294c5678a9314a623317498852e7998a4b9a99fc7e1016e4ab480e51d9a3b21fd28afd24f22bd448630783b1224136fe6df87f4a48b11a4922533d829a467c7f2533b829a467c7f15339848a481299bc17d0fda060c0c091ff207145762d0915ca1d306bc8744f799ef21fb27c3c7f506323e1a707ce0f0fe5361e62a8d86a66b3c3c186520183624802910ccc724414afe12a92be9d93188c89051b98bf63c8430291b89f5b0dac7d64f2d97ba2f7c7968ec8a5270a9c94952b5a56a1faa935d26b0fdd4cce26083af077a3f2a8a4d1490fd947ae11591eaa20344043f650f38c3243ca998d10f0fb6159a84cd0a321314cbe7b985391c71437686e87e09f5f1f8c02a8faea65b3dcc0ab8f8f9f1e1fa27ebc5b50b66358a768c7e31da2)) (q (ReplayFast.packedGroup 6 0x17dc7b14ef199923bc2966ca2925994b661e5865ca77b0a3c9de51a1a3424b62964c7f100ea4b22a79c3bf1d3953c67c0865d10f6196a848cfa700ea44e272bc6b51cad524e3d194409beb37d4a499090a8830ecca204ef99df24a1476754ef96da373aa76d115161953ae5b78dcea107045484151318fd2110428891309f1706f40dc8f8aa28319ac8a054e99c5e45ec1bf91c0a9c3219474e51a7889a469c24d94e11acd4b267d392c92029483e9078dcb244e391c7c54dfb9a4a38128fec44d23f939be7378dfaa99b1fd422694cca9cf110c82951319d3a219489854e5a59a519aa71c97f1a2a25f2a70c4ab095a200aa6fc3b307864112a6ec84f1fa5439636690e4a9b737c484e54d9961a535e591941ca9ab2d4486954d392fe442c4be53a3a8fe507c9d1908d25624faaa68cbb921b1533e5758f6a9f4b408c80f90df1c8e3e92a66c7f50f6a15f49cd54cb8afe4e6aa64c0351ffd531e5af8b70a98b15fc7754f6b9ed23e44a3f4e1b822a386a9e6c699279a42c643090429b3719ac32f4e1b8fd2058c70d53c1a7822f8294acbdd252a2f7a6f2ca1f1ebd41f608b8c5b20f94d8662d8c5d26c14d5e2cf8cc726ad4af662c8c572579429e8538de49b5736ac6f250a99b5642a2737ce6f1b355066a0c90b099fb50645a5541da8322d2285fd0bf283937e65388df8a837281ca0d52a7857e4a9aa5dd4bb0fed4d069a087f6a4633f5c918545fa8be1f92872c61121c94aee95d87eca7a74f4c3fb4de79bce1faa973ccc125cd4c4662c9310a6b705549ad5251998a331c92854818c365202987c6c9261d50c625f9430a8af01cca2b4e919d221fd2845d2af2115371e9578dc699b7336c67e54a9a9523daaa56ced929595306a608bdca9873f6ca5d54c197be1c043998e58a92325fc4be9491233147663fa87b523b1509ea138bdea767064481f51458792451278dce05210d49e693c8f6a9ff33fe478d8d8d27654e863958bde9feb3d7463d8ff49f2b3e543fa5499a9324e826fbcb5116b14aae5a892aaa12342446fb54bf8fe61d7c2af8ef6a97b1fc434c86ad294552ee1808dff282552e67ed8fd2a96f1aa48b454158afa50528d4c1f71fa547668ec91a8a96b17cc1bf85eaa9674a0c86f54b18d8a1fcc1808dff263552be6939052a95b4f44a258d62a9573f6ca094ed79dae424aa21cccf288552a650f9278a94f1fc435692252945527e2d6949ea94b456c83554a3a9461fc29a4c7f50f6a15e43699348a947221480a54a1878e3a32a4fc57d201d52763f487b5079614f42268f8ea937255c7af541f9642507aa11ce652845500e9549402a933524c52a54978d66480a9aac53d26a951f64bf897d28fa4662a4ac5b50b664c52a11c57f2845524e7cd8a36a12b42547b554919aee3452a47c7eb256a38e403d8d9c9e7b292c79e8a4c9bfb292c526812d025637f2a46cddd17a94a1e58a85ff162d42568689094a61f12fc987518b962a2c5c9d1918aa5c3507c9709286a9172c24a3f548992fe03344be5355888e4d5269ccd431a71521e06292cea90b29bc6fc52a397ba4a8c5ef535fa6be4272a41ca05283552061d88fa0a8ff2c7ca0f547d9aea3452a3dc1d303b63e12a3cd09d1dad3e862608fa0a8ef07848095475888a1c9421b94738a22409a955d0c116ba4aaaa38ced71455434676b8deea7db4fb4868546fa11a4f0c868546d95ee2c22a35cb5928d32c7ca0f8b44a5574aac8b2546794d637daa32ced7145628fa6d0c3891b421f8a8b5d0c1255245ac8b254638d8a3cdaa30cbdd246a2f7aa2fc4a1086a3fa28bcc5fb22f14c3e225930ea8bb00dc03990e8a89f157c3af944ea8b71fd4222873320a551662199078a8af00a48665455a89a434aa29c7a10f3a200aa28c7f30abe1d7c3d18ef6a19f433c7af90d11f3a2baaa27c4370dfd513684690d0a897154c94852d19fc648a4968544989be478aa23c14b046a36028d4c7f50f6a46a49a45445897e13046b15443999238141e08eaaa88319ac935543f8aba1bfa94ed29d0fc5505678294149eb71f9c3d18f5aa7fb292c9fe8a4c9937394c64d8ecaa87b21b424b54378fea15cca1b4ffd888e3ff28accea522b150ee3f2846b0ec24d2a9c9c6b5272550e66dc8d6706f63862a1bc73120a5499e3359266a86b3dcc95a54338fce1e8c21c92d0a2b342cc97f5177a74a45dc70291589a2334443fa543188e6111c9d54f958afa3e52a17c60f22fd33d667a8d62a1cb155c8725345977e4d12a16cef91c5d4fc63f9855d27e150ae1bd8d669a7334e4a11534597a24d12688c7b51b7d38267048d111acd50a686790d0a84f1cac3978802a82f1fd4a0b8d629e3f0e1c78f54259f2a1fd2a11c5e510ba17a2a10c7311acd462e2fd8d66a1371fc430786a9202946de2be91b69b531fdc17c831120e13d8e2898511232217e46b351b389ca138482551b78d6a0f2c3da935c9d330e147de4fa99f523a62852c7f705f20c4c83a53fb9e1e1e8c81a4deb8d5a40529afd35f1bd55006a00935f27f642948db91b31ec636a484d8b7aa4b74fec9af925aa807500c8c55165a8064592868d40121a13d9e9fd935f214a3d9a848d35f27f64242858d40121613a96a008ea4a12f50049af93fb214a425a867d35f27f6433a6f9d35f27f637ca847d35f27f6423a6c4d35f1b1149e69af93fb24f1) (ReplayFast.packedGroup 6 0x56663ba877d2321565e3fb8d9d29b946fe2f991beab2b1fb434c93209b3f061c6cf9030ab271fcc21c87611a7d392e3fb83010486392aac8c7e1208e40746cc933aa5ab1fd418c824325a9563e3b0933cab1b1dec6dc51658fd649d475c557586d20de46ec50b9968a2d7c85c92ff218255d48b2552f8fc63dcc0aa952f1f91562ea3f93a30bf62c5268fd2271a3d535697994d516dd562692792b49e970f2c90a50e58b564392a6ec7f729ba3c5a816cf812ada40b2645c46b18fd41f639e8d66a8f34f6ca3c525ba4b61f92677ccef0f6e1fd29acd359221e406a836ccd1199e48b4a7187e29edb42fc4ec8dec9ff31fd43f487b9064537263f08d991b914fd69fa87eeaa8355043f25511aa221fbaa8ed51d0fc9441677191049beb37d43f35535aa6a1f92858d0b10fdd382e7058ff8a357330c8d54ddb9bb63db298bcc59262d3fee3fa87e901be3fec64c91d6aac7376cab1552daa5a1f927bcc8911ef1513e3d1944ea82b32f4a0a5269848e440c121926927e54a9695287f4a7df1dfc9f755698d8e55a28ffc17d23fd4c9626184bd264944be68e912eaa7b06a4a9e51458c2a4512a20d4410fdd524ea4987eea8971844a255407a80e1fba74fc7f71d3e41ca96bd2d70fd1420e0fc9082a103069c84054e18fd253848364fd59ee63f52a9bd5370fdd315e62b907ca6af33049ab5167a2ce2d92635c46b1e75500e3f98bbb28054f369e687ee9947328c6358c8a9c47388c7a554cfa99e1fb2ac3c2bd18dd373e6e78b6d16de3e5c59e90d2a90f521c3f74f09843e3c22ac2d24f1c461e3c83951f18f6a47c267acd751f714fc63b093f09a2f345c67a55838fea401c4159002ab03434caaf557fa21e416a8b3cb6725d6459aabec6530caa3f1a9c2ccd1199a1fd43bd93849d873b0c3fa548782fa416a967d2cf290e02fc6954d339a6634d47ee50dd816a43728d5c43f235550563bc9414aaf70604806536ba206091c121936b249955e67e480bd081d55de3f58d9d26024622991d3231ac1420e0279082a7cf1fb415e93e6a103065c840557597ca2f54954931f1bee2dca7adcf5b0fcd481e3b89206aae73c3c3c99412a8f327ac3f289d91f6a51e2648cc9120dd55c65b38b650a5614b4ab6556fa5b61f1c7e94ec38daa1dec761556d8ce619e44014c7f8d8a31fa9cbccc1197a32fc9cb87f0aad7388c3d79072aad3155494853d98f024f62a00c3b123c5425e84b90d728023e5c59e54ad8fea52b46b2539b8fea1e049cd556782f24d92ab2c7e1005602dc80f55639eda519aab0c6a91d994a6e94d8eae9cbf1aa472f555f96de4bca9c4c7f303124e22784c2231e1155763568e3aaa87443c0c0817d1dee550c3f9555b8712177aaacce1321bd31f63f485391f1d4fd67c093f49b17489c2948dd31e021faa691d1131a46359a725ce4b0fed3a563f6875f1d293d3e3f685991e9d542e3f985b51fae3c54a85554baa96181c6c54c7f8ef64f2a817c4bf1ff94c5e93a9316a05b1fbc816902ea39728a49378a4523953b466c6844d1eb953363fa8781299931de63b8ed1190631fc8174c7798ee31f481754998d5216b42be85dea817365ca0551059ac648948824e738fc246b486f51ff8fda443c0c091ff1ce53db69ed90a313e6520c5158f6d29321f9aaabce4f0cb955565e58705179937d68478df4aaa728dc93c5427a84e2f726c4c7e312d248b46c454f595d653d2aa8d103048652fa87fc7ef0c3643faaa7c7e7076250ca952c25125494b6635692d8aa9b3ed43f24fd59c9e100c7ea52e78fc6388c18c87e90796398a9e8d3d125ce358aa68d1ed29a22f8a9b4d3690fe5552e8c886091b1555263f6876d2641392e18c8e4aa95b34ac0ca90069c1b3834a564c97992e40d2aa3cd3722b555160399018aa871db43f6554199ce4fc2a99cbdf0db654caa9dc7f30ec21b14a9d553f9d4a42caa9ec2b903ca3e12731ccdf1cc548d61e08658a25f34a4a70912e98db31b491a4f5b87623d6aa9dc7f3086a1c94794515782a2455aa88d5111df154e67bb8d62aa6f183c3cc8669280d54d63f987e7286610e43d183b31e5234fc976553397be51843708ce6aa6312947f45129a2521fb2a8ec6692a39499e3da9266a6d31e8c9b4552f87961fa2a96c7e708663f9469290789d0b363494653f18fe643dc7f593f11d094e9e9768feaa6d31fcc3b69368a3bf477c9d39346aa573d44976551d8cca38141b6951caa534bcca358b6c9eef1fb42d28f76aa4f183c8a0552598ee3dea8f6c7f5179a39e48f650b19d5a381485855238766410281bd0370fd954862598f80aa3f1fa40b1950ca05302ec814551d9dca3c4a978d2f117b9546e1e58e050ae61ed43315517aa2e1fcaa8cd18319d63fa27bccf791e29545e21a90611fb1545692a8d62a0c334746949060aa270f1c32b55118fda222430d8da51dc63ddaa87c20f040a3f4aa86c7e90632038c7ae53af86324eba939c7e9063249ca965ca292596519aa85c42f1ded4dee3f180b526f554263fa80dd051a475a9d0d3a117b93ebe3f180b51f5d541e52a8df8a9b349dca6c5505a44e437a9f0c7e112ae4f82a81cb23283154066e58d66a9fb4fac7cd87e69be71f9c6f994fca9ff3e4457654fd9f364faa990d3211fbd53ee2af85d2a9f30f0c83554f78fda16642eb9038a9eb2c047c8944c9ec7)))) (q (q (q (ReplayFast.packedGroup 6 0x2c8c67e5115a22a42aab2ed115161d49de93b90aa9beb49dc5874df994ae37e2a33ca5728cd3db67b68a2c9abf3db451752499eda492285fd0bf1459356685f8a2ea12742fc924525ba4b6424a6f7d25b1bdd426692d8a2aa7b74f6c84c50a3a7b6428a6f8cdf12131580eb018d629ab7356c6ac8d5f0fda39942cc9036ac4f589c3f55153a88a454ab0eccc72c3957660d495d89b3f367c3f755afa7ee56ba6edcddb1be94a463699290ac0b187cb0250dda1ba1f82ad3ccd32b4d570e3d695c2a9cf539c3fa552f82ba54ba98bc1ab262d3a9e15e8ea6a357331c8d55025a04a1f82822c3c32089544e3569512a8971684a255415997e5052897d12f0fd154f6a9e87eca28b13048a253a999964ea2b2dce4f1b8159661b685c50b8642c2ab4c59f0c3e55a2b2bce111d5959563e387f0a9fb27ccaa69482a5bf1dfc96f56519bc25942b18cdab143e58c2b20d64114c653f45178dab290a287c8e55653a90a36aab28d6311b553cde3bf8f36ac9f37c485155ff8fd228d47cd95feac9b06147c25047a17e53f69248a2f1bc156feadf87c90fe156feadf8a63215249246f08a1f1459318e6338c6918c633bc3da94aca11f423ca7e54f5a9ea1fb2a01cb0116124b828c6cbbb216a4bfc8c69402a72b4e543f250e78fc23dec8739046a06b1e0498652918b564a42642cc8520693416af88d04aaa71e049c88db91acd4a6e6d686b725353fb60b382391fd953f6a7e9552a5771fb40c492baac97333c664938caaf755ec3f956499cca3ba42f456478a56417ab22c7e300ea055c9bd508da4e24ad276ac6111da93f8e6cc8fe2ac131fcc3d19608ac6b58d43fb52ad8fc24ab470980512625577e1e586ad0cad46be1b68f12a4f34fac93c91af2bbd57c6af885dea9d31664a7450458766144c3359044ac0358043f454338fce0ecca1952e1a5c251fa75dc7e300ea384c75d51539ac610b48a9541fa8fe507ca02908c9b0708e41698d82a90f0db48a653bba776521ab21c7f5032e4dca79dc6c51e7543f63c994dc9c6338bc718878106fe43f275ac7f10d663ad2b20d0bf27b6428aa50d4a10fc558fe9c8886d261958f691385291fa158ee67787ad1d3d58e619e8e6ea753334c9d4563782ae0b3411c831f1f6158d612895e8ac370e1c29e961aa45f11d42da922ea92f16b4a4b4d358b5a34d2b19c9eb1f6a584ab18d1cb290958be2099044ac5b287c8e5562b8f8e1fdab14cd271a3a1262b13d275276958967278e6aa8f351e46f756238af24f7267accf522cd4e762be87812739578eaf18b649f8733547e14dc18afa3702856c7f5032a0a2cac150aba15642b4a028b0cac434c448c287f50d8a5092b0fca1f23954f662be93d8ac3b1acc2bb93f70bbd4d4e3c09352a13b4f6c84e561b87961ad42074de98f5637a2b0cd10f27f5585e2cd917aac2b1fcc2ad87231fc14b363f58a63259a519a69ad4970efe34d496f561393e6520ab08d4851bf24b345304fe19fc21fcab07c5351cfd58363f681af257547e612191f8ac17053c0ac8800ac131fcc3638f6eab0f561c3f65607892e13e424c504f8fea413c4499052ac0b1aa42ba8656abb706a4aed55d19ed257427a5ccc10fc614f491886ad1e95580e2b6855127b93e3e2238f8eac0314f41e58f8eabff290c52c55fd8e6e1cf440155fb9ce247da8d0c5350a86200a9bac44126e94e8e3f587e10fea1fdc03c807b21da4e8c3f587e11f4e01d43f183cb0fc614f48d087f0a7471fa496d95f8a9172c047c8948aaba357449d155f98fee0444af44d938fc614f46c955f78fe23e9c3079380abeb1dfc98e4d218ef63482af5d5eb0fe957ce3e487f0abe3338c2f455ef87961ab469b55ed9ace456c1e1850cabd711143fa87250d8a413a8d4c7f71fd63ca478791a90fdd544e3119512abd31fdc18c8e9ea76705ec9d955e1abc21fd2ad0cd631dc65682af3c3171fdb0b646c14fe19fc221ac7f655e5a46e4cc2639d0ed18e65432af1d56d16cd57863bd9410abbf3514a4855dd8fea539c221939b2021576e15e9246abb30af416882b4abaf33bc3d79074aa433904a9055d59cf6126a6ecc5b51bb1574e3b68fd8a5734ae4149829925053ff62fa81ed0fd93f0e65e8cbf27ee1aa42ef528ba5161fca8fed1fd0fe93bf677e8fc319da359a8a9d1531ff95746a02947eab9f57249f5558b961251fcac58b16ab934ff4ae455cd99de1eb49e755cb8fea09041569582aa930dacaa455c99f364ac43f48d711a8a3592ae3c7f30d8a4c12a1ac4a506ee1262a04c7e528124732a73c73329cd31f663e94351f1d57163f88699294d51ce2199472a9bf456c70294df1acd512e369944aab871fdc67787b520ea04443f455c1878619ac33155bfa17e4f6c85155bd8fea1ed42be9052a62f01ec0149316aabb0f2c3da955cab773dd476c93caab730af43bd8ea6ab6f1fdc18b87f7066a044483a55b58fc60e1c35a853d07963f12ad9c7c70fe156c63bc8f050eb54b3608887e7143e4b326c0c14b1b013a9e7778ea70fc956be6b1857527b935fe3d185150cfe1cec6bf55ad8efe4e428e6c7e508d647dc8e655ab9f7235c48b353a78fca1fcc21c87612b263dd49d355a99ee614dc72a55a79c0a15bc3079560ab4b44f471755a399de1ebc74f55a1a58255a2acfd15b0fcd567687b85730e39566e3fb8d9d1d35) (ReplayFast.packedGroup 6 0x3eba899d1330fd93ca6794957eac47588c6b14c8999121fda971c5a925c55bc6b7887f2990332043f750fba1f61fbaa7dc5a329f553cea7987e8991f323c3f44d5d9aba356ab0eccc52c3932f665e8cbf1e95576e12095daadc30cccb70542183665082805d00b0fe559ceb3987f4a4b7426492d55a7999a569a62acc55262d494e92996d8a1334f6c84c4f3383ea3cca7d7cfaf2d3e1adcaad4df992d227646f8895727c237e2b81c779249944ce3b29132a2971fb42cd914b1acd5c06216905cadff1f8c05b803325355bf666c85eaad6f1fd416b96b6a29738bc8a54fd58fd21ed47ea56fb87924c228c3c66f22b55bb633a947c9e0b15f478296ed230d5be62cd8e2f23815bde75290b4ac871fd412a9642a7db0a743a0924b27d95bd635487f0ad573ee425896aaadbf1fb457596deade7533c5a256f18aba1d047ec56ef8d6a179ab76c6a90fe154b667391132a5a359aad2c0bd207544363f487b5221a5692897c437225e3f626bdccef24814b8e35485750bd5360e18a81671b054bc697892e31af63cb2b75d2c122ba358a9b7c7e90f564dbab74c03f01fa06ccaa250398d0e40e270dc7e901c6386ab73c7f521da590c6b056e59dba4f7ab71c957211d4a9e10f92a6aaff55fc7f5518d9bfe55caa89d63b2a2547063bf91c0a1733e4458093d52a062f343f98e791776303457a948b280a42e47cb8b51231958363f681892c1959ee673967aadc30aec18482311b015b363f687651e9d36ce97892e31b665b32a6ccaeb0fda2c047c894d89e9f1fb434c8f4ea6db4db49f556df95ea522a73bc12f1cee0c3a800c1eb20015b7679e93eaa3fb1dec8fe5405a156501467e56dba5e24b8c40156d9960253b4b6953c7a7d64b8657b8b0925c150a6a7f9428adaf5b5ca2653a9949a4ea45254c6998d2319c9e356d79992332c8c556d599a2334c8c54c5f98be31849e356d3a9ae53fc66e5667acce1fb2b68caeb299e3da467e4fd5a21a3f546d156cf9ab2587cb08544fa25e513ab66cbdd17be4bc492f873f23f553ce28994f2abcf4c7c8b5cc0d22d5524695f9482a9f71d7c34c94faa263255c3f08de32262524293cc957213a1f848689278a1e307940f181d124ae43c4af356cb8f6a0f24b3256c3a5825b0ab64d5fd1acd4aae60692aaad8f4b04af756c5a2061b2c74f50fb8762185493551358f46157c89a86990c1e44a48a090faa0ab415469f8d229913322462b56c3a666358ab60d41f168944363f487b5221952be68c94aead3b28dcb4e50518fea15f43bc90511a3a36fa9f8c7f30d8a4fc2b5fcd191acd541eb528f9b2a0d5a96a3896a499531fbc1808ca8ad6b35d4b5a56bd8aa642c2b5dd47f19f95ae60d89338aaff3f84787957ea9571fdc18094aaad6f5424a5653ed9eae4fb26fcd6af213228fab52ca37147e5a946fc56abad563ee2640c18906023202b5ac2211ac95acea4196b18fde08b402796a0a4a753b492956afaa9a519ab51ca372d455ab6259905699bb2bd4b54558b95da562caa690d099c3338466e8f12a52318449484ca98fde1fb40c4902b27ce561c6408ca8ad3b51c4b4e4ed7a8e23b5ab55c4b32bc55156a2a90d6ad535974a0d56a788664e52b51ca1f229e5a8ab52ca1f21a15a8eaa69466a1732cf485c502b8fde0624180902aad431fbc0c4830120b5323e0888c8ead3f1f8c02a80b51d5d507628b9078a7db57249f656259c0a5892979d2f3177d494ea6b925328395a7651f9466ad370db48b95699862a0c44400532183d24402873c6250fe152663bc9498a04755d46b34f7b8fc23dec81190e71b324c82b4bd5ff1442472a6facaf51be9574eae987f2abb3091caec5695823249c28f8c6b523e15a4eaa694a8ad232bdc7b44e539ee614e4729568f9b3a4ad2b46d08324e140263fa9009109e400a8e3c7eb00ea471a87ecf0f21f939363f58e4d105e3f42739c7e1250601d473952e397ba1cfc5ef53c7a78e4b8ab45d503280a5062b44d3db2c66276ab31c9eb2cc54db6aa690d0a837535ca0e9405a80a2c22758c7e300ae00fc70980711d61520e98b8d60ac9b1fb40f0964c9f83489c2948ecaa843040491c54e7a44e54d265ad2af196958ae088962a9b4f4abc21c87f30602369a829c7f520a6539ca104cad995a3f029edd3db2906506c9b6909cacdb0f2cb365467943e1f9c9e294671f3628dc8685687a4da147c29385f710055a162358f3aad071aa4682568199de0c64828567fa3a650e26a0ce0507663502b3ec313062e495ab3dd52d222650fe6b390f7287d59e69f5954d21a14bce97995ab16d959de4ec8df0aceb27646f7567384a6065c92055838fea0b34ac15671a44e467c7924d9b8782366a6a0c7ef0f464102aa4d5490fd934f669e8d411fb932ae6ac926e9f833f046559028acdf1fdc19c95f8acdb1ad49ae566b86d64822b34d09d21a13d8e7b1915aaccf157c34c9038accb188c6e054e98d5253a2813ce4f078e0f243f187e902ae04447ae4ee18cca3e0477084b1204d40363c0857d0bd551de0c29476a017402c41f900ca5034fa464b92809be337c4a41941b26da536ab31d64f13e6506cb1989db29b559861b58f14aca33754b285631a12635646f09630aca7424c6ac8de12bfe594ab2fd0931ab237849379652a5174a2c3f6541d964a507267ecb2519f950665929418a157)) (q (ReplayFast.packedGroup 6 0x57403a902b2d623204b5a86a90ef216b42be95f129320e2418080fb01ee3cec9a08fdb253a32e478c81112add5ad671c921f1d5e393cb5a92270fe21aa4ac087790b5a15f4af8949907121fbc0c4822d06025c6c3f187e50fd6057403a92210f6a3174b3293df2c0a4b0476e8f751ad23f0caf5945b1fb64c2ab5ac7e90f963ae294eccef0fc6057403a8ea1253a02dc72786592d6a3b7278cccb303120c043f180751ff20c9478c8dc523263b1c65780b701725cbe99592809ec71fc435495810ef216b42be95f1296e52641c487ef045a0c04b8d87e30fca1fac0ae80751ec618940fb81f924ea38e462e87cb2e5d3d8e12183010fc601d483b8cef06320c5413b831108d61fa412187790b5a0c043f18f3b27d23bbc16182c527961f0c3e2956f25061c347b1924f270531762be86a90fc61ed4766929b2dfe5a0c05a80871aea367c6b2568f96ca2d9c10f822323595b5e7dc96d721a54f1e6f88a290fd228d4a728f9b1bde4f1aac0d5810f961fc2ac0c7f10f8e5c6c3f587e32b0201d43f787f52e5e2de48e3922704862d4459e896913b237c4b208a632c9e356450f91cb290a5a3c57592771d4a28a4afc94e519ba42dc57a8a351f361f943f687651cf22f345f6922d12ae37bc9f594cf168a2d64abf931f1b1e430484f8e6f1f523d945f2948d25ea2d945b386750cf641a4a0455818fe21aa43f7971b0fd61fd412195f906021f8c03a972f2b020b5c01f87e52d1e1fb43b285a301ea03dc6ff959729ba4c0c62e93390302065c92781d9253231dc9d68ea11c9e371405b805d1a563d648048d8d01ba41ac6b28dc71aee0884abd915b0cb238ac2ed86e728155cbe18087eb0fd2386c8fc81f722c956063f887c72b015cb63f295e32ae25a9c25b9486ab035a3cb8d8a6312d21f8c4ec8df12c9e35643f58a1f2396521459e8aeb14521fbc3fa82432bf253945a887e91f36590493b8a351cf22fb49168b792b015a3eb8d87e30fd605743fa968f0fe21f1cb96568f8fde1fac62a92bf2e325a3ab96cb3d2e36298c4b487e313b237c4b278d590fd6287c8e594852c8228a43f787f5048657e4a7291151d4a1fa47cd8a3516a239e45e68bed16025b6485b8b792e5a2de43f7971b0fd61fd41218b51167a298c4b489d91be2593c6ac8a1f23965214b208a292bf2539488a8ea52db242dc58087e91f3628d473c8bcd17da5cbcb8d87eb0fea1fbc18080f701ea37fca6e8135249e5a84723822d19022de41218b51167a298c4b487e313b237c4b278d5900ea287c8e594852c8228a4afc94e5222a3a94b6c90b70fe216b458087e91f3628d473c8bcd17da1f94916972515da2bd458497311f362cf44ec8513278651fc5a2895716b237bcabf93eb263e513484490d32182557cb9357318ec2478c37293eeae5f2eec97f90c1213e39bc7d48f6517ca4fe498f8ddf16b22d14aa692e127d64f84868572da38e5cb44b489d91be2287c51487ef0fea090cafc94e50fc648b459e8bed179a39e45a887e9146a2c04b278d5923965214b6c922726955cb65dd92ff2182427c7378fa91eca2f949fc931f1bbe2d64aa68b4525c24fac9f090d0ae571d8491387ef045a5a848158e471f3248f46c88edd0dd61bc4372879f22b64f2c2b7877d1ec641329a5c7e50ec210e47cd846b13b2339c4ab8def27d64b845a28b592afe4c7c84490c1213e39bc7d48f6517ca523497a934b1f715ca6860970cae4f427ca46970aae4b27646f8964f1ab2472ca4296d916022fb44ab95651bde4fac9708b4516b255fc98f90892182427c7378fa91eca2f94a4692f519ea332cb91cbed263e4224860909f1cde3ea47b28be5291a4bd48a38fb89cfb2f346f8964f1ab2472ca428b3d29b22bac3f687f3177228a45f694e515ea522c5a28b592afe4c7c9fc90c525e63d9475f8e6f1cfa3ea2979cbcd0fea2f945f38bdd17be47745e8829f25e5356e5dd8d5aacf32cf4aaf90d32cf253d2ac0cbcd1d4a27646f8964f1ab2472ca4294d9216e1fb45758af529162d145ac957f263e4224860909f1cde3ea44ab8f651bde2f949f5948d29ea5602b43d6870bf249b2b90c4fb09fa195a758ceb12dcd588e7eb8e050c4e495476c9622ae3f1fd418c8d711a563e1c77587830afe57c29a2d3451f515c768f6970eae371f243f8516da9de45b2b59cc550fde37fcb59571981ea31543f792bf1bfe5ac493a57179c9e4eb28f8c57d23e15c56a2d8d04aa43427ca9057139f5239ba902c1b124095a863f7822d2d414a7e01581e7202d400e80180dd253d5c465f28bbf214247b4737970f9b9a3ea26adcbbf1ab53a063f78051044a3a0294fcd6504424a7aaf3d18f25fe579ab86d09f2e172f94a90ccff1cdd54763f2951d086654849ca5709a13e5c1e98f916d1cdd33fe7b28fa8a2db45b47d44d5b97761fcc6ad8cff1eca3ea47378ebf2e0b4314954955b9cf22f2a98bcbbf1ab5430e58090af29fe49dab53c7e51f725aacb534ea396da3a8a86cd0d917c537766ee90c29e9737745eb52a9a552430a6add2a917ad55fe5af8b72a16f2d7485b4ddf96ba2dca849d0931bbd49269248dde9bab37546ef4de1a12637827d7d2491bc139466ea8de0a13f303484f50a1981a42827d4cc0d1f513f2e7238fcaa25f44bc3f94cbb99763942898d13127c144d689a87eca55b3164956537ba6f6) (ReplayFast.packedGroup 6 0x3cb495c823725dd45ae59e971b14c625a4b2787e313b237c46ac95ff290a594c3f5807502ba287c51494e5222a3a948b587f50fd23e6c51a8f630fe62ee45f687ef245a2d44b798b51167a5c6c53189692c9e1f8c4ec8df11ab257fca429653143e28a4a7291151d4a45ac3f48f9b146a3d8c3f98bb917da48b492587ed15da3e7457a8cdd16f242dc97f934b168a51fc7518f68ade738e483d80f71b3a4afc5bc8aeb15ea33744ab90b71bde4bfc9f596f326953a8e9f5972592ae37ba925cb51167a5c6c53189692c9e1f8c4ec8df11ab257fca4296530fd6057450f8a2929ca4454752916b0fea1fa47cd8a351ec62ee43f987f117da1fbc91686a912ae37bc9f58af72cba506c85b924b256a045c08c8b7925fe4d2c5a29491299d492eb8d87eb01f603d407b8dff2b0145ae3f887cb22d54d2e5a88bcd16b255fc98f93f9218a4bcca90516bae361fac8b587e302ba2cf453189692c9e27646f88d592bfe521458080751c72287c51494e524a6594c8618ea516a242dc9138bcd0fea28d43f48f6317721fcc5f6922d16f24bfc9a58bdd17be477414f95ab231e4c7c9fc90c5213e39bc7d48f6525e62d645a28957278d45ae3f887cb16a21fbcb8d87eb01ee03d46ff80fb167a298c4b4964f0fc627646f88d592bfe5214b2990c31d4a2c045e68a350fca3d8c3f9876117722fb403a8a1f1452539492990b722d62d4459e971b14c625a4b2787e313b237c46ac95ff290a594c8618ea516021fac03a8a1f1452539492990b70fe21aa43f780f701ea37fc07d85ad179a1fd43f48f9b146a3d8c3f98bb917da48b44ab8def27d62bdca018b4516b255fc85e958124962cf4b2789d91be23564aff94852ca6430c7528b011452539492990b7245a28d43f48f9b179a1fbc116956521ba4a8c5bc9724a49753d486994eb27f2431484f8e6f1f523d945f28be717ba2f7c8ee8bd124963a8a8b5c7ed15da08b457a916b28c6562c5a28b592afe42f463090dd045a559467f4c6198ca318267fcbcd2546459c86094ef213e2de49fc8e6f25e633fa630cd7518c2553495196d6a8c727649f056d795da2c043f48f9b146a4344ac593eb168a2d64abf90bd2182427c7378fa91eca2f949fc94ef2dae53aa8b5d64f13b237c46ac95ff290a28a4a729253179a1fd43f487e5087201d49169227026a339c87e93071c8e56444ab80b5016e4f1c9518cf5168a463c5ac90bd29de45aa751cbbf2b563a8aac0c7e50fe61d8421c9227026a4cec67390fd06d64c1cb5985550ab651148ad8f40ad671fcc3b08439260a3f6488186cf0d9a3c5468b956b25820f2469b8d229ec71fc43e38f62ae5f06241808edd044635c4b974f638fe25c6c3f187eb00ea3d8cb5987cb1d715aceb8d87e32d661fac0ae80751ec638e43f687f10b4656043f783010fd2518c31281f718ba1f8c01f87b50fd6057403a8e390afa370494d8e4f01121f2c8c992b503b255146ce4c5d8f6a52642be877907123172a31d71b0fd61f8c0ae87f12b025acc03a8f631c72518c01f87e90f6a1f9491087ed0fde0c043f587e300ea15f4b658d3b08e23dd43a992c12536494490f4d3b8fd25b2c3f287ed0eca5c0c69d8d691db1518e3f48f9b146a5c6c3f18a1f2d662764916896914c6255c6f793eb29ea5acc575971b14c625a43f189d91be2593c6ac87eb02ba01d47b18e39143e472ca428b3d1452539466e8af50fda522c5a290d52afe56043f885a3296e17cca4c83890ef215f43f487b50fca48846f090a924ee3a9491387ef06022d4485b90d329d6363ca31847125823172a31c77917da4b6ca3187c30f8a356cb538ea298bb3174045929a9ec75c6c3f187ef0fd603d407b92db1bfe3d8c84194aa9a771f943f6876525b61fbc18087eb2e064dac98d924f1b3a060469d92989ec75accb8d87e30fd60574ac087f10fca03ec7b1803f0fde03dc07a8dff06025c6492781191b3a3f6c0c08d3b25315c5e33093df0d6e5c5a69dc7e90fd601d469d8fd503b207748774d3b8afa1aa43da87e524421f143e187ed0eca168ca438f070cb24b04344868f078634ec81154878fca19e476e86731dca521ab8cc7ed0eca1fbc180936b2add3d8e59e89692c9e5c6c3f189d91be235646f08a632d662bac85487eb00ea0574ac087f10fca1fb43b285a301f64b6c50f91cb290a49dc75287c50f861fbc07b80f51bfe0c045f694b729b21de4a3197030be22eec98d972d259a42d457a948b168a531c5a890bd16b253bc6ad8b7925e95ace3f8971b0fc61fac03a96b31ec61f2c75c4f63ae361fac3f1815d00ea5acc71c8f632e32315401f87ef0fe232cc0fb8d9d0f964ad2659c7ef031208b418087e300ea40acb588c812682487c6598dad1d5e08e46e28ff91ba20c9ab59cf632e361fac07a96b3049a1fbc62a8dff0fca1fc4ac0818901f65a84116902b19025ac49a08d6f034e43bc8c28cef0fc600fc11680750d5216b43bc81dd275a3a8494e8e4f010a3704b328ef52b761a3caba5719807e1fbc0c4822d0fca1fac0ae807505ae5c6495f8e392d66489c0708c5708d6043495784a91fca4e548459207281a3bd27b1c7ef045a560418087f12e361f8c3f5815d00ea52642d6877907123d8c31281f703f249d471c8c5d0fd21f2c75c4f639ec656043f8949907121fbc0c4822d06025c6c3f187e50fd6))) (q (q (ReplayFast.packedGroup 6 0x4cf48b594330fe2569c8fb4dd78fd2547c93980e3063257e4713805520ea327c65b8dd704ca3264b78933524da39da77fcde720f61fa451a94e51f3653b44ab8def27d62bdca01968b280a42cc8c78eff1f36287c91689571bde4fac3d1924f23d23e5c5a887f521da2fb45e68b0100ea4edc6ff96f522da5bd46ff8075276e3e6c50f922d12ae37bc9f587a3249e47a47cb8b510fea43b45f68bcd16020c0473c8181243a1fc4654860f0f4647a47bd936522fd32a63f68aed045a43749e1944d168e2d64a778d8f2182427c7378fa91eca2f94a468b7925e945b65dc90bd0fe23e2c3f68aed045a559486e92a327864304a26909f168e45b277fc7e91f2e2d444ec8df12c9e35648e59485160228a4a7294ed146a37bc7cd93eb15ee500ca02918f16762d145ac94ef1b1e2fb477f8f9713b237c4b278d59239652145808a2929ca53b451a8def0fd23e6c9f58af7280650148c78b3b168a2d64a778bed179a1fd473c90c1213e39bc7d48f6517ca52345bc92f49dff2ee45bc934aa3ff43943f294330ec210e467387a30fe216b4ad3952d25da456c6b384bf096212cc968909b0f8a18ac6f4cde91c415ca69a592f51772523473c9728a2db39bc5ac916c9f17569c3d191e90d323e2c10582111ba647fa7c5cf7b1ace4d96717836d29f53dee34c860f0ec21e8c6ba8dcb1c8e0ec431c8f7b1d9a384c9b28f8b2cce55242ea9194a0031fd46958eeb062a0c44b4c932b059640028b5c7f10f8e45acb8d87eb0fc601d40ae8e2d0672462408c80f91c723bfc654916f2c5a5c6c3f5916b01f21f8c0ae8075067239a43f487ef1c5a38e48c4811926c61ed47db803f089a1fc4927911f0c4a07dc959808925ee4a6c72785732949447eb8d87eb26c64c3c3f187e52c5a45ac07c815d00ea0ce473487e9231204647168fb70fde38e477f87f3244232a43b28247223e576418087b5007e11343f8924f0296489c88d8eb72d32413c12387e90f6a1fac19c857f0ae615e4877915b2aee41ac6b496faa09f413c8258db71f761fbc3f180751b320dac95992c10302487c94d4fbb9f76456ca7c8d66a0971d5c3a7904aa61f1f8c03a823701764bba77fd16b2e361fac19c80f926c61f8c03a9189023205747168fb71cd21fa43f78eff22d65c6c3f5833901f21f8c03a918902ba58b43f8924f1c7239a43f487b50fca113498783c920d645bc28986c50f6a456c87b85731a413bfe3f6945d290605f46ff8eff2c414c3eab48f75261d4d8eb8d87eb22d61f8c03a8339231204640ae8e2d26c632a4b16936318ba1fca654c7f3048e1fbc18087ed28ba08b470e93891bfe32a27e1d31f25ea356a62ec57d22d65c6c3f587e300ea1fbc0ae833923121fc435480f91cd21fa43da96cb0b5a0c0471c87e524421de43b28c5d2be2439c30f92c11eea35a47e18d1f1b3a45ec0c083c32dca4a629b1d62d22d61f8c9b187eea61f1db499d930f06d656829b1c57d2e361fac03a815d1c5a0ce48c481190fe203e473487e92d96493c71c87e524421de43b093630fda51746ce8dff1dfe35bcb87948b26114d8e3b087790afa55a4ad08f7529173f0c99d562da2d61fd412882cf179a2cf44b4971b0fc627646f8964f1ab21fac07c83392c5a01d48c496112c824b3488a8ea502ba39a43f48f9b0fde38b408c8a351c72287c9168a63291645ac9b187e50ec21d645a88b3d12d25c6c3f189d91be2593c6ac87eb22d603e419c962d00ea4624b089641259a445475287ef02ba38b408c87f529222bac66e90b715ea446c71c814b1b063cb473487e91f3628d450f922d14c63a8cb74548b8fe62eec73c8fb316a22de43f68aeb19ba2bd485b92ff2182522c7db8d83223e5a3c8c7931f27f22f9485096391f5237348f68bbf25ea2d645a28f6b27d6255c6f7548b8fda1fd473c8bcd167a2764a458b4516b255fc98f93f917ca4284b1c8fa91b9a47b45df93e12cf14ce66ff9322add32d44b8d87eb00ea0ce48c4811902ba38b45bc8fb7007e1f9421c87f5179a03e471c92272676339c6db8d991f725ba4959918f1bfe4ce495f931f1772533c6c793f925522d145f28b5921424bd49a29638ae1f1aa42d6833908e211bc3a78f75258217a4af883c92476195c8ad8e231e814d8e8b5971b0fd61f8c03a87ef02ba38b419c918902321fc435485ad0fca1d843fa825101f238e43a68759267a4d8cb8d87e30fca45ac3f5807502ba0ce48c487f10f8a1f0c3b080f91c72489c21c875919ce4cf4b55970f0eaa1d3435485ad249e41543cd8e7b091a17bc2f153638fda517470e8d9d1bfe321c2469362ae1f2d444b4971b0fc627646f8916b0fd601d419c9189259a2cf4b278d5901f258b4b0896d9231e590488a8ea5216e1fd41678bcd02ba39a43f48f9b1c5a046451a8a1f245a298c73c8b791f664c7c3f68aeb1b1e2bd48608957291637bc5a293eb16b253d497a90d3291a435c5f28bc1214247b4b8796389f6751747d9516b8fe21f1cb8d87eb22d61f8c3f8807528c63d8c3f992b92e361fc43f580fb0fca1d8463f54638f963ae2925d0c12e13463cb8456f3a1da57e295cd71b0fc645ac95c87eb00ea3ae43e587f0a57345ac3fa87e30fde420cb8d87eb02221fc407a80f71bfe43b43e58e26a2d73d8c3f9916b0d8a1f943b093ef0fe145ae8b587cb0fe13cb63f1807517ba) (ReplayFast.packedGroup 6 0x37c4b278d5923965214b288a2905ae2f34987815d00ea48b495a8fd101ea052c0a491631f0e28d4a72911525a22cec75290b325fe430484f8e6f1f523d945f293f9263e463cb548af727d6255c6f74c7b8fea090c3f18d830fd6315416b930f007e057403a8d9d18f6065c84080b703ce00ac1718fff1dd641bc0878289020646b471c4c7b8fea090c3f18d830fd6315416b930f02ba01d46ce819721020b8c17096b71dd641bc05a8289050e4bdc8d68c7b1c72040c7fb91632656511a968c3011bfe53726f4cf7d23c53b863f284392e361fac95a963d01f650cc6738cdb1fca4bb48ad8d67213612cc2588d191dc237a277fd2db1dfd3a0e3338e8299b743947ad84bf19b61f9421c87a30ec243949684f05a1ca3d6e3f284390f463d6ca01567b8fca10e43d186c50ec259eaae0c57d0d52570277fceff2e361fac3f1807502ba45ac3f28f0501f2462471c8e69249e489c3f494590f6a15f43f8860f0ef216b4b414f059dfe15f48b5971b0fc61fac03a815d0fca1de47828eff0ef21f947d987c70fe13ece7d9971b0fc61f943f5807502ba45ac77f877901ee375c07a87f10b5a52641c494b71ffa58f407d8f3b17762de45a88f9712d227646f8964114c6593c6ac8a1f239652148618dff16763a9485992ff0afa1aa4af88f1117da48b480986a90afa3e5c5a889691be2593c6ac8a1f2396521458087e3245a1ed4ad3926722fe37048ad91df086641e44ab93e109e6496c9e39467168a5b647e15013946e404c4ec8df1145228fcb278d592396521458093a9278a5b648c7931f1ab64bd45ac8b4525c24fac4ab8deea0275c6c3f187eb02ba3bfc3bc85ad22d615f435495f12d06589467781071eb93ece3f986c528161fc2782ce391cd24ad491387e9249e1ed49108f0528b23ecc3f854598a2251627e1cb59298e3f0a7fec57d0d5257c478887e300ea04446ce82e705c21fa464f8c9d2b8655848bf929b0cda35d47098ffd20260a2cb8a4dd7ae361fac07d8eff22d61f8c03a815d0fca375c77f971b0fd603dc6ce87eb02221fa46b787e50fe25b2c354939d2611375eb1e95cd1bae5c6c3f587e300ea05747e881491dfe57349e787e52c7a3cbc07d87790afa45ac8b682f923725c6c3f587e300ea05747e881491dfe57343f2963d1e5e1de42be916b1e1e0be43f89499296e569cb65860f2d060e24671915b1b823c1c6ba843325363c947278e13017602240458631232606147fe929119724c249958cd92702405a8dcc7f10fd25264a5b860f0d520c649bd8317071246c4b41929b237235d421994af017602240458e13272a4cacb7a516dab9a3cbc3bc857d29ba4c6c8288fb30fe1375e3f687650fe2183c3e187c52a3a3c1ab7ac185202d3ece30796829cef19a44014eff9dfe1f1c3f84effa2d65c6c3f587e302ba01d477f80f91cd21fa471c92272312493c3f28e7712d25c6c3f189d91be25904531964f1ab21fac03a815d143e472ca4290c31dfe46249668b0129da4cd48b58f9716a242cc07c8e6902321fd41678e2d179a1f9473c8fb30fda5b7c7c887652156463cb7a971b0fc645ac3f580752312493c0ae80f91c72489c8968e2d023239a43f487e52866375c3f856f5977642f48608bbb0fea39e47cb8b510fd23e6c51a8bcd143e5c6c3f587e3245a25a453189571bde4faca7a8b4716b253bc9fc8be5214258e47d48dcd23da2efc5bc92f49cef1fcc21c87a30fca553c3f895a721ca500a6ebcfb32d99500e3f28f750ec254b277fc7f51dfe1fcc121971b0fc61fac03a940322d63e5c5a887f51dfe1fcc73c8bbb17da2f344b4971b0fc627646f8964114c6593c6ac87eb00ea057450f91cb290a430c5148b011bae39a4a7294ed266a42cc6f8964f1ab2287c8e59485160228a4a7294ed1f2e2d449168b7925fe430484f8e6f1f523d945f293f9263e463c97e8957278d500e3f48e1b02223ae47139275193e042472152fda1564bf4a024dd7a2d63e5c5a889692e361f8c4ec8df12c82298cb278d59143e472ca4290c314522c046eb8de729ca53b499a90b322d65c6c53189690fc627646f88a1f17da3bfc6eb8a291bce539451a87f313b237c4b278d59143e472ca428b0129da3e6c7cb8b510fea39e45dd8bcd245a255c6f793eb15ee500ca02918f217a430484f8e6f1f523d945f293f916f24c7a99ad5032d164bf67c892fc9baf5c6c3f580f701ea3e6c8b58f9716a21fd477f87f31cf22eec5f68bcd12d21f8c4ec8df12c82298cb278d59143e472ca4290c3245a04d46eb8dff16f22cec75290b325fe430484f8e6f1f523d945f293f9263e463cb6c93c512ae496a6ebcf9716a21fd473c8243179a27646f8964f1ab2472ca428a2916025374713830129ca2cec75296d92166463c85e90c1213e39bc7d48f6517ca4fe4a778b59168a255c9e34effae361f8c3f5807502ba45ac3f284390f463bfc71c8e69256a489c3f487e52a9e493c3b090e51eea54b4ad387f09dff5c6c3f187e50ec245ac3fa87eb00ea057407d8eff0232386c7e8963d26e247fc99e4effae361fac07b927501ea03ec8b589690fc627646f8964114c6593c6ac8075143e472ca4290c314522c043f2922d16a23e5c77f971b0fd603dc3fa90ed24ea03ec3f187e50ec245ac3d1843902ba489c0a58149026a339c6eb971b0fca1d843f580fb244e)) (q (ReplayFast.packedGroup 6 0x3d408b92b4a2d74b6c8b58c7b2e361fac77f87e302ba01d43f894012e2e5c6c3f187e522d631ec3f894010fda168c3f5807502ba4da407c80fb01ea03dc3e396ff2e361faca00916b18f61fc407d87c30f8a1ed43f292210fda168c34c87650c1e5b2c78395c11e9e3834219836b1cda506ab7fc7e902225bfcb1e91332e361f8c3f2876522d61fc463d87c50f861fac03a815d022258f4a8e8de726d21a64a25860f0d525c0c9b590870daa3844756926b270248a468f57179c7239a495a92270fd2493c3f294590f6a1fb42d186990eca512c30787c30f8a5c5c7ba83b1228a0f24346964b271a38dc9ae8f4d224e552c31791e2ae2f1f143e187b50fda168c3f287650c1e5c6c3f587e300ea44cca8e97172aae15cc05e94dea8035c6c3f58eff18aa45ac3f8860f0fc601d40ae8c7b0fca1f0c3e29401223638e473492b5244e052c3f4924f022e04646ce87b51c9235bcaa787f31fb605fc8b18765240e1d747c2938f25de555c11c8f8124ae32d48f351639dfe5004b8d87e322d631ec3f5807502ba38e473487e9256a493c62a8d9d1ade1fc43e287c30f6a489c3f295a72d963c147ba91630fe5553e3f2954f1eea59eaa00d71b1dfe1fc43e387eb18aa1f8c3f280f901ea2fb45bc94010fe62eec6c195b10fd228dcb7f8b3b1a221d943a3916b1f2e2d444b4971b0fc627646f8964114c6593c6ac87eb00ea287c8e5948515da49dc75290b325fe379c0a5811122322f2c77f87f10c1e31ec987922d1b7e33bc7f68f3f2182427c7378fa91eca2f949fc931f231e37e466e4dbf8afa052c08887e3007e057403a8dc11b7e4a6c7278f39011602249d6967d03b24402688d71b0fc61f943f5807502ba56c43f481112c7a25a44ec8df1143e28dc6f38d83179650045dd87f31dfe315407a8b7901f22fb407d87f1110a1f143e187c714c6593c6ac91cb290a45acb208f9716a231ec91687790eb6440c36a94b11676458c67787011c222f7c68887790afa1aa444287c50f86183c9c0951d279a43ec2dd96fd1c19344657692771d4a42cc97f90c1213e39bc7d48f6517ca4fe498f918f1bf233728b1c57d0c1e1f8c01f971b0fd6057403a8dc11e0e4a6c72793ad03b207448b155b19b063bfc3f1971b0fd61fc403a815d22d631ec01f87e52b621d743a287470f6a1f143e1860f0fc61aa42be8dc11e0e5704688905122764a6c8d986690cca3e0427b8ee522a956c663d87b52e361f8c3f292211f36360c5e5940117761fcc77f87eb18aa03d45bc80f917da03ec3f887c50f861f1c531896913b237c4b278d5900ea057450f91cb290a28a48b5860f2c823e5c5a8803f245a5b2c2be8dc11e0e5704ad8929b1c9e440c05a93ad273207640ee81d122c6379c83d8a3529ca367488a817f207e37fc59d8ea521664bfc860909f1cde3ea47b28be527f24c7c8c796a915ee5c949f556ffa106530aaabc7e302ba4bbc97b86b72aad458e913808b011254748804d83a8021fccb8d87eb01ea3bfc98787e300ea0b5c6c1824322c631ec3da971b0fc61f9491094010fe63bfc3f580fb01f21fc43e287c322d6183c01f815d00ea1aa4b65857d1b823c1cae096ff2536393c33486650cda02d405e93ad1a560774a3b8d651aea4d1c77293af0eba45d48c8852b0a62417a9d7c7e52b6245341b48ed8a2c71fa470d81111bce4464a41814b032e458c9d75401ae361fac07c80fb0fe2221463d87e50ec24122a0dc7e51f0214ac7208fe498f74b6c63d87ed2e363bfc3f885a30fc61fac03a941b0fca1d948b594012e361f8c3f580751dfe506c3fa8d8322d61f9463d87ed0eca4c3c0ae8243298a1fd473c971b0fc61fac03a8eff28363e6c8b58f9716a231ec4b4964f13b237c46ac8a63143e59448e5948515d649dc5148bcd245a03e407a80f717da42b451a94e515ea5974b4590b30fe21f0c3e2912b0f8e2eec5bc92ff2182427c7378fa91eca2f949fc931f231e5b449f589571bdd531688d8e39256a489c0a5924f225a458c3f8860f0d525b34664866b22fe558467794c4a8031fcc89a8f778d9a1d443f6855f0f461d9434c87c30f8a599c7bb8f792a965114a00512ba2d65c6c77f87f118f61f8c3f5807528361f943f685a30eca599caa5860f0f46157c34c914122563ddc87294f71aba468c2f794452ac2471473b50ad8fea090c16b90ad25aa3ac2aeccbed269531eeb8d87eb1dfe1f8c03a92db28363bfc3f187f10f8a1f0c3e3888525b645acb8d87eb02ba01d463d8bed01f257643aa87590e92539c71c541b8fea1fac3f48e1b0222590cb134c7bae361f8c3f28c7b0fe61d843f587f122d6057403a95a71dc21fcc8b590e51dfe1f8c3f895a72e36298c4b489d91be2593c6ac8a1f23965214b288f9b245a1f944ab925b278a44543d184391772183c7cb8b510fd61fd49278111022e04648f38a35292237bc5bc8b3b27d63a9457b90b32cba506c97f934b168a57445768699270254dc89194bf1cca1b3c91494fa98f73e6c8b58eff2e361fc450f8c7b288e569cb8d87eb0fc61fc48b587e502ba01d43d1876121ca3b8492796b71eb635c405b922722b637a2b5bc7f504865c6c3f58eff18aa45ac3f1815d00ea493c6ce8f5b2102489c17196b7016a549497b544797765c6c3f58eff0fea2de473c824322d61f8c7cb8b511b063154531896913b2) (q (ReplayFast.packedGroup 6 0x36ec8e653c38fea39e459d87a3249e47a43e3860f1f2e2f345808b5121c2372c576918b15ea2c24a3f8b4516b253bc6c790c1213e39bc7d48f6517ca52345bc92f49f17287c6f690bf27b6472ca428b0129da1fd487687a323d21f1c2d68bed1f2e2f3435a8b51045a37fc7c590dd15da4f0c94a8af5161251fca02918f28022ee485e90c1213e39bc7d48f6517ca4fe45bc931ea80343943d185ad0c1e0c0490e92d90cca18b431c91e3294e1f148c886cf1e894d863f287f126c21fcc3b0940128ba3644b8d87eb28022de4a2e8bed005231646b4815d1ce64ad43f880751cd21fa49b087f317722cf44ec8ded143e42fcaff8e5114c6521485390c31d4a38e491387ef045a4edc63d8bcd0fca45ac58090e708d6492a6c8cd9122064fba6c8c7e508d65c6c3f5940116f251745f68029006e01d4739901902ba4ad43f88e690fd24d843f987c70fca1d8421c8bb9167a27646f68a1f217e57fc7288a63290a429c8618ea522d60f2c9278e39244e446c6738d911e1e3d0469a915a9b231f9421c924f0fd6052c91387ef045a2cf43fa89d916022d4490e907106220c5497c91f9036e2bb49ea94d7216e4bfc9a58b4528fe2c2457a93db2599492e3e387e50ec210e492789d919ce3b247238b5127b64b3492990b725fe4cfca308cf524953b267648d911e2a456cb0195ef09c63b128fcd29923f2416aa00d3610fe639cc3fa87e508d65c6c3f5815d256a1fc463d87ef1bfe493c03a8e391cd21fa46ce811921da1f943b0843922d60f2c9138ce727763c3c7a08d3522b54d86b8d87eb02ba39cc95a87f122d601d43f78e391cd21fa43fa824318f6298c4ec8ded143e42fcaff9485167a394485390c31d4a4d8408c93b917da3c0c116940118ca319c9565401ae361fac0ae8e73256a45ac3fa80750fde4edc71c92271cd21fa492787f126c231ec53189d91bda287c85f95ff290a2cf472890a721863a9408c824327722fb47818d690052559c17182e916f22eec73c8bcd16022d449ed92cd24a642dc97f90c1213e39bc7d48f6517ca4fe498f918f16ca07fc0148c59045a1fd435a933f1a563bac2bf9202aacf1fbc0c4830104860f2c11687e5190240acb50921d2ace391cb028ec91ac610b4a008765240e4a0480b8f3325bd3c0e5dd87ef03120c043fa8e7904860f2c3f5924f244e08b459e89d90fca2c045a88dff1b3a320481596a1243a559c7238f031f3235c49ed8fb9259a42cc9298b511dba3ee496c862129653c0e7228f031dde4abc9dd53b9859e38749dc53618fea090cb8d87eb02ba39cc95a87f100ea39a43f48e39244e31ec3f2916b19625174014846b2e361f943b084390fea090c3f587f1249e057403a8e39244e1fbc116916b19ce5cac17194970fea5c6c3f580750afe15bc775915b051a0a2c6c88e131c8e4072ab3c7ef06020f2cb50921d1c8e5814ab34cb18fca1d8421c87ef06020f2c9278dff1b3a5a846b793bb1c8e559e7648f749ce71fbc3fa971b0fd603dc3f88e732e361fac3f780f701f608b403a87f50fca45acab387f30ec232c412a90ed1b3a013c9b0809f2b2132c6658971b0fd603e43f895670fe61f1c3f2876108722ee40ae8c7b0fde03dc6ff8bed01f608b403a93b7167a27646f68a1f217e1fd48b586b516022d4453195811bce41ec86e95652bfe4a8c9ed94852c824b3486192531d4a42dca598b6519ea5c5c2968ce699632bb4adf971b0fd603e43f895670fe61f1c3f2876108722ee40ae8c7b0fde03dc6ff8bed01f608b459e89d91bda01d450f90bf0fea2c045a8916b14c657e4aff948521864f547528cb1167a2bb4adf8a6313b237b450f90bf0f8e1fac3f787f52bf257fca4290c31d4a1f943b0822d00ea4edc5808b51026a4374ab293db25464b3492990b729662d945b38cf50cf619d464392de99633f44b1e8fd321fa41cc0a5814919ce3f8c6589307062a4be472394d7204a42dc05a80b7254633d4a594e738fd2386c3e396f2990f33a48e653698fca1d8421c87ef1fc64eec7008e06a7771fbc0be93bb253248748fcce47280152ce5e6918f217a430484f8e6f1f523d945f293f916f24c7aab3d16b2e361fac3f8815d18f61fbc07b8dff045a01d459e87f52d62320481596a124ea391cab387f10fea52ccb8d87e50fd6057463d87ef01ee37fc3fa83012d6249d46b796a11c8e45ac3f887c729ba493c7648fbca9671f1cb8d87eb02ba31ec3f780f71bfe090c1808189045a320403a94dd1d2636a409a831523d6559472282c3037e52caab3caed2ace27646f68a1f217e1fac3fa830123f257fc7288a63290a429c8618ea50486487473c83cb01f603e49db8bcd0fca2c045a884390ec21f1ca6e8e931b52493c09a83151d9250048f5852b0a5a55949ed92cd24a62bd485b8b091ade0f2c5f68b510f8a2de49b48b6727be463c2bf931f190e363c860909f1cde3ea47b28be5291a4bd45ac8b4528fe2c549728f35036a39caab3c7c704861fbc180921d045a40ac64083cb00ea53747498da9026a0c548f581890602090c11695651c8a3c0c161928321be06ec87795670afe35949ef8d75192a324c10f8ff72e5d4da6110956d1aca3d146ba86cf1e2a3b749129254ae2f1f943b286b516ce33d466591bf0efa521a7ded2451f7950063f28ce720ca3e6476e915b1dff15bc9ef4c7b8fd6) (ReplayFast.packedGroup 6 0x593c4ec8df10fd60444b298d592c3e58448618b01259a53b499a8b3d24a642dc08c8117249e1fd48b583cb0fe216b43f78d6907063674864817d27762fb478782cf035a4c8c15a857f1e8532c623587f52e361fac08b93690232090c9dc8bed22d6489c3f88cb1005235a43f78189060239e45a88a631c36259cb2789d91be20444b298d592c3e58448618b01259a53b499a8b3d24a642dc50f924f0f8e1d8421c8b79179a16b411686b52b1e339cb9590e705c63b243e187c51c8e5aac80e903112ae463c641931f1b1e430484f8e6f1f523d945f2948d25ea2d645a293c712fe03246958eeb0afe480a9b4cb512e36298c70d89672c9e27646f887eb0222594c6ac961f2c22430c58092cd29da4cd459e9253216e287c08c8117249e1fc43e38b790fea45ac1e587ef01f203ec09d80f7026a49d45f68dff21da35bc9b4852b0a5a255c97481350276493c3e387f5079616b43f7822d0d6a0c04640902b2d423a4c6d491eb2606391c18a93611d8a0fa41c18dd91f8e3f246cc853f203e442c20f8d7d2322431c4014ec59e2a358ca058f451d8a46ac3e287832ada363496c93df0d1e15fc2b785d92afa402468a8f0d1a554ba65dc92ff26962d149e3897f12fa4ba420d80c9254652ca863c79b23c55ace983876108724ceca8c96b30b86431c6e451b78d6a0fa41c1952ea96733d4a5956858232493c6ce90ed26d157967878d31a2264e9a864d22719ce046492787c70fea0f2c5a88d9d21da4eec78791bd22263ee492f94b29e873d0cb7750c786e6431c8648d31198a188caf24d319e2a43d469f8d0b1a624cc270dd16b0d6a5c6c3f5807502ba386c2be87792d0a46dc3f487f10b5a526430795f108020ff4a218eab1d06195c71a8d670f624b6c6925685a2d6386ca0a971b0fca1fac03a87ef0fe247c43f481112106498c3e385ad0ef24b6cb424d258fca10cc332971b0fd604449be963d213618ac3148f251a4a14748ba8fe4ad0b1fac75c91652d0a03dc0fb94ab0fe547c68f892212581386e96d8e1aae5f087cb9753618c463e828fcc7e508721d848fc4e1b8fea5c6c3f5815d00ea45ac70d93611f2e5c6c4ec8ded0fd601d40ae8a1f217e394463d8bcd0fea2c045a8916b14c6336c88d8e391cd24ad4913814b2bfe493c08c87f1290a569c85390c31e0a1fcc5dd82431cf24ee45f691ef19de5664776918b18b200a49ed92cd29da4cd48598ebf167608b40c4820704024c4c99f80b5014202ec6958e45232e402c99592af283a32eaaccd16b2e361fac03a815d26c2336c71c9227256a493c3f891ef0f5e33bc3fa8c7b0232569c78287f304864ee45f68e79177627646f68a1f217e39a4aff8e5114c6521485390c31f2e2f345808b511d26566270dc7e91c36044475c8de72232038c18c92752a3e49cc0a58ff504aa027c05280a7232e1fc49b3937f193e41d47758e43196e32641658105235a08a46568d65005659b29b3c7c71c4d59b60f78ffea3173e5c5a88dff2b332cec75290b31d7d47be89083cb0fca58147ba91ee99b745ac1e593611f2e5c6c4ec8ded0fd601d40ae8a1f217e31ec5e687f50fca1ad45a88a6301f203ec07b8bed0fe2183c2d694812b4e336c3f98bbb048639e4acc963d231612fc26192d116762de49ed9641239628a4a4290c31d4a42cc97f90c1213e39bc7d48f6517ca4fe498f918f2db25394071831909ea13c4276966d23a6581496c857f26ce545491294a70cd23cc48e08d67081e1a6c3e294731aa634b28c5d5a71f2e27646f68a1f217e1f945808b5114c651648f78cef0f5e568c7088b3b23d22de48c58d6706fa4f6cb2091cb215e521475290b325fe430484f8e6f1f523d945f293f9263e463ca6b93d52df22bb28f7c7e528b252042d6860f0796581496c93930cd21994a8a8cbf085a48648f387c522e954569129514ab333e5c6f68a1f217e39445808b5114c61fac92781112bfe521485390c32b322cec75290b31d7f3e5c5a88b7925fe43049ed92cd24a6463c98f93f917ca3d9475f8e6f0f8e3ea2accd5a70b5a183c35a8dff0602487496c86690cca18b431c863723c6426c3e187c50a1e456cacc83fd23de200a66dd3610fe2569c2d6860f2e361fac07d916b079601d40ae87f50fca1ad421c876121ca336cb8d89d926c21fac03a815d0fca4f6cb208a63143e37b485f91cb290a430c3f895a701f22fb407b80fb1f2e31ec5808b5122d6493c08c81351b3a4b3478294ed0a5a4cd48598f8b1b965c6c531916b0fd627640ae8c7b26c203e407d80f70fe24f6c9668f9716a2590450f8ded217e472ca4290c3160253b499a90b30fea3e5c5a88a1f13b237b485f87e527b6472ca428b0100ea493c08c81351b3a569c782852d1f162cec929918f21da1e8c8f490e50ec216b43078bed07961ad49e18e47099e3df405a8dbb016e34ac6e19259294e0ffc3678ec51c2e5014a054dcb97723e5c5a88a1f13b237b485f87e527b6472ca428b3b24a6463c85e87a323d21f1c3078bcd1b9627646f690bf27b6472ca429253231e42f47be80b5252a430484f8b792e0d372e8708dcb15da462c57a8b0928fe2d145bc934a99b73f44b1e814b02924dc4a198cdb1e0a339c72392ed24b251146b39591070635d48ea80b5017a02dc05d840f1c2613acb3692d90afe4e7c1219000a80b36343c190049b77)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x359c31986412a32512432e5729979a1fd45a89253231e4c7c6c78b4516b25ca2898cf9b0a7a44c2acfc60f197e0fa492a94a72b3e18f483353698fca5c6c3f593690fd2044493181550fe234dc3e3911b0fe64b6ca554d37a6d21fa43fa971b0fd604443f887ef1a6e1fcc12193b4a9571fac08881550fde4ad463d80f71bfe5ac4a55511b8ef21b14a0592db25694ed696d87c72bd134de3b0971b26d21fac3f481110fea0c6493187f10fde4b6cb6293eea6d31fc48b59369282a47c43f25369a5b61f943fa93690fe6090c8b583cb0fe21fbc70d86b52e3634dcad196051bbe4ed488d847126fa11bc72994452582489496153b5a2d60f2c3f887ef0fea4da43f982431a6e568cb02822d1c361ad4b8d87eb20f6489c0a4911b276a4ad4729815f236e511468d972f21ce551c9618ceb23065c04912572f8fde1fcc12195a306025374640902b0c425cbc96c4ddfa2d60f2c12195a32c0a1ad4b8d87eb1f4e01ec6ef8d6d18f63dcc8db8cdf288a4b04aa34ddf84860c046ff956ea2375c6c3f587f50fe21fbc07a80f70f8e4b4269bce1b1a6e3e9c89c4d37979a1fd49b487f31cf22eec5bc8b512e36298c70d89672c9e27646f887eb0222594c6ac961f2c22430c58092cd29da4cd459e9253216e4bfc8608a1f0232045c12187ef060208b48b58d3727722fb488d82e9213e39bc7d48f6517ca4fe498f918f1bbe2d945b38b5903fe19d46cf8b4528fa255c9e3511ba6d234dc88d87f50fe65c6c3f581170232090c9dc8bed14c6386c4b3964f13b237c408896531ab2587cb0890c316024b34a7693350fe245ac6b491b71e0638e288dc7f50fe65c6c3f581170232090c9dc8bed22362f3473c8bbb16f22d445318e1b12ce593c4ec8df10222594c6ac961f2c22430c58092cd29da4cd459e9253216e4bfc860924f0fde0c048b583cb0fe208b435a9303190240ac7a487f32d42493c3fa85ad244e0234ab34f499c724cbc0af8d1b2e5e19743108f489a6f2f343fa93690fe639e45dd8b7916a25c6c5318e1b12ce593c4ec8df10fd60444b298d592c3e58448618b01259a53b499a8b3d24a642dc97f90c1022e1fbc8b580f901ee2fb46ff95b31e931fbc11687f32056287c4ec87f51cf22eec5e68b3d16022d4484f8e6f1f523d945f293f9263e463c6ef8b6716b219d41108b4528fa255c9e34e899ace3a247a45369ae361fbc3f887c7274611acb8d93690fe245ac2d687ef0d6a1fac69b96b303ee07e493a92b5236e51142ba9202ad6734dc9b4971b20f61fac3f887c70fea45ac1e587ef1c361ad487e94dd060232f491394452d6613acb024fe799d6460c7f34d37a6d25c6c83d92270ec210e467387eb167a386c4b3964f13b237c46ac8a63143e59448e5948521863a9451487f10f8e2de43fa916b07963e6c3f786b516022d4469b90e703ee07e48b2927529ca4ad47299253216e44c45a28b592afe4c7c6c795472b46090c1288bb92bb1551eaa393509a6f1f1c1e585ad0d6a43f4a6e8f410602456c2b7959322061b3cad18d3724464b041c196eea6d31fc43e387ef2e364e8c235971b0fd645ac3f89369196238e48db815f265e446c5a88a631c36259cb2789d91be20444b298d592c3e58448618b01259a53b499a8b3d24a642dc50f8119022e493c3b0843916f20f2c2d687ef0d6a54648f58bb925fe3c247f1968521ce4322b42c7f126d232c48b586b508720f2c99787611c365c6c3f58e39236e446c08c8117249e1f1c3fa87ef1fc65a149dd972b21d20b3c70e82b507120afc15c952f1f8a46d470080cd1c0e5a648384f098fe21f1c5bc8bcd0fea45ac3e28f9b167a1fbc70d896716a25c6c531852b0a5a44c45a28b59269655fc5f6931f059e094470e82b527f20afc86292f325e242847378fa91b9a2f845e88bbf25ea2d947848b66a263255c51a8b0125c24f1c9f5954d21a244c46ba8d3529c547aeb8d87eb22d638e48db815f265e046408b8111249e1f1c3b087f5079616b43f7822d0d6a090c8f593b91dfe439c1718dff00524324295852d1c02407c9b092cf1e2a3bac7a293cb0f8a15fc3c1865f0cae40143d58d8d1006461ca7050c99c023b2277fc7ef06020444927902b1d264c0c70b8d1b22b63b7477f4cb188d62d44b8d8a631c36259cb2789d91be21fac08896531ab2587cb0890c316024b34a769335167a494c85b8b7919622ee497f922726d2287c08c81170fe21f1c3b08439179a1fbc8b5958f19ce4eec8648dff1ad25cac70e921312ae518467a90c1231e4c7c9fc8be5214239bc7d48dcd17c22f445df92f516b22d149e3906d1a6a47da864ccb1244e4da49278761087245ac1e587f10b5a1fbc1168e1b21925cacaf283e70c464ccc7e587550e9a3ca469c92ecabcb5c6c8b58e1b167a1fc49138cb117721fac21c876126d24324b9587f5059e046408b8e1d056a0ae46738b5114c6259cb2789d91be20444b298d592c3e58448618b01259a53b499a9253216e2de497f814b2236287c92787c7179a0f2c3f7822d1e2a57946ce921328c233d4860918f263e4fe45f290a11cde3ea46e68be117a22efc97a8b59168a255c9e3897d291241b404396991e5241dc9768f0f2b254eee3f581190fea09448768d692e5557966b795e527755cae7a183e722713d0e3b08f1527dd43265dc922716a25c6c5318e1b12ce) (ReplayFast.packedGroup 6 0x42a48578ea513b237b485f95ff290a536485b87e525b61fd4b9491c712ce37c496696df168a2d64abf931f1b1e3b2412182511cf93b26acf87ed0fca5c6c531916b25b61fc43f5811113b22cf4b569729238e259c6f892cd2dbe2d142358117249e1fbc3e287c30b363b24b9187ab1bfe01ecb5f852b1cca4b7ab5fc7ed22ba166c82290e3294e111c9d55723967a567cb8d8a630fd6044450f89d91bda42fcaff948529b24b6cb569729238e259c6f892cd2dbe2d145a88b592afe2c043f68f9115d63e6c51a8dd5215242bc75290b716f24c7c6c787e508721d9492787ef0fe21f143e187c70fea166c8b586b51d9233bc3d58e231d2639f43aa874d1a7e3fac8df8d230a56399496f4ec98fda1f9459e8a1f13b237b485f95ff290a53645a88b592afe2c047c88aeb1f3628d46ea90a9215e3a9485b8b79263e363c1e587c7179a1fd42cd86b52bde3b2466591bf0e9a5c8c73c8e7c9d93456c96b527dabde4b643f284390eca0f2c93e8ce71fca0dac8ad8ec920d6342cb5f572996f21f9421c8b51167a2c04acf87ed1f222bacb8d8a631f361fac50f8111146a375485490af1d4a27646f690bf2bfe5214a6c90b70eca493c8b587f10f8a1f0c3e392db0b361ad4913813310424f6c966846b2676339cb96836b2e523b245f6874d0fca1d9421c8ce71b6e585c1d796eb088e4eaab56d71b14c61fac0888a1f13b237b485f95ff290a2c04acf87ed1f222bac7cd8a351baa42a485787f10f8e4b6c3fa80f901f620b409d8bed2d5a2d4459e8b010fda3e445758a631f361fac50f8111146a375485490af1d4a27646f690bf2bfe5214a6c90b70f8a1f0c3e392db27b64b34b968b792e515ab65bc90b927b64b32b96c7e50eca2d945b3972d290e1dd42f887372d5941163f284390eca49f46738dd306d6391c76451f98fca1d9492783cb0fde0c040c0921d23f24a6496c852b0ce6521cab695fd0eea17c4b565713a1425c4a8a5c6b5274a1fb43b283cb0fea166ca2c914b0766474c6cd8513208a19ac8f484112c5e419467787ab0f6615fc3d094531cca3bac3ba9149051e11e482b4f9f9ace342c7cf572996025ca289fd2ff1cf95ca6b6f9728ab3f45acacf87f10afa525aacfd71b0fd6567c3f48155022244fc7fa959f2e361fac3f487f10f8e4b6c07b80f502221fd40aa831926d231cc7809073193e04247215369a6d245ac3fa959f0fd25c6c3f5811102aa49cc35a950d1c9e1fc43078e8325b61f943b087a3087203ec83d963d2b1e339c9369671076647da7fad71b2b3e1fa43f887c725b61fac4ec80f701ea4da48b586b502221fd40aa950d1c9e183c74185ad0632038c7fa926317da3e5c70d896716a21fcc5dd8243279e4b44b8f90751c2a2cec958927516f2327c6508c9d12ae3bac92d825f1a563e9cafb925918dd44fe96d92b4a7732d14b8ecbe516b2428497a8e6f177e5c72b18c60f10063e043d592d8ab3f1f9470d959f1f4e44e2acfd36922d6255c5bc8e1b12ce593c96d87f52e36298c3f887c72b3e1fcc4ec8df12c621fac9dc913f256a05546ac95ff290a430c8db95a7048639e45dd8f9b179a3e5c5808b511f82287c51494e529da4cd485992ff218247bcad18b3b24b6494c5f6918f0eb21d2498f93f917ca42847378fa91b9a47b45df92f516b22d149e38db729c547be1e59605288a47ba89fd3692b4e1fd43f98bbb1f363e5c70d896716a25c6c3f580f901ea03dc5f689d925a22cec5bc895724b63e9c89c525bac9e1fd4b8d8a631be258c46ac82431cf22f348b587eb20f6287c0a591cb145252148618ea521664bfc860909f1cde3ea47b28be527f24c7c8c796d9278a539492d80e3063242944bf897d28fa44fc88582d519494ee63f893690fea567c3f9824317764b6c8b58e1b2e361fac08b811927725c6c3f581111c36259cb278a1f217e57fc7cd8a352126298ca4290a72186493c3f887c70fea567c3f98e7917764b6c5e693691f2e2c045a8916b01f22fb44ec8df1259a53b499a90b322614ee69dc8bed0fd604444b3964f143e42fcaff8f9b146a424c5319485214e430c92787c70fea39e496d8bcd1f2e2c045a889d91be24b34a769335216644c65bc92ff2262430497e9708ab3f4b6c8b583cb26d2386c35a971b0fd610e43b090e50fe216b430795a729021f143e18f752b3e3b84b8d87eb0222386c4b3964f143e42fcaff8f9b146a424c5319485214e430c9b48439249e479c3d191e90232045cacf87f50fe21f0c3e3916b0f8a5204ad3860f0b5a439496d83cb1f2e1ad45808b5113b2500c6f89227259a53b499a9131216658447d3807b259243b434a94011c3a1d543a69211241657f4744540196f23e5c5808bed28013b8695a8f73236e51146b18f151c7a46ac6c6951907961ad4aa38d6729be33bc3d58d9b23f615fc9528f44ac233dd43b083cb0d6a1fac71c932f236e54646b18f152c3f46ac6b3559fa6d245ac3f887c30f8a569c3b092db1c365c6c3f580f901ea20b407b959f12ce593c4ec8df11ab22fb43e187c725b61fd47cb8b0116a2298c3f5924f02220464b0f9611259a594c8768a1f218653b499a90b316f244c4a00559fab3e5c6c3f5882d0b5a04dc770559f9fa23e9c89c5401ae522cec6ff87a323d24394a408f752b4e183c2d6876108720f2c35a94012b3e358c78a91ab260a)) (q (ReplayFast.packedGroup 6 0x1fbc3d187f10c1e520c0cb8d6f18aa43b48b5875f0abe571421886cf297e1bfc840828f05c63baa7bbd71b22d62f343f887eb01f603e47bb8bbb0fea1fcc73c959f02221fa492c87ed105a03dc09d811924ea43b4ad9860f0fde0c04312921d0fd604443f485a30fca3d8496083cb0a7a3e3aad9c6ad0fda168c3f287652b661fac0888a1f13b237b485f95ff0fd23e6c51a8dd514c652148538aeb24ee2de45f68117249e2d4494c8f970d324f6c9668af52cba5a2c85992ff2182427c7378fa91eca2f949fc931f231e337459d8dff25094a663f581170fde37fc0c083010fd604443f4921d25b2577c94c87e50eca0f2c92787c50bb6175c3e194870a22418c83584b31a3a415a942c301243a4b648e986370c6618e49629284a4b31fd43f5811924ea065c07b90ed05ae4204171810720dd3ddeb8d87eb023249d46b787f50fca045c3f8959f22d63ddc30786230fde52447de87ec9eef5c6c3f580f90fca1d8408c92751ade2fb409d80f7105a03ec8b581110fd20f2c92787f10d5a3ddcb8d87eb0fca1fc408887e92b3e1fd408c9275032e03dc8768135027603ec08b924f05ae45ac72494910fde4964171810720dd49663d1948108721d846b783cb0d5a1fd48409311221e542c9828fd91e2a1b3c8a183e9070654548ad9259233a37627bbc7ed0b465cb43d196670d32571489491e924763ddcb0f572d96a21fac0888a1f13b237b485f95ff0fd23e6c51a8dd514c652148538aeb24ee1fb49ed92cd15ea5974b458b3d19ba42dc3e187c716f235bc3fa811921da2f343e2972d0fd604443f487c5022e1fbc6ff85a30f8e35bc3f28119249e4d040c0830119de4a6493e852d23f2438c3f28765294e4b6436791ab290d5cb6b968bb9231e4bfc98f93f9218a427cb8593338fca1d8408887e907961ab45ef91dd22863ef4a0483e7266550565e6934b263e2d149fc94cf218a427c9f58e6f1bde3ea44bf8f651b662f92969cbb923a159863f293052cc24b4a897d32f225d44feb0294452a8d567e8b5959f0fda44fca0a87f10fca45acb8d87eb0eca47c43f481550222498c3e3911b0fe64b6c63d937d00f657dc03c94c30fdd4df63f5811124c61de49be956d249a1b54960556d8fd6044493181550ef23ae49be8c7b01ee493436a86d3296257143f74f6187d23d82831c3cb243a4a6496c90630a6655b2735ce2324f944fe3f8959f0fda44fc34c971b0fd6166c30792c90f8a1f0c3e392db0fea45ac3f28765239239acacf913f0fca47243f687650fe21a64b8d87eb0b36183c96487c50f864b6c3fa916b0d6a52048a087f304865ca4b8d89d90fca45acacf87f1227e52048a087f30fea090c927860f0fd6452c9ed92cd14c604446f68a1f217e57fca428b010fda3e445758f9b146a424c85490af0a56489cad383cb0d32166c96487c50f861f1c96d86b522b62de485c8bed01f21d346a6932f2a8e3a7470b87ab1b1a508c9525729a0f6489c8a584bf2b8a15d4b944e6b8fd20554088926306323ae49be8c7b2c7a543407b951d1c9e39ac2ba903d0f4610e4a039551276940f63f9824325a238443bf8ead207a4e5c9e58d1722595ca676693570ea654728e4c7ed0b3647228a0c60f0fda1a642cd87a321ca157caa48f152b5e4504a2291ab2d9944fe3f892db0fea567c3f6971b0fd61fbc89f972922d60f2c3f787f10f8e4b6c3fa959f0fda166c35a971b0fd61f943b28ddf0c46187c31286890d1e3dd4a6e91cb1ec23c3c18092b5258251143f98f7302ba10b436791ab19be48ac945915b1d82478a6efd59f0fda1f943b2972922d60f2c3f787f125b61fd435a971b0fd6377c4ec8ded2b3e1fb43f287652e5245ac1e58b3d0fde1fc496d8f9115d61ad45808b512e36298c3f5915d08722de49ed8d591bc242a48578ea523964ad47b9815502ba46dcaff8967288a5214a6c90b7243227643f287f516a2298c121825117724bfc50f8e7ca433568cb794ddf8fe6090c9da95a32c0a472c95a8f7302ba46dc6ef94451f82551c96183e7243144fe3f481550222498c9da92b52206090c07d8f370fe55bceaa392c32a3211bc91251cb967a2c04acf87ed1f222bacb8d8a6313b237b48b587f127b635646f090a9215e3a945bc87e52e521fbc3e392db0fea1ad45a887eb01f203ec07a80f71bfe4b445dc8a1f2b02472c83d948500ea01e4a6c89672de642dc89f57298fde5ca43f987f51cf22eecb568b51167a2c04acf87ed1f222bacb8d8a631f361fac50f8111146a375485490af1d4a27646f690bf2bfe5214a6c90b70fe21f1c96d8bcd22d642f453187eb0222287c4ec8ded217e57fca428b010fda3e445758f9b146a375485490af0f8e4b6c3fa96df0eb22fb476456dfa44e1fd43f98e7917762d4459e8b010fda3e445758a631f361fac50f8111146a375485490af1d4a27646f690bf2bfe5214a6c90b70f8a1f0c3e392db179a166c35a8b7925fe43049ed92cd2dbe42e45a28bed16b21d34abf91bf263e5a9cb8850bda38e259c6f892cd2dbe2d145ac957f217a43045bc931f12ae4fe45f297131b9a47b45df92f52cf22d945b38de304425bb2764cb7921724f6c9665711a7f24bd4b885729ab3e1fb4b8d87eb0fca1fc48b597290c46187c7de572996f25ab45a88b3d1602567c3f68f9115d65c6c5318f9b0fd6287c0888a351baa) (ReplayFast.packedGroup 6 0x4694899947d238e4cbc4b3944f1bde2eec9f593b9a7f2533c9dc513da27a1fb2a27c7ed0eca157c7bc944f1df144ce3f687e50eca469491391bd1ace3be489985531ee94a163f686990c1e1ab494251358fda1d9434c85a30fe644d42af8f78a4131fd490487f304861fbcb8d87eb02221fa4a4181172b3e04643f887ed0b4645ac1e586ad05ae1f943b2927d1f6e34cc87382e303ee37fca848f0128424c64a568d991ae634f48e64d33ae361faca4187ed0fde48243f983010fe245ac08887e9260644f269ed143247648dc69e8d33209949f659e971b0fd604443f48f9b143e28d46ea8a6329062bac85489d91bda42fcaff948524ee3a943fa92090fe6090c5dd87ef022e567c7bb8b5117da49f417482e303ee37fc780916727b64b328b3cb792a121fd473c82d7179a5c6c3f58cdd216e4bfc860909f1cde3ea47b28be527f24c7c8c78b6516ce459c0fd81ff043e088c91c8edb03ae076480391972d8e408293ed71b0fd604443f494830fde48243f983010fe21fb48b5930322795b1e14391aca27b1f943b281110fd20f2c92792450a7a445cb00913d088e5b1ca0452098fde5c6c3f58117241237fc6b481f71e02439c7bb94830fda1d7cacf811902221fa492787f122d61f9493e84390f561ecc9598fb72632366429e846b1f7e4cec24491c7291e337c1f38e3ca5675c6c53187eb0222287c4ec8ded217e57fca4287e90fde48240fb90e724fa1ecc3d587f1022e1fd4acf81191eee520c3f687e50f8610e46ff803b1e022de417182e70ebe2cf4575916b07960b5c29e846b2862445c9ed92cd19ba4acc2358e7b091e1a5c95093caa567563c7df948f1b32057c08592b31f4a475c9998bb904c24b3c11891e499bf3dcc3f887ed21ce168c8b587e907961ab4b8d87eb2a5e528c90b8cdf1f9a1d648228d49226e456c24894e0a5431b34a534e3d9e2a1fb43e185a30fd2538471e954b2542580c2aa915b06da3f72904c7f12e361f1c3f793a3241235bca4187ed2e361fac8b587f10fca48143118fbca40b48243f7920517da3162902d16b2b3e520c3f6971b0fd61fd47bb87f10fca10e412a81971ade1d7c08887e90796493c35682d7240a480488787591cd6489c8e38e55265e5bcca8c8cef1c46487480395d3041208346364e6b8fca10e42d187e907961ab4735910f0fca550cae991130eae450c9764c5996a22cf4b8d87eb02221fa47cd8a1f146a3754531948315d642a44ec8ded217e57fca4292771d4a45acacf87ed0fea1fc44ab93db259a337485b8af516f21f943e18439241209540cb8d6f0ebe1f1c3f783cb249e0b5c62c8f7302ba259cb798cef0f663a4c8378c911772363497f8e8b22c2505262cd16b29065c6c3f887e524123164235972ca2c356ac8c756f382ba3dcc3f287e907961ab4b795209ae361faca4187ed0fe245ac3f292090c46187c7de5209a9061fb43fa87f12412094488187e50ebe4fba904cb51167a5c6c3f581110fd23e6c50f8a351baa298ca418aeb215227646f690bf2bfe521493b8ea522d6567c3f687f51eee1fc42d1895727b64b3466e90b716f21fbc3e3927d19de3a4c5dc92ff0f661eac57a87c31b3a1d7c1e586ad179a388c90e82ff05f648247b9815d02be259c8b08b3d0fea0b5c8af9332a2c34c6491c8d9929a637bc9f594cf168a2d64abf931f27f2431497997131b9a4f048b08ceb19bd4826b8d87eb02221fa493e8cef14c6287c4ec8ded217e57fca42948315d64f6c9668cdd0fe21fd4acf8f770fda367492782d722d6523c91391bd26664c646cc9208a783518467a93c0a9a7534c6be93e2a6672d4408887e91f36287c51a8dd515d642a44ec8ded217e57fca4292771d4a42dc97f87c70fda046408b8bcd1f6e2fb48ae81d72666324486095ab2e1149f63f2971b0fd63ddca4187ed0ebe1fc42d1916b02221fa41e5924f0d5a49f47b9815d2a8e4b0c1b6916119d549f63f487e50b46523c913846b24f933ae67583e722a23f72740c7ef0fea090c180921d2bbe4b642bf8e811a56400aa41d71b0fd6044450f81170fea567c08c8f7729221fbc8b59483297e1fcc8408957214642fcaff87e91f3628d46ea8a63290a429c16b8c5521da065c1718c91200e0a2c8cc906f1b1a2de417495db17da39e45dd87f10c1e3e5c59d83cb0d5a2f345a889d927b64b3488a8ea521664bfc9d290c1213e39bc7d48f6517ca4fe498f918f19ba5aa45768af7297a4fac6f78967238e0ffc1fa8e8b22de537aa5fd71b0fd61fd408b81192b3e52443f7811122d61fc49278c5529061e8c3f49481032e35bc8768e4907960b5c3f28f75087247a48f394bf1f4e01d492a82e320de36349d58cbd1ac552fe3f284392e361fac3fa81170232567ca4887ef249e04443f491e70f4647a47bb87610fe245aca4094831ade3dd462a94bf0c1e065c8768e4907960b5c98882e305c2327483790071b1a4dbc9d594a71fae54546e187c51c4235f489787eb04c20a247c2901b1b02078c6cc9157267638e2897d12f2de218eca8053119ade4204988910f225d4956356860f29461a6c34a84390ec235bc7ba87a321024c44887950b1fb24c148a18f150f8a4954b64512f8f461fa4a40860f07961ab43f28f750ec210e48f493052a163f64367914325da5454913912f1acd52feb8d87eb0fea045c08c959f2922))) (q (q (ReplayFast.packedGroup 6 0x3d945f293f917764dc48ff958ea5434a84677952b00f23c048768197020e41baa95c7e50fe61d8421c87a307965c6c3f5907b2c7a54d49b894330d9a1b3ca53862b0c76197ca958fd8a5431f943f9876108721e8ca40860f0d5a5c6c3f591d325b257bc33292a11f4e3c04a518d6f0d36189c9828fd92a161b3c97695150a561f14a9652a18fca5c6c3f5907b2c7a4a82a96d5fd1c0948de3f283cb0c1e1ab43b28699272e43ac9e692370aa65714a22842d2a59502e8b587f50fe2520cac9971b0fd603d407b947d167639e45e6940b1f4e01d489c540b9f2e2d44b8d87eb01f620b407c860f25b2502c57695bf14c627646f693db1ab257fca4292771d4a42cc5bc95ef0d5a474c3f28bed20f658f450f8a2929ca33748c7931f1b1e43049508bbb27f22f949bc9520a5431f943d1937108721d84a96862b0c624bb425f92a10dfd502e3f2860f297a43ac7d3963ca1d71f943b287c30f8a5472a3ec2431bfe0c04ab75593a9061fc43fa959f2e361fac3f7959328fa2ee43f9971b14c61faca4187ef21d607e40fb9275256a05540ae89672c9e27646f88d592bfe5214b298a3502be3e6c5bc8b3d0fe21fd4acf8b5122d61f1ca0587ab0f66568c12b82511e0252445f6907b15d6287c0a587c324ee28a475294e512ae2bd466e90b725fe4d2ca0a8b45231e533c5b28b6727d6088ca698deea817520c8b5971b0fd61fbc87581f903ee49d495a8155079631f43f890e728fa1f1ca05971b0fd605743f987e50ec210e47b983cb0d5a489c7f38c5707d244fa62bc4912a5d502e9d18ecaab271fa40aa964324c60c6463d92b51e0203ec07b87e520f637fcac987f32d8a563c247940aa8fb2764a3e916b0fe21fbc87590e729061fd412195a32e361fac0fc81f724ea4ad40aa83cb18fa3634acf82d72bbe15fc804815d0fca3dcc356826708721d8462b8f011ac23f046b48fe7227d51f64ab8bbb22d61fc43f790eb21ce520c3fa82432b4657bcb8d87eb03f207dc93a92b502aa0f2c63e8d8d2b3e0b5caef857f20120a2ca3e815f050e41bc1728a6302ba259cb278df11ab257fca429653146a3e6c5bc8b3d16a24264a7291151d4a43f43fa8e79179a298c3f5968f143e42cc6f792ff27d6430457b96a92556463c5f6931f2bb64ee287ed3a31d9543ae3f787f529061fc487587f30f8e43f4b8d87eb21ea4ad40ae8f7322d60f2c3568e630c46187c90a93a31d95398e3f290eb0fe61d8421c87f10f8e1fd4a4190fd2e361fac87a92b502ba05547b9916b07961fbc356959f1cc61fb462a92bf1ada43acb8d87eb290643d495a815502ba1fbc3fa87f10fe61f943b0843921fa3dcc8b583cb0d5a489c7f38f4109824c1c67795a32d8a09449f753078fe64c1c3b083cb18fa4b64af795df1a16359ca8b8d191a5e3dd4ac74d6d9d963e9c03c8f012a5e43b46b68c892b464b9c63e95df2586545c68c8d2f09823dd46b18cd51fd134c66e69712a42b1f947ba87f30ec210e4913933b242a511478a8d309cc71f9487587f30ec21fd4a4190fd2e361fac87a92b502ba05547b9916b07961fbc3f886ad1cc61f943f9876108725c6c3f5815d1ee6489c7f38f9f1e81398e7658fa700f601e4a5190ed2b4631f473192c32a2e346426085c122a143aeb8d87eb290643d495a815102be05548b583cb0fde1fc4356959f0fea0b5c121830121d6568c7e9831118fa188426191f31b1a551c2bf8d7120123a041439232a1eb45ac3f794830fe21fd4acf971b0fd603e407d80f5105a1f94ac987f308721d8487a862318e25c6c3f587ef0fea520c3f8916b2b261f1c07d86ad2b024e8c83d4c718fda4afc11694911e02361c638963d1fc6407404f8cbd1e8543d63f787f529061fc4b8d87eb22d6567cac987f30fca1d8421c90fd105a03d407d83cb0d5a43d4b8d87eb0fde1fd4a4187f122d6564c3e380fb0d5a56049d1907aa1eb1fb495f822d29223c046b58d8718e241ecb1e93072b1e4cec6738fe3203a027c87a8cef2d8a3ca469f8ef71a4e348c72e8d15097e13ac7668fcd1a5e48a287ac7e50fe61d8496c95ef1a1643d497683bb1fd63f6486586cd2661564e3f78243060255ba7a0c7f32e361fac3f28f412a8e456c67796c52b253e7e26084bf2cc215547ba8d6306d64cea8ded227237a3e7aa41c7f129061fb490486992e361fac08887e922d652043078f971f36287c51a8dd514c62bac85487f52b3e3ddc2d1924f05ae2f345a887e513b237b485f95ff290a49dc89a82431cf24a1417482e32a1244f494294830fda5c6c3f581170fca1d943f892090d32168c08887e9249e080c0fb82070f861f148a58d8b22923f7caa5923ea2974824b8d87eb02221fa4a4187f522d61fc4a4087e5226a090c307924f229544f659d8ea521662de4a5e89571f4e4f6c9668af519ba463c98f8d8f218244f46319199234a489c8e3932f12ce37bc9f594cf168a2d6497a948d17ca5c4c6e691ed177e2eec3d1944ea34b1fd4a4087e5226a090c307914aa47f190431f91e2a50b1fd43f8971b0fd6567c7bb9483241204443f4916b29021f9489a8e7904863e6c50f8a351baa298c57590a913b237b485f95ff290a49dc3f687650d32183c7cb85a3249e0b5c5e68b51250a2cec75290b316f248fca5e89571f4e4f6c9668af519ba463c98f8d8f218244f47118c6323d2) (ReplayFast.packedGroup 6 0x3d929b8ce4726e1564e96d95932e363f3c3f8860f22d6520ca2187eb0222055463d92b501f61f94b118d6f2aba3c04b13963d24c633bc8398c75020e3d72931d16b2e363f3c3f895930c1e520cb11955d0fd604440aa92b524c61b4c6628cc1198e15e42d993dd0fca03ec74786ad1daa38ec3138e4f29460fc41fd87c30f8a3e047208db51c15588eb8d87eb1f9e04440aa92b52906588c67787b52b8a393c0838f5cab8b57143f6971b0fd63f3c0888155256a564c8b594832c461ea43d687b10fca03ec63d87f10c1e510cacf8c551d56199c3328cab0ec2481c8ba87f31af2370c22485352699370e6e18d6b24ea39247ed817f2b8642947c282fd21e132aeac9971b2b8a3f3c3f8860f22d6520c755866515da56fc53187eb0222055495a89d924c64f6c6f696230f6a32aca429277146e1ea43d687b116f21f9407d8c7b17da567c7cb8b51197e330c1f391210762529c34d86291dce3a948598a1f145228fc7f2852b1c66132ca138773149a4f2c9e286c50e1233745dd8bcb2bcd3f96a41971b0fd63f3c0888155256a564c8b587e50fe2183c75586650f521ec407d86ad1fca10cc7028ce11dca3c4c6728fc700ea564c33294830f521ec443f971b0fd63f3c0888155256a1f9407d916b0fe21ab42d687791a4a38146708ee50bd633a47894fe599ce3f946fd8f24997f1f946e18cbf085a56ec3b987c328354d361c3934cac475714b8d87eb1f9e04440aa92b52b2645acb1183cb1c9e54341e394830fe2183c07d8c7b2b3e412478386511d85412630787eb0222370c7835623ab261fc43078dc12905370e30794a70c521f9431395c71b86489433286690fda1facb1184330f8a412403c8f011c9205fca61852b1c6645d43b9872909663fa482b8d992641530e3f284330cca19a4a61920722ea406c720905ca0931f94219862b0c521994334963d1e4a530c28e9174a0bb366482e50738fca33bc3d695cd1e2e41cc3f98f0f220610e43b09540a9871f942198fe50f861f14259941a9f9f520ca4e916aab8b5c6c3f595c50222498c3f287652906564ca25916b0fe2183c34c94a7272e330c3bd95baab8b1f94a4187e92442564ca25916b0fe2183cae254ab97ca373294fd29f0fd94b2eb0992caa9fb53f465554b9860252e2ac9d71b0fd61fbc3f888850f8e4b6ca4187e52b2601ec410807929560554088926318f63f3ca6180fb0fe61d8482454aba2d65274a4155938fca5c6c3f587f1110a1f1c96d94832b260444931846b29565c6c3f594830fde564c088926325b63ae40aa8c7b0fca03dc23587f1110a52c43b2877b0eb552ae3f694ab0fe61d848245593a2d65274a41d2db2905392e31086251c95520e8b587f10d5a1fd4acf971b0fd6520cac9860f1be21fa40aa964318f64ad4a86927324ea3c043f28e4f1ad631d483d963d233e520cb8d87eb2b3e37c43f4964302aa31ec780907b0fea543495a927518ea393c939831901c6564c8b587f10d5a0b5c1218f83279e390c7088d710afe4d7472d878f0cce3814936919aa33f1fcc3d1919f0ec23dbc8e98e2722064e9c1d985252ce1389e3f987a30fca1d847b78e272b0a1b2c9948f5aa3a71fcc3d1935d23a615fc9d3910326e537c63f88df10fe6564c3d1916b2e361faca4192a1256a05747b9948107961ab43f284390ec23dbc90a8fa722714856b8d87eb242a41ea7b7cf6f0fe537c63fa82432b2645ac4ab8b792e361faca4192a1256a05744b3964f02aa28d40a8815f1f361fc43078f972b3e0b5c5a88a630fca27646f88d592ca657fca428c7d19de318cab595a32bae3844a84919916760bf417c91d7143e426497c8def29ca4fac88a8af71d4a5aa4859918f263e363c7b48fc11f4e3c04a5e8197194232743f68eeb24ae097c7c24f6996762de43fa8f690fca520430792370ea63dd42a993570c9e4f327b4c7ed15da576c7b48bed28fe5c4a63ed71b0fd6520c95092b52b2645ac1e587f10d5a567c9ae8c7d1f4e1774a974c7dae36298c3f5948325424ad40aa815d12ce593c4ec8df11ab257fca4296532b2645ac4ab87f5079631f46c6959f05ae1fc4356935d0afe4024146828b23324264a729115048641bc188860f25b21f945bc8a3502a2057c7cd8f9716a241ec7e08a1f029637bc97c93eb15ee5974a8190b321561f9430792d908d643aa855c7ed15da3154aed8f6917da51fc855918f263e363cb898b3b28fa18e431b93c920655c4e3fa8e791f2e2f345a88b4516b24bd4a468ddd17ca3d943e397129edf1b347b751d78fea0384819826323ad4a86ac987f122d6183ca4186ad2b3e1fd416b971b0fd603ec07a882d01ee4a84b8d87eb0fca03dc41680f501f6564c3f8916b2902183ca4186ad2b3e1fd416b824328fa502cb2180e306325b9c7218f871e0238442bf828f20f658f4aef8ecd2e421eac3d9956b09ce13d4333866518ea46f483c91e3025210b431586311fae529c82c87c30e8e1d2c772914d19d2339482b8db527e9502e3fa971b0fd603d4121959f05ae502c67790bf1e02065c083906ea17f564c7cb8b5122d61fd43f894832e361fac07a80f701f251f459d8a6313b237b4a0587af19de287c85f95ff290a090c9ed96531452539488a8ea521662de47088e790fca2fb441680fb179a41ecb1e923715da33748c7931f1b1e430484f8e6f1f52)) (q (ReplayFast.packedGroup 6 0x42a459e8bbb16f252743f18969245a01d4b319677143e5a5c8a79485278a49dc66e8ea525fe36147cd95932cc6453c9e28b3d15d627ac3f289d91f6a255c6f98f5f2d8243548698df729d64aa47cd95932cc6453c9e28aeb167a1f947da89eb13b2536c86893eb2d821fb45bc89571ebe535486993171df658e47d494ab17c2436c86b8b6516ce19e433986752cf2469aac4d5f315d6564c4f587e91f3628d49248a6321521fb45a88b3d17761fcc5bc87e513b23ed46f696131ab25a5ca429277143e453c9e28cdd1d4a4bfcac48bbb16f22bac4f587e91f3628d492490a913b237b43f28fb52c263564b4b948524ee2d4459e914f278a337475292ff0fee1fcc3f687f12c0249146c684472582577c2bf966920124faca77558992d2536c86893eb2d8237dc98f971d16ca2d9c33d86752b125022877d4250afe43bc8fe559bad8259a49f550ef8fee091c08080ff056637fc877959aa3fb564c3fa949d0fc601d43f491fd1b0a59e48ec5589a38656a496354efad8257746fb8b5929de5c726c2d49d0fc61fa428983c324c63614ac45679a812470cad456b98fee040407f8dff2d72566a886c7c70fe138c693187e9089a1e042be8e31241a39d4396910d1cc937aeb3189eb0fca27647da94db28c93e9e3f880751f4e37ac3f1554d92ce1f8caa69278a8d71fb47c88b3d28d659e2965c9d91bda373c8f0954d25955776146828f26ea56aa74dc24706023a6c72586252bba5a0a7b2c72526e931a69279262ad5f2c04b5791e118d1373693b954d2d493b0e7dc92f2a0a3414476192c0aab7436c85096391f52556c6e6536d8dda1ba47f44cfd960253b467e4c69a5c251a463496d526d93bc659d92e116b23bc2a7fc25b04ba0ac49804d95a902365498a4faf9abe3ebab8dd71b1abd59deb3b8d5ea8cf4bd4b864ed79dae519aa0bd6cb282d36563bd8d94ae1b4c7ca46970c9b9f463c6fb8f97198151fea3f8df716b2373aa5cd54d212d3bc659d8ef098b7316c08b94b8a77b1fcc226877b0f6a3e549de920ca73b1aa49ce4cfd960233f485994ff23c13336580946d1da9565e95f95969a0b4aa498b8d04a6bb0f0c9ae4d938fc6364c1c09314a1b34c7c86c5627ac4e35dc6665513a206544c76c535da6ba196433d902aa1b34fe4682d09f26b23ea4ae6c7cb1cdd5b76a3492e1162e5b54b6e4e4b848657a2873d0e71c964b04ae68ec2a0a315f4afc963b20a23412663d691198d5a1e7528cdd2a9a5a72666ca4b149a57246669686ad835a44b6053f18fe61e8c9f84f939f2e3e4ab13d2b11e7a589aaadcbe12ab64362930d261268d3c6e78d8e10ac4b1aa43f4860f1aea58947029087191d557e2ee8385282d3bc67788ccf2abd4b8658092e0ae0b1fcc5dd97049de32cec3f792f51de2557e580955ea05f10ac8175705a62e5c1484f8e6f1f524d647b28e7917964742720cf5310b636e2754c7a31d523842ae7cc692daa573a6a8cd511f0157ceaf993a29dab5aeca7f941e9d1f51fca7f9602ae1b363cb864cc7acba5b4ca0c92ff2182427c7378fa926b24fe498f8df728d253fcb604cc1967a51a2698cbe11b9950665a89418ae1b4314b8652d3acba535c8c7931f1b1e51b4a348b5925ea5234862909f1cde3ea49ac92d31ec93b4e76994d09ecf435ca4694d09bb7376c8478af71ecd546e6668cd32a3542865f390a09ecb2f9c7b24dcd97ce373277dcbe521414d665f28f64a16f2f045e850db977e436ab2ecaf72cb9427e5f6909eaa07540c85b5419a83242da752cea5216d42cea8190b299fb506485950b5aa0642d27c9d419216951c6a388f92a83f507c67e5603a83e2d1aa3fd47f168d433e8679428a92b5254b014d719ae21fcaabfd57f0fe957b625e95ecacc359843f9526ba4d64d62a5cd4b90fed4b4696887f6aabb557477d5459a8b21f9aa5ed4bd0fe15946a4296512185460635491810fd25a0c6b38575288a498a9f6d54d21a24fb28d7cbe5235d53465e68bc117a22f9ca688d309e4b1bbc372875a9c131f943f387ef0f4610e4a1d8e091e49410693895daa6b34d648204f5dac7e4dd46b353ed97ba2f7c8ee93ec98eb11143da87250ef21b14906571d8fea2f3473c90c127f22d44b8e510d8fd214c48865603a8623c54b0152d3a5f64b4a839ca1f2cd1426684c8a3ea3fb47f43fa4f7f8fde090c18c8f7f2cad498e3f483c30a264b5aaf6c7b5089a14dcaf6557f8f0215f4a088443220658ec9cd54d5a1aa53526fbcdf72afd4c063f5930122f9589e1be85eaaabb1fb415e81a9030a07847f95623acd24faaa2ac05702fe49c29e0c7291f014e1e7af90d49b2b36549c3566993d659a2979d2f525e62efc6988bd12782436462f9454acd31f944ec8fb52cd14b869708b4498f71dfc235963ea90707dc0fc9270a35f4f046984f4b97823d2a979cbe51de64bcaa14cb0128523d7a883d1070fc551be95490c51de62f3297dce7925f5557e97a955f25d651bc86956a798be33d26abc44d0f020e1c29e8e66ad13428cb445593ab261fdc3e387f0a7cb079c9f2536dab924db26b8cfb91ae22d9497581fd1aad578e3f295712bc65a9c25b91aeab83183cae0570d97da5c328b5d2252d8550fe21c8761287d546e356860f2a3557063da95c099171d8464551e3875e478a7e7cfc12a6952f630794bcae3727649ed4f6597da) (q (ReplayFast.packedGroup 6 0x11ac3bd8e409b2f055c088917d2c7a365c68652dba5b659543fb551d8fca43bc3f8860f21361fb434c87f30b461f1c3e187c508d61d947d387f7022249a4a8e87ed0fe258ac2d187f30f8e1fdc934909b022243bc30786990eca1ab49cb94bd07ce56ec3e387f702223a7cafc8cef0fea5a6c8ed55bbab761fd48e48f7eaa3b1f8c0ab963d2d365474af487f10fda1a643078f0f0fee04443f8860f2c763c1a787cead1e1e570c78355e98fea57a47bf55bb8eca512c3bd95baac5743bc3f8860f21361fb434c87f32b26168c3e487c70eb21d243e187c5252e3e9c3fb962b048e5a6c7568f7f21623c3c430879d0fea443cae1912528861f8c0ab917d2c7a0aac9fd92af272a398473d8e250b72498483f5657a3b633bcb1d9656ab9f5aecae7941e9e373c6c75653d38fee044412393d31d3e07e40fb811d2119426e3f887ed21de2eec3f98aeb16f2564c3f48a351f36492484d87cb0f921f1c53190a91f221dfca5a8ccb199e46ec2208eb31f2e3564b448d5f2d2e5194a4293c524ee37d467c87ed0fe2426c87795930fd252d48dd87c914c61f0c7cd8a3515d627aca4e90150fc625a44ed922d12ae368c50f8f5e9b472eec5bc90ef15d6564c4f587e91f3628d492487f121361f2453190a90fda5a246af9697290a49dca5a91bb08821dfc6ac9465278a37d47c8949d12d21f0c80a89db0fc648b43e389571be65a44b5d8f9325fe3e5c3e59603298e4c7cb8292f516a22d6267ccbcd16a242cc97f90c1213e39bc7d4935927f24c7c8c796bb2d224fac50f90d0a02b1fa4220877f0fe2168c34c846b27e648849ba8f531cfe1b4c39687290e020e147749309288a369480a8cf91b4552d63f490ef0fe228d484d87cb0f8e1f2453195932d12357cb4b9485296a1fd45e687f31cf22bacac98f9b249242a493b87ed1f2e3e445dd8b792c464f146fa8b5121664bfc860909f1cde3ea49ac93f9263e463cb5d969120e64faaa5ac6a90c1e1dfc3f685a30fd21ed42be94b5271935664f5909d13b611ac4f584a112ae3b7c6c4509b8fe61fc43e387f7048e1f243aa87c50f861d243ac874d0fda168c19e87e921de1a645dd95930fca183c7d3909b1f2a35646678cd3238614449ba8dbd2c5240bc8e695a9051e3dcc1c2810105563f446ce924f1ade358c91483c9258a4b5c7878e23193a40426acd5930fe21fa43f6969b0d32168c3078fa71ab21aa430787e50fda168c34c844d26a657043da857d1cfe1f8c8d1920d20d256347a987290e5a3dcc1c48f811c663994ad2929a9ab3298c4ec8ded13d61f947da96131ab25a5ca428aeb1f3628d4b1193c51bea1aa47cb8f91249242a493b87f7048e2de4b668e0520da144c4ab8b512ac245fc85992ff282633bc2bf92410bae17746c691491cce581c275847908f641e2a09cb01201e47844b496bb1be6463ca7a931f2c065c72aadcbbb2ab61fca9c5d59323865634720938b2b515a6eb4d87e49cff14c473f515fa2be3b2ab11c9eb13b237b43f28fb52c264274a3250ef8fe21fbc59e90ef0f961f243e387c30f8a588cac987f30fee044472587f50ef62f2c1808a630fda1fc42d18bbb15d62de44f587e513b23ed493493f31bda584ca0995c31ab2411c31290a92a261f8c4b4922d29b6287ca388ed7290a49dc354857d296a5304b718cc6aa271f943b2846b0ef61ab472092452a263b642b9870b078e5024b078edf269e1972b11c7f30fe243bc3e387c90f962cf45dd9623293a1f8c4b4949aac471fd45e68e7916a2298cac98b79143e2bac4f587e91f3628d492490a913b237b43f28fb52c263564b4b948524ee453c9e28cdd1d4a4bfc860909f1cde3ea49ac93f9263e37dcb1196c0a9371fc487787c914c6564c91687c70f962cf45bc8b51143e2eec57589eb0fd23e6c51a9249215259dcb319697290a49dc6f593c519ba3a9497f89d929b61f947da90d127d65b046fb931f2e0a526ca6a50ef8fde1fcc3f8959321de4a5e19e87c90e9a1f1c3ac87c30f8a1d543fb93d30602091c088862503ee07e4afc907524e21fd467792b51ee6055c3f192970fca1f8c356943907823aac71d86711a1e19dc73d8e8d09361124912510da8d2573cb6050ef8fe21fb419e90ef0f921d643e187c50eaa1fcc88695930fd23e547188bcd16a239e45808f9115d627ac7cd8a352492298c85490af0e9a2cf45dd8b790fca27647da8ded2c263564b4b948529b23a9497f90c1201e1f8c4b4922d143e1fb47c88aeb16023e6c6f593c523c227ac4ec94db17762f34965931f28d64fe4a6889572971403e2cc900f0a7a49141c38f1f0aea45ac9d84e318d5216643f495930f6a4e742be91691c6217b425f9445258258143f291b109d2554a877c7f3221a1fdc12387ef0602564c4f587e91f3628d4924833d167a2eec57587ed16f21fc45a887c90e9a1d643a487c30f8a1d5453190a921de33bc98195a32b8607dc0fc81170fea57ccb4a8d9d143e3edc16692391eda1f944ec95ff1f6a37b4a42961324ee4b3466e8ea525fe56ac01c90191b3245cc67a918f263e566cb8e55ab9f6a1fd43f987ef0fee0c047cd8b3d177627ac3f189670a7a536c96390d127d65b046fb931f2e3a5774ad58d71191a4012877c7e90fde1fcc3f690ef16a21fbc3f982cd2d7256243f987ef2d7239e457595930fd23e6c51a924914c6) (ReplayFast.packedGroup 6 0x39fc2988783200e33bc32890609aeb564c25094750fea11046ba846b25b61d3412892c71dbe3dccad487e31c9a38b408082b32d2a517c6ff93b31b3255627bcd59326ea1104250846b0f8a1f0c3f685a30e961b7c36e8e7f1dbe57f43f186971ef23a5481b84c11b32351c962920f19e633dc90b51178fe21f1c3f685a321de1db496d91172152544477c87f10eda4fbc3e387f702221dfc3e485a325b658d43fa95690d524e742be87e329fe58ec82850a9ab26445c3bf87ed1f222c043f887c70f92298c23590ef1f6a4b6c5758b7913d61fa451a8f9b18f6492485490af29d2403c7dc952724c6255c4b48d89167a2f34b44971b2bda51c450f91e1290a51e4a3494d927d637dcb7b94f5263e53546c7948d218a534486b8b5121a557b653195eca22f1fc43f685a321de1db477c87ed21de1fc43e3911725b654446d887ed0fe24b6c87787c72a2211ac79b4ef98fde1e8c34c855f0c1e3be26d8c7f10f8e1fdc088959308d61f143e187c90eda10e496d92972c6a1fd46d895690fc601d40ab94ff1bce45f48418e2d2c76563c99d940902020acc93884a3094e37fc99391a921f23a5c73895731ee21a94aa185b9230a40ec68093deaad310e43b695930fe24a5c96d87c70fee0444b1a87f51b6250243f886ad25b61f1c3fb81112c6a1fd4ac992970e9a11ac3e287c30f921db41e0956919861124748960f0e3e1c8487c8e971ce247ec81d8e370c4a1a3c746927b00ea53fc6f3963d2ae64cec2dc9660aad30f043f886ad248a1fdc08896350fea55a423592252b9e4b046b186971c6e19dc6878e7b2942563c6f355cf8fe2491496094a6aa231fb42d191030d8a1b3c3fa95f92a21445e23587ed21de445c79b90ef0fda1db4b4d8aeb0fda445c87784392b9e514459e87f10f92298cac995f312d259dcb319697290a1fa47cd8a350fc64b6c3e39435143e453c9e28cdd179a2ee492490a924ee48b47da8b791f725bdc97f947927d65b046fb931f27f251bc5a88f9b2cc6453c9e28aeb13d627644ab8df31ebe5b04a6a8ed2a86b1db421c92631b625022ae7caeb0fe21f24531959313d61fa47cd8a35249242a4af989692cee598cb4b948524ee1f8c916874d21de1fb42d194312a22445c3e3876d1f6a4b6c5bc92fb16a2287c8a793c51bea573c3f687f10c3e4572ae7d5cf0fd2564c235943526861fd4a129263239d573e9609153288a0f244ab947927d65a44ae7941923c61fa43b692630f6a1134b4d959d2811478e5e689d92d363d7c7dc91e32c06463c3d18b59263e2cf497a8d8f1ecd478e3f6876d0872478c2ad86ff2286350c81c53438fee5ae49a1818103ee48027b3d0d321823d9aaf9c74d0fe243bc3f685a32b261fa4a189511222e1f1c3fb846b0f8a1f0c3e4876d08724b6ca4e92450a7a1fd4af992c104a20b34b618cc50aaa4a24a4a8f2b1ace456ca79924f2b464b6433b86711cf6563c9ca8ecb099a5ae49824f2b8fda0db47958fdca9e71fa41e594f31c2e3a12b61c7ed0fe2168ca18924525820f2c356853d08d61db49129153288a529cb6192171f961a5cac88dd3285655e2a88c7ed0eda1fbc3d186990abe54428f1cd6722b6478a9a1c76d1ad20dac6ce9342a22f445c87786c50d9a1fc43f494310f8e11ac3e287c30fda168c3b692450a7a489478a944521fe0f14af986ad25825b0ca5192171f96564434b957906f6374c6b35117a22e2ee457587f10f92298cac989eb0fd23e6c51a9249215225a4b3b96632d2e521493b90ef0d8a2f343aa87c71f6a4b6c5bc943d12ae3624a3293c520ce1e8c36e8b51167a2f7c66e8ea525fe430484f8e6f1f524d649fc931f231e31ec7dc50678fe2188c3f483c90fda168c21c90672b2a1fb43b684390ab648ac7ec86872285565663d8d66a87b445c5dc896921de1b343aa874b0fd23e6c51a87f10f92298cac9846b0f8a1f0c3e387ed08724b6c98a836b286a3ee4a1e9594a0cf1fa42608513075e419aa1ed66314c64f1450f914ea86b1294a1a8377287956565bc8aeb0fe21fb42d1876d2b2a2cf44b496772cc65a5ca428cdd146a492485492772dee4bfc3f1922d12ae2bac3f887ed0b461db4aca8b3d13d659dcb319697290a33743628bcd146a1fa47da8b7913b23efc6f984a32d8237dc98f93f928de427c7378fa926b22f7cb6d86df0d2e3de288bc7f121de1f1cac987e928621b143728b510dce4bec57587c914c627ac7cd8a35249242a44b496772cc65a5ca429277179a1b343aa8fb525b62de488b862312ae3624a3293c52a721fb43b69128aa732cf466e8ea52a725b046fb8b592e1a4bd463d8fb8a22f1fc487787ed0fd21b9c36693151ef21a2c7d655398f92298c9f58a1f21a144a689495389ba71fb42ad86ad08d6168c3b695ef24761eac7ee8e7b2b1e374ab00c7e90882580429e83cb222e568aa98c36d2a6144a63f6869922521a448a28ee2aa731fb434c8e052a721a641d8864ca4c71fa41e1949d089a55a43da87e3265a498c03a924f288a58f4b3555ed9bd64f12a93c7a30d32157ca934cd18f5639ea6f2c7e3245a25a45318de4999352743f187e90f6a11346648cd124c60f0caf6924f264a4cb4a4192b4a1df1f9487787f10c1e4b6ca8e959321361fb434c84a10b461f243e3846b1f4e1fdc8e181111bce3f443f18f73281d595629e8dbc9a1b))))) (q (q (q (ReplayFast.packedGroup 6 0x11343bd96b10eca4e2c66486c524c61ed49c2940899931fd43f48339048e43bc15e846b0ef64e2c3b2844d0fde0c049f487b5199247f4a1b9052abc71fcc5dc876d08d650c43e195e30fe61db43fb87f10d8a58543f48f650eda0ce49319408abc71fd45e693a3257e2764b4d8a1f1bda3db4b349633213a57fc9f596531dae5214b2e911529ae1f14af190b525fe2d448c7931f27f243147ff924525821d543a68c9b248e040407f92711bfe35acacb90bb2629491e3f887f32862491496087c521de4afc19c82510f8611ac0d48da7248e06fc9ca83cb0fe21ab4ac9853d248a1f143f987c3286211ac3b690ef03524af46d7838907ce489424b8fc5292a155425391f71aaa47ea9cacd9d1f82568c9ca95ef25b2129c25195fa99371fdc95f822d193649c4b4a804f1b0e027cac84c9b8fee4afc12881a90672491ca2b82bf0572367474f8c9b2b460c541889699254e4b627ffc95708d63e747da87ef045a2cf43f18969245a376ca348b59235e00ac0f380b7006a55947ff84a92b1d32066ce969528ad5ac63f787f70602062412382bd045a0ce408080ff1bfe5ac46408eb720564c8c9408cef29953e46ac987e91f3628d492487f721de53a43f78da7045a2cf419c8a6316f21fc45808f910fe62ee43b6846b18f61dfca189085179a4e8c50f8f6d2bfe52146d590c3201e1aa43f1896912ae48b4af6967529da5b649f5946d25c250646fb92ff263e4fe48628b5116b246bc05b9565251e489c8e1933b1c8e585c1b585132dd6130483251afa8c246ba842c7e921de42143f84f919f222c043f48f9b146a1fdc87794e90fde564c7da822d167a0ce45318b790fe227ac2358c7b0efe27646f689572c665c6c84e96972ca65194a4290af278a53b4b6c94171cf22d4480795030fc625a491680751be6287ca3692e12852373ca6a90d328fe363c6ee9085179a5234a6890d71f7233d48e19564a82f1fc43fa877f0fd21ed42be939d2692505a842d2212d9652dc9ce92c11db24c242dd9084a9d31f94a7487f308721e8c2af876d0eaa3bdaa74c7e52b261fc4a7492970eaa1d243ac874d2592365c3fb8339048e0444307869921de491435694bd2d360f9cb2b87f506320b347548f7f2882334c25091cd1dbe170c6c6843d27ba4a3491256579c82595a6cbc7f70672091c3f8860f21de0af434c87e300ea45f46f3810101fe1f9491394bb1b2e59643a4969b1cc242c475692af2c314b26a7487f10c1e43bcac987e525920e1c3e187c51a6a4b7c3a687590e924a5c2dd85bf0be247d49e68fab23994b263fb8339048e53a43f881110c1e1a6496487e50fc645f46cb810101fe52ec35491471e3553a63f8860f21de53a40d487e9057a1fc434c95932702520429e949d272e1fd4b5c874d0eb21d243aa87e52d364b1cb5e9152a703298cac989692cc6593cb2987e3146a1fdc19c87e91f3657b44f596772d2e521488a90ef057a53a40d487e51f6a48b47ce87f116f23e5c9c087490eaa3e5473c96b913b22cec4ab8df32cba5b4c85a8b512b4e463c98f8d8f1d6a569ca2595c12d964c241b591cc9d6b2f348608eb50f464384a49943122ba48a275acb511cf23e5c7da8f9b14c627ac5dd93f91df639bc7d48d3123a24bd45ac9469143e376a914d229239953a63f8860f0fd21fc434c90ef2b2653a4a408eb507d21dfc96f87590eaa3c7c2dd95aea9d31fc434c92c90fee1f8c4b48749228e53a474387e51f2e298cac989eb2cee598cb4b948516023e44b279653215e28d43fb83390fd23e6caf68b5119fa1fc4ad38a1f21de08b49c086a90efe53b49168b791f6a255ca3c93eb199a51b48c7931f1b1e2764a148e8f2e3a2eec3d1952722ba585c8e68d9919ae51149074e878fca1fdc3f487f10d324b243f195930eaa3e544ec8b01146a0ce47cd89692bda298c4f596772cc65a5ca4294ed1f22593cb2990af1f2e2cecb6c90b529d22f3473c922d16f23ed45a8918f263e363c86089571be64b845ac92f5291a534486b90d3143e50a2a74c7f10fd20ce487786a90fca1e042be95c129d217a421984a126ea16f42df8e871fd2489c23b95a8a0a71d94b4d87f5089a414ca04870326e95ae63fb824706725ae492351718fca0db425291712a61423e84790cf289a5b549585531aa621f92af1c7e51f72578c39b9374acdf1fdc128966ea13325a4b3189eb1b1242649219464a1df43bc3f255a9ab52457a968c7f71bfe1fa418092d1260631a2a94d5292e1943be87792db0fda1fc4ac984390eda168c3e487c70f861f1423587f7222e12848e194751bce1f8c922966728ea1fc43e387f72b26445c3f6846b23864b6c3e48de70fc634343fa8319022243bcb1a96c51e6d599e3f790ff0f46157cb338f150dfe183c68e873d1a521cdca038d4b2bfa4684b23849d07e652f2a3ad593222e12843f887c70fee11ac3e287c30fda168c877876d08721fa42209375286251d43a187f52a921fc487791170fd23de4ac993750e6e1cf4250947508821fb423591c30f8e1fdc3e287c30f92168c3b692db2746592488b84a121de1fa4a3a87f10f8e1f249d18f790fda11ac8e187f70eda35d479b56498efe36f49f78e7f1ee656a4afe96491cca3934716810105665a5434b857f266e046499c55498fde43fc3d186992cce55246d293d12aa2501c2bf8d4b2bfa) (ReplayFast.packedGroup 6 0x435c7a5955b04d654f47c281e303d20744b0593d91f621f8c8d6925ca9fb1fd45e68e7913b2287c6f6909d21a258ccb4e946529fa541c93b8cdd2a7e463c98f8d8f21821fdc3fa831920ea39e45e682bd03521fbc7cb8b3b15da37f49f596c116b24bd4a468efb1cde3ea469891d1177609ac1328f85039e560ab26cbcb0fee564c8778fa303521deca7490910fd22d4415e964d0fde1fc43e18111146e3ed43078f9716762bb4adf833914c62de44f5857d13b242749ed969d28ca357c937950724ee3374a9f918f263e287c8688dfd1b1e4facb608b5925ea5234862919925f61e8c3628efb282239bc4ab8fa91a6242dc86b90d319da1b143b087a308722764ac9846b1f6a27ac916807502ae3d7cb1e896919ce510ca1f4ced8fc6259ca21838727ae3d7ca1f8ced12fd46665dd8b510fee3ed4576833914c62de43f889eb21a24facb608b5925ea4744aad90a121ae39bc8698fa91a622f745ef82a723324e84576896912ae3d7a6fec6a903520af4b2687ef0c1e37f46a293fd2b923e14aae8667221e438c8438e111d9d4e865ee8bdf0e621ccc39793a108d6510c1c393d72aa63d1c8d0567fad82531aa8dc7b50c1e14f4356951b2cfd4246ac98fb50fe21fbc7cb8b3b29d22bb4adf87f70672298c5bc89eb21224fc4ac987f121223e8c3f794e90fee0ce4aed8e1ea7e3276484e93db1abe51c4a4292771c3e1fcc3d18bb918f63e6c3fb833914c6493c08892cd23d228d450f8cdd27e2497cb3496f7179a4fac97f96c12182531c98f93f91df639bc7d48d3123a24bd45a88b58ab83564c3f8846b21221fdc19c9078abb743bc0d482bd2c9a564c63d877f0fe21f0c3e2846b21220ce408c95db0fe21aa430795930f6a57042268e7f2b4e44ec78393c11eb9576e3fa82cd2bb6410409c819702fe42047c282e303ce07440ea96731922359463c8d8d0a7a57d27d1c7e516a253a43fb8fa322d24fb43fb83391f461fa408887ef29d245a43fa83191c2241d47148bcd2b261dfc3f885ad146e3ed45a886a91f2e2cec8778aed2b7e298c5bc89eb057a39e450f91071ee64ad407f82b3055a27646f6909d27b653f4b5196a51b9a5194b5796d92a7e531c5ac931f1b1e4bd4860948d1df639bc7d48d3123a22eec13582651f0a572c802857f193e037c9018e751e024dea883d59313d6287c87782bd0efe1fc42d6846b0fee1fa40888a371f6a1fbc3078f97167653a457695bf0672298c5bc95ad220e01d40ab917d13b258f41598ded213a4f6ca7e96a32d4a3734a3296af2db254fca638b59263e363c97a90c1291a3bec7378fa91a6247445dd84390ec250ec1358fe31c0a3e148bc926aa7db2ee43f98bcd0fea1fdc51b95931f6a2c043f78f97167643bca748aed2b7e0ce45318b7913d6287c4ec8ded213a4f6ca7e96a32d4a3734a3296af2db254fca638b5925fe4c7c97a93f923a2431485094d11cde435c7d490d327da34c29bdd37b1e4145e68bc93bea20f1dfc2d6846b0d521f8c88383872bea397c9d851698efe1fc42d6846b0fd2044435487ef067243bc2be949f293245a49c895f10fc60e242458f732c4a01d492e917d2d3e563c15582b31e421fcc95b8f8528aa3aba9c8d59327221fa408886a90fde183c2be8db91c0a421c32f8f071c2238fc72787a90f62055c6478ed11cce4c7424d8389094e128c75d8e211aee3424aa94fa38fe21fbc3fb83392b2642447d195930fe242443fb83391c3e564c3f893091cf21fbc6a88bcd18f61dfc3e187c508d6569c7cd8fb516a22c047cb8b3b29d22bb43fb833914c643bc5bc89eb249e044451a8a1f13b259a47b68ded213a4f6c9f595ff1dae5b3cb2896d91de254fc8c7931f1b1e52346ee8efb29a239bc86b8fa921a634c4a2691d1162a2c5c9438bbb0c0610e43d191e723d2200c83e8f5c9f473d4470fcc7b0efe1fbc3e187c508d6569c354860f1c3e3dccb1e945922fe359c67784eb1c223e8aa2cc53108d651646db84e909d61d74a784e1f8fde569c354860f258e45fc6b38cef0f560ecc7088e1f23d21a5427795d49aa31dfc2d687c30f8a11acad386a90c1e1ed4ae0844d22d23c1c7ae8e7f1aa14c263fa9349273a5b2c9845079ab4e183c3da95c10f023c1c6e095532c7e381427484dd1ee610ccb1e90789ecb4e747b24e3f8fc60e1c7338d8d0d524e7471f961d1ac648948138fc89cbf397c6818d1324493d96ac98d570fc601d422687812b821ed43f984391eca1e8c87986c5288a383c8a98d6707920ec4b1f932d247a11dc71c56098fe610e43b096090d8a564c235833921de1fc4a2b8d951b3a1f8c03a8fcea8af515c6d092bcaa6b1fcc3b0846b1f821d54a9a4f518fe61e8c21c87611ede31ec3bf846b0f8616b49278f5109421104962849907623a627a8c7f3249e479c8f48d670aba3d447ec8d430e761cd47748e74a9d31fc42d187e529d21fbcac98f912cde395c94b87f30fea1b14af08db09caf53a43f78f912cde1fd43fb811121de369c19c87f11d361fcc3b68e570d5215f43f18e7500ea055c2df963d1cc14a5e94b87f09d3759bc3fa87810fee044419c82bd048e062474f8cef0afa3a6a7c8c7f721de53a43f78da72b263ed459e833914c62de43f889eb0fd228d47cd8f911f3a578c8778f9103521fa4a7487ef0fee0ce43f882bd03125ae423593e50fea)) (q (ReplayFast.packedGroup 6 0x1fdc19c87f12b2648843f481112cde3a7c3fa957f24ba1f8cb7087f30d8a1dec2358cef0f8a3434356857d070e5a049eb91f50f863a5c6a592351e8d5b860d487f70672044474f8313045a0af40c496e12c1a4f9ca9e94bb03c603fcb0592b4a4bb06a4088822d067201d4841815724ba44648be963d029659f423b927102fa3fcc7f88d9924fd55fe7d187f70672044474f8cef2cde43bc3f8957f0fe616b474d557f8fea1e042be86a9273a044419c957f2736112496096830cae4fdc67883c719f61f8c03a815724ba45f4716923d02024632910d59321de3e8c91087f527aa5ae43f9943117723e6c5318a1f2cde28d43fb833913b237b4b19914f278a4afc23594e915da56fc7b695ff290a49dc5e68b790fe21aa463d8c9b167a33745a88ea525fe3ffc29e960107960e1ca0795f51f7212a46c6918f263e4fe486294c9079632046ce9139257a48940ef8d7b2c095326ad19605244a44e4abc94c9235e2d64b60966927d53ffe8778fa324421fd49ea96b917722de4a748aed1f36298cac993a3143e59bc51a87f7067227646f69633229e4f144f58f6d2bfe521464d8b3d19ba56fc93b8b511d4a4bfc63d87f31f3a2f347da896929b643449f596911b9e4c7c9fc90c51ffd532601581e72991326e3f886a921de3e8c91087f527aa5ae43f994310ec211ac9d1860f21ca326c9108bcd21de3e8c3fa93d52d722ee45bc8f9b14c6564c9d18a1f2cde28d43fb833913b237b4b19914f278a53a45768fb513d6427486893eb2d2256fc7b695ff290a49dc6fa941f1f264bfc7cb8b51231e4c7c9fc90c50fe6255c63d92bf035208b43f18de51902580ca9a950f16b20aac63791ae993752049128c9b1b255ae60d482bd2d714f563f895930f8a53a457695bf14c63e8c91087f52cde4e8c50f8f6d2bfe521493b8a35179a3e6c3fb833916f22c0463d93d527a647847ab94e915da2c04ac987f10fee0ce47cd8fa324421fd4b378a35143e4f4c8f08c7b21de56fc53189eb1eda57fca429277179a3ed45bc82bd2c1a39e45a893891f4643bc15e94e92c1a564c63d87f10f8a11ac91093a30fea59bc3fb83390c1e1f0caeb84a126ea36f41478f7328b24fa4716922726da36647015389967a3374752938928622764b34910d1bee4c7c6c790c112ae423cb0094971a6a15d46b3922525a2586c08b8c5b1a1e568c96c508f8fc625a49168bcd211e5354869948d29a2425cb5390d69eaf1fcc5dc8f57167a3374a0c92ff2cd24fac8868df7263e4fe48628b5116b24bcc76193750e6e55c4a1d4f578fe6564c63d86a908d61fdc19c860f1ea2568c8bf8dbd28763dccb1e52d98c4a4b629c4c7f706020af43fa8bbb27d24e2497f828f2bba4dd48c78f57263e51a4b8e53d394c64f14b44914eabaf1fdc18086a90c1e569c8bf8d6725a2045caeb52218fee3e8c19c92212cde4f4ca6687f2a44348843f986c52b2611ac226877b1cfe1fc43e287b50afa31ec90690f70f861c7c1e18e7127bd488687794e91f4648840d4877b089a08b43fb8339057a0624ac396b92d6253a47d192210fee576cae056b1ad6251ec15a5221a4421dec3da87f1273a15f42d692c1212248843f89593273a4b0463d85ad0ef61ed43fb90ef057a06248c096cb18ea3b649de50918fe631d4b414fa38fca1fdca748fa3212253f43f98feb256e1f8c19c87e902221fd418c87ef0f4610e4ac987f10c1e1aa49ad92b505563fac5e694fd17722de459d87ef1f2e53a457690ef2b7e564c3fb83391f461fd44ec8ded2c6642444f587f30ec21e8c235971b24de3ed484e8a3728ca541c93b8a632d3a3374b7b92ff0fd21dfc5a8918f263e4fe486292b712ce1f8c18c84390352474451b87e91f6a298c4f58a1f24f14746b608b5925ea47448508e6f1f5234c477b8f8503ce073ca3092411b1a4c329adc3870efe1fd43f9876108d63dcc9ad95ad2bea3c8c9c98d8d27fe4904b78857f1b3647da77bd10f0eaa3bda95bc7f10ec21fbc3d1846b21de0ce43fa87e9063210e408881a90c1e01d40ab925d1ff645f4b1e958f055650ec7f18ce7256e38149358e47076656448fb90e31ea93fae5a894fd0fe610e43f787a30ec21b147f595c70aba3bcca9d8bb90fe21f0cac9846b212228dc7da860f1f2e2ceca748aed2b7e1fdc19c8a6316f227ac354857d0b5a1f144ec909d27b65a74a328d5f24de541c93b8cdd2a7e463c97f931f255255549fc8efb1cde3ea469891d125ea2d64b60964d25623cf41bf900caaab2f2caaa8707236240d49a3564d94c64fac50f90d0a9fb1fdc84887e9022228dcac98fb521de3e8c3f78f97167653a457695bf0672298c5bc87f113d62d44a7e95931f6a27ac3f787f121de1fdca748fa321221fa40888339214a276484e8a372c9a287c868831920ea0bf47088b7916a23e5c5768a631bda58ccb4e8b3b1abe49bca32950719ba463c98f95bf24ee5bdc6c78e79059a06a43bd82bd0b5a37f49f596c116b24bd46ee8f4b0afa1fc435490ef057a1fbc3e1959308d63ed40d4860f15da298c4f594e321de0af4ac9846b1f6a06a43f78aed14c61fc44f5922d00ea055cb1b911924ae3e140bf904112ae015c7af8ed112d24c7476f9443070e4f5c201923b23ed538e3f189671a1a0e1c9eb895723ea07a47af8f8529c6443c90d85f90f521ec49fa4f4ba1a6) (ReplayFast.packedGroup 6 0x2de42d6877f27de5b4c96d87c52dee379cb1e958f2676287ca1d8ce7094e128cb2c8aed2d82531c98f8d8f18d64bec373970d27ea4bd478e9386a1ff43fc9228f14ac9f1f94a8d8a632b2627ac7da964f2d125a744ec909cac9f1fc4a7495930fde2ceca8d8b51110a4b6c7cb8bbb0fe628dc3f48a6316f2593c85196892e36597c9379485222a54fc97f948117762de43f78f9716762d44531959329d2593cb44951b2146597cb8d926f290a4454a9f92ff0fe21aa43bf88850f8a4b6c3e187f3146e1fa43fb8de7143e3c6cb348aed19ba463c98f970525ea2d64b6093eb149629349d493fd0a4a4a4c954909f2b9a3ea49ac93f9179a15f4b1393d8a9032764a40877f16a21fc4235860f1f2e2de44f58e4128864f647178aed19ba463c98f970525ea2d64b608a1f2a9952063fa8bcd1cf24304a4090d8ac9f1fc4a7495930fde2ceca8d8b5125b63ed47cb8bbb0fe61fdc3f48a3714c62de44f587e312d248b46f3964f2cc659dc4ec8deb2cbe49bc84e9507222a54fc97f8f1b15da33748c7931f2e0a4bd45ac96c112ae52a278dc6a9110a4b6c23587ef0c1e04443b2869924d25a6c8e18f1aa90327acb69965d143e5532a8dd51b0fc943668c790d8aa37564c3f887ef0f86546c3f194810fc60f2c356860f197a1f1429e846b18f61dfc9aa83872caa503cada8e051ac615d497186631a9e3342a8dc7f70fe2546cb2992db02ae04443f787a30c1e1f1403a87c308d6379cb1e958f2866129c25191f70aba4fd43d58d7eaca74b6ca8d8761087250c43f787a30fe2183c03a846b2ca614f4a4086ad07963dbcac994e90fe24dd4a8d4f6f9ede529c9129231262a438c6cc8cd52af2407c9b89590aca728d491695931f36298c4b4964f2cc659dcb2995ff290a525cac994e90fe24dd4a8d5497a92e4f144ab9098a92f53a4ac9951b21de525c7ce8f9b14c64454a6b93eb143e51e29bac7610fde183c2358c7b0efe569c9f786e30dce4dd46a08f5ca9af2ee4ac987ef1f2e2cec5bc965d29ae5bdc97f87f119162f343f7860f1f2e2cec5bc85ad18f61dfcae98c6b15da59fc98f551ba5b6546c0ab87f702222eec3f987ef1f2e01d4ac98fb5167653a45318b790fe227acb1e89d9143e37b484e8f6d2c6651c4b208ed7290a44548b887f72a360444ac980750fde11ac83c87f0a2e31fd45e68e7922e22bb466e96f725fe430484f8e6f1f524d649fc931f16a2463a8b8c46b0fde1d9434c917120d23dfaa8dd2db21de546c5e6917f16a228d4a4b8f9d1f3653a4531959321465a24b8d96532bfe52148ca93c5143e453a8cac7f31cf22eec3f78f971f362cec5318b79222a54fc97f90c1213e39bc7d4935927f24c7c8c794d72cba4fac50f9478aa3728d4916959308d63e6c3f78a630fe21deca8d9195278a255c84c519594c6564c3f894e90fde46546af95ff290a59043bd846b2a362d4451a8bbb1f2e43bca4b8f9d1f362cec5bc91152a7e4bfc80a93eb12d248b44ab8a1f2ce945feac987f10fde1fd43bd846b2a3628d49168f9b14c645fc9e28957213145fe53195930fe253a43f787f5232a357caff94852c821dec235951b12d22d4451a8bbb1f2e48b487794971f3a3e6c59d8b79222a54fc97f901527d6255c50f9674a02b1ed45a887ef0fe2183c7cb87c316762de4b2e94d7231e4c7cb8292f516b25b045768c7b0d5240548bf51959f6a27acb0989d91bd9574e21c87ef0f461dfc23586990abe43fcae991951f5a0dac1c2868f29f658a4a165497ab2611ac3f787f10b5a1dfca4b87f129d2492496d87f7022201d4ac9877f0b5a4c247d18e1ea92f1f8c29e9355292e34d435983872caa4b7477e93b11a0e3c9c91286191a5e1a2c8215249a5b6564c51a96891f36298c92493c5143e453a924c7ef0fe2183c7cb8a632b263e6c51a924929d211acb448d5f2bfe52146d590c32b7e2f343fa877f18f616b45808b3b16f2494cb7b8b51231e4c7c6c78c6b1cf25b7486091e1213e2bb4737869927e63ea49ac93f917763c9437193751d595b765a887ef1f2e564ca748a6316f239e4b8692f52dba2d62635c7ef0fe62ee463587a327f2431484f8e6f1f524d645ef91dd24be1b7c7029522adbb287c3f887c50f862cecb3496dc9f47440c1218c6b0fe556feac987f11aa21fbaa74ca630fee43bc5bc87f12b2627ac19c94e915da56fc7d19103048e096c12e82510fe62ee478087f517963bcc7b2822d299a1fa451b81112d1a1f944ec87e312ce3ed46d396632cee536c6f5926f2d3a541c93b82af05620aa488e87611a1a3f047f18a1f19ce329c7f7901b21a2443cae38fe10f461c8c59e95c916a25a1c66e93eb293e3ee497f918f2d82079c860931f16b24fe48d7568d86725a3498054cd8fee3e8c1288247299a1fca7b2c7f71f4609443fa825b04ba3c0412387f322060ce43f887ef0f463d943f481110fca10e4a7f846b05620aa43b095c71f82339caa08fe3221e0ecc7c4860f1c1153fe7b287f706723e8c12d825d1e021fa43f282510fea1fbc88182470fe61e8c21c811129d21fc43c0846b055e0ac415487c30ec2571c2d694ff1d7a3f0499e910f0f8a1f8caa08fe324ca128c7c686b322224b727b2c7e50fde1fdc7d182510fea096c1238f650ef60ac4b044f658fee3e8c12887f5048e1fbc7b287f09f471f947d190ef29d2))) (q (q (ReplayFast.packedGroup 6 0x44411687f1293e4e74a4c85ad0afa1f8c1c494b700ea055c841969f25b6379c8be90e72c7a406c2be85ad0ef611ac93491c32d05406e80d857d0b5a1dec3f2846b1dde56e46db91032d05406e80d802901123f6cb1d929aa037406c80b8ca3192e3c82b41d63b2d0541e63f290ef0fee546ca74959320f21fc464587f5045a4e8cb31971b2d121ab41e5853d16a21f145e6876108d650c47cd8a6316f216b43bf838718f659549f7940f1f464b6c3e18fb90d9a2cf4afc9641244a28d4aff961b2af252146d995911c8e287c8a79669278a4fac88a965d2a7e5b4c8c7970d25ea2d64b608aed248a44149608fa0acc74b6c3f1959312d2598cb2089eb2cee48b4a8d94e920f21fc47da8f9b14c643bc5bc89571b1251c4a4290c31f3a4afc4ec9563222a298c4b4895713d61f8c9168fb52ac6598cb3b8d8928e252145a887c519164e8c5e687f50ec211ac3fb85ad0efe31ec9f78fa3258e1f0cb6295f92b463ee418a8a35285e519c59e965d2a7e5b4c8c78cf502960524ac78a1f0946376c978952899eb57e451a8a6312d2255c3f1922d045a33d45ac9469143e376a95fd0ef0fee546ca74959320f21fc464587f521864afc7ce8a631f6a25a4b3189eb2cee255c6c49471290a1f8cb20922d16a24e8ca188f9b045a2de49278111259a367451a8a1f13b244546b48029219a37cc6ed92c1026a5974b5d94191b9e437c05e931f19162f34ab290dd2546363c860909f2b9a3ea49ac93f9177238045a8846b0b5a1dfc63d86a91e4a33d49078b5922ee3302861ca632b263ed44b4966313d659dc4ab8d8928e252143f19641245a2d44a8d94e920f21fc464593a3179a1fd43b08f9b21de08b43fb8b791602430c2d6877f18f64fbc7d195f9146a42649e294ed25ca2c04a7694e92b2641e43f88c8b0fea546c3fb85ad0efe3e8cafc8a350f861d849f78c7b16a21f149d18bcd08d63ed47cd90ef045a298c5bc8a1f21a24fac666946d28324b84927877f08d61e8c7a895a723d21b8c7ae52e1967a4b846fb8b5919ea489cac796ab25a64bd462f95332e194b96b6295a3062a0c44a338ccd28da50649638fb9285e463c59e92e125a62d649728f35235a33d2963c46b09424b1cac79376a8cf298c9f58a1f21a150be354942e99eb4374ab292a319ea519a83cc7e525b6564c4f587f729d2546c83c8deb0fe627646f696331abe355c3fa82431cf231ec29e846b1b7a3ee45e68b511f6a3e6c53196412bf228d4aff94851f5e4f149af94649f5f1fc459e8bbb16f24454a9f92ff2182427cae68fa926b24fe498f918f2da659749f58a1f2cd137ae3f2959321de53a4a8d87f320f21f8c03a922d12d21fdc5dd8a6318f637ac531959313d625a4b318faf1f6a59dc87787f72a3641e43f193090fe253a44ec94db28e252146d58c7b1f3a1fcc5a88075245a2cf45dd8f9b045a2de4b658e79048657744ab92db2ac6341488a91589a0b57e451a87f11f6a298c5bc8df32cba5b4c8c7931f1a0a4bd45ac9469143e376ab65d6cb0afa1ed42268c7b0d521dfc2d6846b269256f4aaf900d1ea612646a18e5923ee18949ae4deb8fea2f3473c82432bba37ac51a92db2bf137ae4f596631f5e3ed4b3b89d929b651c4a428dab0fe22d4459e8f9b16f237ac9e291152a7e4bfc860909f2b9a3ea49ac93f9263e463cb69965d12ae37ca984d5930fe243bca74951b0fe641e45a88fb513d625a4b318faf2cee1f8c03a8b3d17763e6c53187f716f24c2463d8e7904862764a6d9471290a36ac86193bd179a5774a9f92ff2182427cae68fa926b24fe498f918f2db24f14a328a3525b657e2aeec7f3048611acaee8fb919ea4fa401580b71dde54146db53bd8efe16b43f98189273a5b2c76c8ea7277941e63f895930fca503c7cd8a632b2625a43f987f720f21fd412192db2a3657e451a8deb278a2f348778d511f3a1fc4a7487e3245a1f947da89eb13b237b4b098d5f213a51c4a428b7914c627ac6f68fb52c263ebc6d591150fe61fdc12195f9146a2d4473c8f9717763e6c4ab8df32cba42cc97f90c1213e57347d4935927f24c7c8c78ed5143e376aa07c53d0f8a1f0c235877f070e503cb1f95a72caa47d488491f729be104cb1850798fca1f8c03a92db0fe2546c235877b0f6a183cac986a92c7e41e4783938d249e18e431b92c49aa31fc4a7492db0fc648b44b48a632b2627ac4ec8ded0fca3ed4b098faf1abe4274a3894851b563e5ca8d87f70fe62eec7cd8b791602430c5a893091aa239e412195f9179a28d46f593c519fa53b497f90c1213e57347d4935927f24c7c8c78ccd12ae37caa8dca632b26546cb49968913d61f944ec8fb5213a5a72b49d69314c627646f6951b2b2627ac3f28fb52c26597c6af926f29d21fbc84e8a3728ca541c88a87f12c9e11ac3b087e90fee322c3fa8319179a1f0c3078f9702222cec5bc85ad0efe43941c393ef1f464b6c3e291f50d9e43fc83a94a715da438c34a8cdd2db65bdc5a8918f263e363cb8690c125ea427c5ac95cd2d823ea49ac93f9177209a41358a1f2cd25534b5793eb1ff651ec94f93fd29595a4eac989eb13b237b43f28fb52c26546c6af926f29d21fbc84e8a3728ca541c53189690fc648b43f487f12c9e1e8c235876112ae5a4cb2e815700ea597c88a8c8b179a10e43e1860f1f2e1fdc0888b3b21de) (ReplayFast.packedGroup 4 0x427cae68fa926b24fe498f918f2d765a4484e9094aadf41e4ac990ef29d2546c3f487e50fe21fdc08887f325b61f0c3e288852c8a4914a4f956f20f2564c87794e92a361fa43f887f702221fcc96d87c30f8a22141809645248a1ab4a4f822d00ea420c6f3917d2232052c78595b922064c6cadb8e9f214a1894b3e932b046e40a410f9086aadf1ab444287c50f864b6c3bd846b0fee1fcc1808189045a15f49ec838703d247d4ab79103049e3d147538ff3202e06ac7248d991bfe013c9178f17205a439c843556f870e22149ec857d0ef611ac72086ad25b61fcc180956f2c7618940fc8dc12362486c70c8d671ee60fdc1fd9575256a4f2c7778f0aa7971f8c356846b0ef64f2c3698ed9078e3a3436a9224a48b1dec3f2924524d24fcc76c963b0c46544ab22c7f720f21fa408887f32a364b6c18087f1110a43bca4f87e32c8a01d40ab90831bce45f40a5928320f243bca8d87e90fca4b6c3f187f71bce055c03a949f02221fcc18087f1110a11ac0c4822d0eca49a48e1969b2ade3a7cb1d86250d5215f48438dc123624d1c76e8e4f2062021c97b52839e160b0cadc9103263656dcb1d90a50c4a4a0cb2d92f69e171fcc1808189045a3c2c6518c851c913c2e3f983011e164aec7ed549fa0f243bca8d87e90fca1fdc3f983010312)) (q (ReplayFast.packedGroup 2 0x392aac9ca6320f2564c4f590ef29d2546c3f489d91bda1f947da96131abe49bca42965f0fee1fcc0888a370fe2527c7ce92db0f861f144428e4b16a259149228aed24ee55bc6b992eb27fa287c576877b08d639045e589eb1bda3ed4b098bbb16f21fc48a793c51bea42cc97f93d9070e3d1c8fa94272182) (q (ReplayFast.packedGroup 1 0x1fdc3f894e92a3641e43f481112b26322c3fa831925b65b143f2876127dd322eac994e90fe2322c3f255938fee41e43f481112a361fccac987f525b6) (ReplayFast.packedGroup 0 0x3f387e10fe253a43e487eaa9d353a43e387f0a9d353a43e487f0a9d3)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080000808000000080001000000000000000044000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080000808000000080001000000000000000044000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080000808000000080001000000000000000044000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 86, 90, 156, 175, 207, 215, 235, 251] 0x800080000808000000080001000000000000000044000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
