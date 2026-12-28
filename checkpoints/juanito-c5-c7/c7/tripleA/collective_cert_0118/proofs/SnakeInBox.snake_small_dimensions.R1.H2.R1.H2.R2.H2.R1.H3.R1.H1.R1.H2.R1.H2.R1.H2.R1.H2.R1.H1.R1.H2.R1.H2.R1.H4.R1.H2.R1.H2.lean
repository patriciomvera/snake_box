import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x13225c0c817)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xf45e13c0)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xca58d240)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x11f637270)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xb2d5e2ba)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x108e0a412)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdedb624c)) (leaf 0x1d633c6584b)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x13f8ce)) (leaf 0x1fe3ec778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x13a25446885)) (.fork (leaf 0x1ca2b452885) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x12f8ae)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xd5da4246)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x13c8c8)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xbd5732e4)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x112e1e26a)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xe95cb252)) (leaf 0x1b235c698c7)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x14c69128a)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 19 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 31 6 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(prev h 25 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 28 2 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 16 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1021e420839)) (.fork (leaf 0x1c629c51883) (leaf 0x150870))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xf8dea25a)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xd159b244)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x19623c4688b) (leaf 0x125e44274)) (leaf 0x3e83e07a8f21c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xb8569236)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x10d613266)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xe3dc024e)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x1428d4)) (leaf 0x2023fc7c8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x16e29c51827) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1318b2)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12581a)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1306594b0)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0xc357f2fc)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x12621441803) (leaf 0x11862926c)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0xefdd8256)) (leaf 0x1f23646a8c9)) (.fork (.fork (leaf 0x1ba2744d88d) (leaf 0x156ea6290)) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 20 6 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 69 [70, 71, 101] (by decide)),(inc h 33 5 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 26 5 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(prev h 36 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 29 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 18 2 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨⟨(up h 78 [77, 70, 110] (by decide)),(inc h 47 5 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1c628c31823)) (.fork (leaf 0x3403005089e13826048020) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12d8aa)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x15222442809) (leaf 0x122e3e272)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xb55632c4)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x10ae0e41a)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x2782f03e03d0740d01601c) (leaf 0xe0dba24c)) (leaf 0x1de33c6388f)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x13ae6e280)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1c23745089d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1308b0)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xd85a9248)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x12de54278)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc057923a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x114e22442)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0xd216424847) (leaf 0xecdd2254)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x14785e)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 96, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 1 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(prev h 25 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 26, 22, 14, 62, 94] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(inc h 39 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(inc h 35 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 4 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(prev h 28 6 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 52] (by decide)),(inc h 17 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 46 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1b634c2d853)) (.fork (leaf 0x15a2a452885) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfb5ef3dc)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x123896)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x128e4a492)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xbad6e238)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1ec3a83d) (leaf 0x10f617268)) (leaf 0x3d03e0748e61c832054068))) (.fork (.fork (.fork (leaf 0x820f41c821) (leaf 0xe6dc6250)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x1b22e44c819) (leaf 0x146685286)) (leaf 0x54028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023f47c8f5)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x106e06262)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0xdc5b1360)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f4bc)) (leaf 0x2023f47d8f5)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xc6d8630a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x14a25444885) (leaf 0x11be3026e)) (leaf 0x1131ef))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0xf1ddc3b6)) (leaf 0x1f63746d8d3)) (.fork (.fork (leaf 0x1ba2744681d) (leaf 0x14a8e4)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(prev h 34 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 3 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 62 [61, 58, 30] (by decide)),(inc h 27 2 (by decide))⟩,(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 16] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 76 [92, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 24 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(prev h 6 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 66 [68, 74, 82] (by decide)),(inc h 30 6 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 18 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422744c891) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xf55e33c4)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x121812)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x120e3a272)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xb3d60234)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x109e0c416)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xdfdb824c)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x16e2644b817) (leaf 0x13866927e)) (leaf 0x1fe3bc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1da3345688d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xff5f725e)) (leaf 0x1c237450861))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x124898)) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x12ce52278)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xbe57523a)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x113e2043e)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xeb5cf252)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x17626c4981b) (leaf 0x1468dc)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 19 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(inc h 32 2 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 1 1 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 25 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 91, 11] (by decide)),(inc h 38 7 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 22 5 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(inc h 35 5 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 4 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 28 4 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 16 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xf21a42c849)) (.fork (leaf 0x16a2a4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfa5ed25c)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xd259d338)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xb9d6c2d6)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x10e615266)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x820fc1e839) (leaf 0xe55c3250)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x1722644a819) (leaf 0x143856)) (leaf 0x2023f4788e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1d22a453889) (leaf 0x2b7))) (.fork (.fork (leaf 0xd219424829) (leaf 0x105e04262)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0xdb5af35c)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x13a2644a885) (leaf 0x13165b4b4)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xc4581300)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x11a22442883) (leaf 0x119e2c26e)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0xf0dda3b2)) (leaf 0x1f23846c899)) (.fork (.fork (leaf 0x1422744a81d) (leaf 0x157ea854e)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 21 2 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 2 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 26 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 28] (by decide)),(inc h 15 2 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(up h 76 [74, 92, 12] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 24 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(prev h 12 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 74 [76, 78, 66] (by decide)),(prev h 36 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 66 [65, 68, 70] (by decide)),(inc h 30 2 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 18 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨⟨(up h 78 [80, 74, 14] (by decide)),(prev h 47 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x820f41882d)) (.fork (leaf 0x1c62cc528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc216424819) (leaf 0xf7de825a)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x122814)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x15226444809) (leaf 0x124641274)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11b806)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x10c611266)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xe1dbc24e)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x1422644b895) (leaf 0x13e6754e8)) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1ce2a453887) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x102dfe260)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xd95ab248)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x12f65727a)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x11e88c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x11662526c)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0xee5d5254)) (leaf 0x1f23646b8c9)) (.fork (.fork (leaf 0x1422744d88d) (leaf 0x153ea053e)) (leaf 0x2a04c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 2 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 26 3 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 14 2 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 76 [75, 74, 80] (by decide)),(prev h 40 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 23 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 11 6 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(inc h 36 3 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 29 2 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 17 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨⟨(up h 78 [77, 80, 70] (by decide)),(prev h 46 6 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1021fc3c877)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xfc5f13e0)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xd4da2246)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x129e4c496)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xbbd702de)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x11161b268)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xe7dc838e)) (leaf 0x1ea3746a8d3)) (.fork (.fork (leaf 0x13a26c4988b) (leaf 0x14968b288)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xb0d5a2b2)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x132834)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xdd5b3364)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1346614c0)) (leaf 0x2023f47a87d)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x120810)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x11de34270)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf35df258)) (leaf 0x1be36c6989b)) (.fork (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14b8e6)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 21 6 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(prev h 34 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(inc h 27 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 15 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨⟨(up h 77 [78, 73, 69] (by decide)),(inc h 43 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(prev h 0 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 31 3 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 2 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xc216410819)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf4de23c2)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xcb58f240)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x18e29c47887) (leaf 0x11fe3846e)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x11a804)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x10960b414)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xdf5b724c)) (leaf 0x1151cb)) (.fork (.fork (leaf 0x16e2644b887) (leaf 0x13766727e)) (leaf 0x1fe3ec7787f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1722a44c889)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x15587a))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xfe5f525e)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xd65a5246)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1622844888f) (leaf 0x12c651278)) (leaf 0x1f23dc74879)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11d80a)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11361f43c)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xea5cd252)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x1b62744d81b) (leaf 0x14d69328a)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 19 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 67 [71, 83, 99] (by decide)),(prev h 31 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 25 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 36 1 4 (by decide))⟩,⟨⟨(up h 75 [76, 67, 91] (by decide)),(inc h 38 5 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 22 3 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 10 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 72 [71, 80, 88] (by decide)),(inc h 35 4 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 28 3 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 16 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 77 [78, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1021f42083d)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xf95eb3d4)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xd1d9c336)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x126e46274)) (leaf 0x1181f5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xb8d6a2d2)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10de14266)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x128820)) (leaf 0x1e234464891)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x14267d284)) (leaf 0x2023f47c8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1c2364688c9)) (.fork (leaf 0x15229c52889) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x105603262)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xdadae24a)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x130e5a4b2)) (leaf 0x3f43f87d8f21d43685d07a)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xc3d802fe)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13783e)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf05d93b0)) (leaf 0x1c236464899)) (.fork (.fork (leaf 0x1422744a88d) (leaf 0x1576a754c)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [30, 32, 62, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 20 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(inc h 33 7 (by decide))⟩,(bitC h 57 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 2 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 12 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(prev h 36 6 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 18 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨⟨(up h 78 [80, 74, 70] (by decide)),(prev h 47 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x15229c14827)) (.fork (leaf 0x1c629c528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf75e725a)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xced96242)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x19226448889) (leaf 0x13a844)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xb65652c8)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x1338b6)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12781e)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x16e25c43817) (leaf 0x13be70280)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1722dc548a7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1578fe))) (.fork (.fork (leaf 0xda19431825) (leaf 0x101dfc260)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd8daa248)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x13d84a)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc157b2f4)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x115623444)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xed5d3254)) (leaf 0x1f23846c8d7)) (.fork (.fork (leaf 0x11519b) (leaf 0x15369f28e)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 68 [72, 76, 100] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 1 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 75 [67, 91, 11] (by decide)),(inc h 39 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 23 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(prev h 28 7 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 17 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨⟨(bitC h 12 1 4 (by decide)),(inc h 46 5 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce38c33863)) (.fork (leaf 0x15a2a452825) (leaf 0x153876))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfbdf03de)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x12964b494)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xbb56f2dc)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1fa1f42e83d) (leaf 0x110619268)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xe75c738c)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x1448d8)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x119882)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x107607262)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x1721041c819) (leaf 0xdcdb2362)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1aa2744a885) (leaf 0x133e604be)) (leaf 0x1fa3ec7a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xc7d8830e)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x1388c0)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12c828)) (leaf 0x1be36c698cb)) (.fork (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15eeb6294)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 21 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(prev h 34 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 3 2 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 62 [46, 30, 126] (by decide)),(inc h 27 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 43 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 0 1 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 24 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 92] (by decide)),(prev h 12 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 74 [78, 66, 106] (by decide)),(prev h 37 5 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x820f41081d)) (.fork (leaf 0x1c22844e891) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xf5de43c6)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xccd92242)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x15226444885) (leaf 0x121e3c272)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xb45612c0)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x10a60d418)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xe05b924c)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x16e25c49887) (leaf 0x1408d0)) (leaf 0x1fe37c5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1722d44c895)) (.fork (leaf 0x15229c51827) (leaf 0x15687c))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x1005f925e)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd7da8248)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x12d653278)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xbf57723a)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x114621440)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x12a8a4)) (leaf 0x1ee35c698c7)) (.fork (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 19 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 32 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 1 2 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 25 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 13 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 67, 91] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 127 [111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(inc h 22 7 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(prev h 28 5 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15a29451885) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xfadee3da)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xd2d9e33a)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x128649490)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x11c808)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x134838)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0xe5dc4386)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x1722844c819) (leaf 0x145683286)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023fc708df)) (.fork (leaf 0x1722c454829) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x106605262)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xdbdb035e)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x13e8cc)) (leaf 0x1161fb)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xc5d84306)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x18a23442883) (leaf 0x11ae2e26e)) (leaf 0x1e23bc5786f))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf15db3b4)) (leaf 0x1c23644c859)) (.fork (.fork (leaf 0x1ba2744a88d) (leaf 0x15b6af55c)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 21 3 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 34 3 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(prev h 15 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 76 [80, 92, 12] (by decide)),(inc h 42 5 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 84 [88, 92, 20] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 24 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 37 1 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(prev h 6 2 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 66 [65, 70, 98] (by decide)),(inc h 30 4 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 18 5 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨⟨(up h 78 [74, 70, 110] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x820f41c835)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf216424819) (leaf 0xf85e925a)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xd0599244)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x124e42482)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb7567236)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x10ce12266)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xe2dbe24e)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x1b22644b895) (leaf 0x13f6774ec)) (leaf 0x2023fc7e8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1ce2a453827) (leaf 0x158880))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x103e00260)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0xd9dac248)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x2c84d09612824c41012) (leaf 0x12fe584ae)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xc257d23c)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x11762726c)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12b826)) (leaf 0x1f23846c8d5)) (.fork (.fork (leaf 0x13a26c4a88d) (leaf 0x1546a1540)) (leaf 0x3205404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [26, 28, 30, 32] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 20 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(inc h 9 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(prev h 33 3 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 2 1 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 26 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 76 [75, 74, 108] (by decide)),(prev h 40 7 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 23 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 36 4 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 5 2 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(inc h 29 4 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨⟨(up h 78 [77, 74, 70] (by decide)),(prev h 46 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x15229444885)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x154878))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xfcdf23e2)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xd55a3246)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x11218d) (leaf 0x12a64d498)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xbc5712e0)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x13583a)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x1298a2)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x13a26c4981b) (leaf 0x14585a)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb1d5c2b6)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x108609264)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x12689c)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x115195) (leaf 0x134e624c2)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc958b240)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x11e635270)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0xb215c29817) (leaf 0xf3de03be)) (leaf 0x1b634c6589b)) (.fork (.fork (leaf 0x14227c4d88f) (leaf 0x1626bd296)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(bitC h 5 1 2 (by decide)),(prev h 34 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 44 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 25 2 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(bitC h 9 1 4 (by decide)),(prev h 37 7 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 7 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 31 4 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 19 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨⟨(up h 79 [80, 77, 71] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x16e25c1b817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xf4de2258)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xcad8e240)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0x18e25c47887) (leaf 0x11fe38270)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xb355f2bc)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x10960b264)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xdedb636a)) (leaf 0x3943a86d0ce19832c6108a)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x136e6627e)) (leaf 0x1fe3ec778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x15a29446885)) (.fork (leaf 0x15a29442825) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfddf425e)) (leaf 0x1c23746c861))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xd5da4346)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x12be50278)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xbdd742e6)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x11361f26a)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xe9dcc252)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x14ce9228a)) (leaf 0x78070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 19 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 67 [71, 75, 99] (by decide)),(inc h 31 7 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 25 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 13 3 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 22 2 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 3 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 16 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 6 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x820fc1e83b)) (.fork (leaf 0x1c62ac51883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xf8dea3d2)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xd1d9c244)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x126645274)) (leaf 0x1161f5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xb85692d0)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x10d613424)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xe45c124e)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x1b22844c895) (leaf 0x141e7c284)) (leaf 0x2023fc788e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd219c24829) (leaf 0x104e02262)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x12589a)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x13a25449885) (leaf 0x130e5a27a)) (leaf 0x1f63ac6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xc3d8023c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x14621441803) (leaf 0x118e2a26c)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf05d9256)) (leaf 0x1f23846c8c9)) (.fork (.fork (leaf 0x13a26c4681d) (leaf 0x1576a7290)) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 20 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 33 6 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 2 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 26 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 76 [74, 80, 108] (by decide)),(inc h 41 5 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 24 2 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 74 [73, 78, 66] (by decide)),(inc h 36 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 5 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 29 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨⟨(up h 78 [77, 70, 14] (by decide)),(inc h 47 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x720dc14827)) (.fork (leaf 0x1101a1) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb215424819) (leaf 0xf6de625a)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xce595242)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x15226448889) (leaf 0x12363f272)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xb5d642c6)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x10c177) (leaf 0x133836)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x10a13d) (leaf 0xe0dba372)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x1ae2dc4b887) (leaf 0x13b66f280)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1622b4548a5)) (.fork (leaf 0x16e2a453887) (leaf 0x15787e))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x1015fb260)) (leaf 0x20238450861))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd85a9350)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x12de544a6)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xc0d7a2f2)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x11562326a)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x1921a42c849) (leaf 0xecdd23a2)) (leaf 0x1c23646b8c9)) (.fork (.fork (leaf 0x10f19b) (leaf 0x1478de)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 20 2 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(inc h 32 7 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 1 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 4 (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 75 [67, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 23 2 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 11 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(prev h 35 7 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 28 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 100] (by decide)),(prev h 17 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨⟨(bitC h 12 1 1 (by decide)),(pinD h 46 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1ca38c32863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfbdf025c)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xd3da0246)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x12964b276)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xbb56f238)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x1fa1f43683d) (leaf 0x10fe18268)) (leaf 0x1161e9))) (.fork (.fork (.fork (leaf 0x820f418821) (leaf 0xe75c7250)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x3605c0a01322584a088) (leaf 0x144858)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x119802)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x63e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x106e0640a)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0xdcdb224a)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x16a2744a885) (leaf 0x133e6027c)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xc758730c)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x14a25446885) (leaf 0x11c63126e)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf25dd3b8)) (leaf 0x1ba36c6989b)) (.fork (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15e6b5294)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 21 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 10 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(inc h 34 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 3 2 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 62 [54, 30, 126] (by decide)),(inc h 27 3 (by decide))⟩,(bitC h 51 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 16] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 43 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 6 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(inc h 12 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 74 [78, 66, 90] (by decide)),(inc h 37 5 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 66 [70, 74, 82] (by decide)),(inc h 30 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 18 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf5de4258)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x121892)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x19224444885) (leaf 0x12163b272)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xb4561234)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x10a60d264)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xdfdb836e)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x140850)) (leaf 0x1fe3bc5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1422744c895)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xffdf825e)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd75a7248)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x12ce524a2)) (leaf 0x1f23d46c8b9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xbed7623a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x11462126a)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x12a824)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x17626c4581b) (leaf 0x14fe9828c)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 19 7 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [66, 72, 100] (by decide)),(inc h 32 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 1 2 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 13 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(inc h 22 6 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 11 2 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(prev h 35 5 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 4 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 28 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 77 [69, 93, 13] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x19a32c2684b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfadee25c)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd2d9e244)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x128649276)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xba56d2d8)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x10e615428)) (leaf 0x1e23a464869))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0xe5dc4250)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x14226444819) (leaf 0x1438d6)) (leaf 0x2023e4788e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x2023c4708d1)) (.fork (leaf 0x1722a452889) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21a424829) (leaf 0x105e04406)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xdbdb024a)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x13e84c)) (leaf 0x1141fb)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xc4d82302)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x12a23442883) (leaf 0x11a62d26e)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0xc214426811) (leaf 0xf15db256)) (leaf 0x1f23846c859)) (.fork (.fork (leaf 0x1ba2844e88d) (leaf 0x15aeae55a)) (leaf 0xd212414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 9 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 2 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 26 7 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(inc h 15 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 24 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 37 0 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 66 [65, 70, 74] (by decide)),(inc h 30 3 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 18 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨⟨(up h 78 [80, 70, 110] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c629451883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xf7de83ce)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x122894)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x124e42274)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x11b886)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x10c611420)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xe25bd24e)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x13ee764ea)) (leaf 0x2023fc7e8f9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15229c43827) (leaf 0x18c711620))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1035ff260)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xd95ab354)) (leaf 0x1111c5)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x12fe5827a)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xc1d7c23c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x116e2626c)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xeedd63aa)) (leaf 0x1c23646a8c9)) (.fork (.fork (leaf 0x1ba2844e89b) (leaf 0x1546a128e)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 20 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(prev h 26 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(prev h 40 6 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 23 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(prev h 11 6 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 4 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 5 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(inc h 29 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 17 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨⟨(up h 78 [77, 80, 110] (by decide)),(inc h 46 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2b452885) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xfcdf225c)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xd4da2342)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12a64d276)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xbc571238)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x111e1c268)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x129822)) (leaf 0x1ea354698c5)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x149e8c288)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xb155b2b4)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1328b4)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12681c)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0x3283505a09812a24842014) (leaf 0x134e6227c)) (leaf 0x1fa3d47687d)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x120890)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x11de34466)) (leaf 0x2023c4748b1))) (.fork (.fork (.fork (leaf 0xee1642b853) (leaf 0xf3de0258)) (leaf 0x1f636c698cb)) (.fork (.fork (leaf 0x2f05009d1342504601c) (leaf 0x161ebc296)) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 21 7 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 34 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 3 4 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 27 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 37 7 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 31 3 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 19 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x14226410819)) (.fork (leaf 0x1c22844f899) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf55e3258)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xcbd90240)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x15226444887) (leaf 0x139842)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11a884)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x109e0c264)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xdf5b736c)) (leaf 0x1ba3446688d)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x137e6827e)) (leaf 0x1fe3ec6f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1d232454889)) (.fork (leaf 0x1161a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xfedf625e)) (leaf 0x2023846e861))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd65a5348)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x340580a012223044010) (leaf 0x12c6514a0)) (leaf 0x1f23d4748d9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x11d88a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x113e2026a)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xeadce252)) (leaf 0x1be35c698c7)) (.fork (.fork (leaf 0x17627c4d81b) (leaf 0x14685c)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 7 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 25 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩,(up h 127 [125, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 22 4 (by decide))⟩,(up h 112 [110, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 35 4 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 28 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 16 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x19231c24847)) (.fork (leaf 0x15a2a4528a3) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12e82c)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xd259d244)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x15a23445885) (leaf 0x13b846)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xb956b2d4)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x10de14426)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1288a0)) (leaf 0x1e238468891)) (.fork (.fork (leaf 0x13225444819) (leaf 0x142e7e284)) (leaf 0x2023f47c8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1622a453889) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x105603404)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xdb5af24a)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x16a25449885) (leaf 0x13165b27a)) (leaf 0x10f1fb)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xc458123c)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1378be)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf0dda256)) (leaf 0x1c236464859)) (.fork (.fork (leaf 0x1ba2844e895) (leaf 0x157ea8290)) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 9 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 2 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 26 6 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨⟨(up h 76 [74, 68, 12] (by decide)),(inc h 41 7 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 24 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 74 [73, 66, 90] (by decide)),(inc h 36 7 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 5 6 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨⟨(up h 78 [80, 74, 110] (by decide)),(inc h 47 7 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xf21a41c829)) (.fork (leaf 0x1c62ac528a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xf75e73cc)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xcf597242)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x13a8c4)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xb6d662ca)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x10be10266)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x12789e)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x13be704de)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1e23a4588a9)) (.fork (leaf 0x16e2a453827) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd260)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xd8daa352)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x13d8ca)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x11e80c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x1368bc)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xeddd4254)) (leaf 0x1c23646b899)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x153ea028e)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 20 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 1 7 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 26 2 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(prev h 39 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 11 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 17 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d638c35863)) (.fork (leaf 0x16a2a452885) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xfc5f125c)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xd45a1340)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x129e4c276)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xbbd70238)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x110e1a268)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xe7dc8250)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x148e8a288)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xb0559232)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x10760740c)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0xdd5b324a)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x13a25442815) (leaf 0x13466127c)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xc8589310)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x11d633270)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12c8a8)) (leaf 0x1f637c6d8d3)) (.fork (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14b866)) (leaf 0x3205c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 21 6 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 3 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 15 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 0 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 24 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(inc h 12 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 74 [78, 66, 10] (by decide)),(inc h 37 6 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 31 2 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844e821) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12d82a)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x12263d272)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xb4d622c2)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x10ae0e264)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xe05b9370)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x16e25c49817) (leaf 0x13a66d280)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722dc4c897)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x130830)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xd7da834e)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x12d6534a4)) (leaf 0x1f23d45c879)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xbfd7823a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x114e2226a)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xec5d1254)) (leaf 0x1ae34c63897)) (.fork (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x150e9a28c)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 32 5 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 1 3 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 25 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 75 [73, 91, 11] (by decide)),(inc h 39 4 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 11 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(prev h 35 6 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 4 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(inc h 28 6 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 17 2 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ae34c2b853)) (.fork (leaf 0x16a2b4548a5) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xfb5ef25c)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x123816)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x128e4a276)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x11c888)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1348b8)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe65c5250)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x1b22844c819) (leaf 0x145e84286)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x2023fc788ef)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x2bd))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x106605408)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0xdc5b124a)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x16a2644a885) (leaf 0x13365f27c)) (leaf 0x1181fb)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xc6585308)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x18a25442883) (leaf 0x11b62f26e)) (leaf 0x3dc3f8778ea1cc3385706e))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf1ddc256)) (leaf 0x1be3746d8d3)) (.fork (.fork (leaf 0x1ba2744a81d) (leaf 0x14a864)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 21 4 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 34 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 76 [80, 108, 12] (by decide)),(inc h 42 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 24 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(inc h 37 4 (by decide))⟩,(bitC h 60 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 6 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 66 [65, 74, 98] (by decide)),(inc h 30 5 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 18 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xf85e93d0)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xd0d9a244)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x125643274)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0xb7d68236)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x10ce12422)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xe35bf24e)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x142854)) (leaf 0x2023fc7e8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x16e29c51887) (leaf 0x158900))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x131832)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd9dac356)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x13065927a)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xc2d7e23c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x117e2826c)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12b8a6)) (leaf 0x1c23646a899)) (.fork (.fork (leaf 0x1ba2744d895) (leaf 0x148860)) (leaf 0x5209404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 20 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(inc h 33 4 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(prev h 26 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 11 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 5 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 29 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 47 0 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x19231444885)) (.fork (leaf 0x16a2b452825) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x12f82e)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xd55a3344)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x11518d) (leaf 0x13c848)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xbcd722e2)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1358ba)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xe8dca252)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x1458da)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb255d2b8)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x108e0a264)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xde5b524c)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x117195) (leaf 0x13f84e)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xc9d8c240)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x11ee36270)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf45e1258)) (leaf 0x1f636c6989b)) (.fork (.fork (leaf 0x1be2844f88f) (leaf 0x14c868)) (leaf 0x720dc0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 10 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(bitC h 5 1 4 (by decide)),(pinD h 35 0 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 16 2 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 13 2 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(bitC h 9 1 5 (by decide)),(pinD h 38 0 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(inc h 31 5 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 19 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [11, 12, 27, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36f463c89009b7b36e46de88f09b7337546dc88de9bab235c46c8dcf9b9e0ce43d74dcf807e0cd43d64dc79b9a371c4e44dcd9376365c4de4dc79b8e37146e089b7134a374c6e689591282250c497892300f624626e6cdc91b8e36e46de8c791b8236dc4db8dd3137226846e8898d12e6373446f88f11b9e240448889249ba7269c4d28807129137464d389a512f6203c4be4dcf9b7236f463c8db7134e26944b9897512c2258c4aa893f1b9a237c47889011222248448c891b01320f5c3d74dcd92c625844d389a511ae236404d83d90f5d371e6e48dc7134537264ca8d8f132d371e6e38dc11b8a26444c9897b12fa3724491894318ee25cc6e5c9611016258a63bcc7712b137264be897b12321ff448d4dc59b8237144944dc19b8236dc4894dc19b8231e44814dc19b7a37044794dc79b72371a6decdb91b7a23826dccdb91b1623326dccdb91b8636d445b88b9115a22bc44f888b110a1f844434dc79b8e36f46e08dc51b6e31e44bc8c7712b225dc4b1896111c223cc48189131252250c49189251232246c488890111e2237c46b88d9013a0f743d74c779b8a36e46c58dbd1b8231e46db8dbb18ee36fc49388b7128223344ad88e1127a23cc4918903122537166e28db7122937166e28c79120937166e08dc511e937066de8dc111c936f66de8d8b119d36f66dc8dbd117936e66e18db91141370e44c8d89113536fe6df89489b8f371c6db8c791b8a37046c58dbd12ba257c4a48dbb128231dc4938915120a23d447288cf117636fe45687e9115d31de4a489190ff6246a6ddc949125e20044984dc79b8e37046e28db718f2362c6dc8945128e24bc4988dbb119e239447a8905122a249c49489191226240c47988e1119a31dc45088b700fa22b263bc89918ee226a6ddcdbd1b7222ec45e88af114232ec44d4dc79b8e36dc63c8dc51b82362c6de8db91b6a24ac4968919122a241447a88e311ca235c46788bb117a22b44518013110a222a6e0cd8b1b8223426c5c8c51b16231a6e3cdb71b8e245a6dbc9091b2a242a6e3cc791b8e241a63cc8f91b1a23ea6e3cdc51b8e23da6e2cdc51b82239c47488d711a2231463c88c69b8f371c6e288ea9b8f371c6db88d49b8f371c6dd88c29b8f371c6df88aa9b8f371c6e188969b8f31c463788829b8b36dc6e088d29b6f36ec6db88c09b7736fc6dd88a89b7f370c6df88949b8731bc63688809b8336dc6de88be9b6f36ec6db88a69b7736fc6dd88929b7f31b4635887e9b7b36dc6dc88a49b6f36ec6db88909b7731ac634887c9b7336dc6da888e9b6f31a4633887a9b6b319c63288789b6336c46164db3985636c63e28c289b4b36945894daf9b4a2c426d6cda5161d36ae6d28b0c9b5336945854da7961236963dd8b069b47002441b800a9b43002441a800a9b3f0024419800a9b3b001441880069b37001441780069b33001441680069b2f0024408800a9b2b00143fc80069b2700043fa80029b2300043f980029b1f00043f880029b1b00043f780029b1700043f680029b1300043f280029b0f1f1c3de87d69b0b1f143dd87d49b071ef43e387d29b031eec3e287d09aff1af40054d7d8d76002a6bdc6b9001535e635b800a9aef1ad40054d758d1a002a6b9c68b001535c6344800a9adf1a1c0054d6d8d0a002a6b5c683001535a6340800a9acf19fc0054d658cfa002a6b1c67b0015358633c800a9abf19dc0054d5d8cea002a6adc67300153566338800a9aaf19bc0054d55801619b40044d53801619ac0044d51801619a40044d4f8016199c0044d4d801619940044d4b8016198c0044d498bfe001a6a3c5fd000d35162fd80069a8717e40034d418bee001a69fc5f5000d34f62f980069a7717c40034d398bde001a69bc5d1000d34d62e780069a6717340034d318b96001a697c5c9000d34b62e380069a5717140034d298b86001a693c5c1000d34962df80069a4716f40034d218b76001a68fc5b9000d34762db80069a37001c2da80049a33001c2d980049a2f001c2d880049a2b001c2d780049a27001c2d680049a23001c2d580049a1f164c0014d0d8b22000a685c58f0005342625e80029a0f12ec0014d058972000a681c4b70005340625a800299ff12cc0014cfd8846002a67dc421001533e620f800a99ef10740054cf58836002a679c419001533c620b800a99df10540054ced8802000a675c3ff000533a61fe800299cf0d6c0034ce586b2001a671c357000d33861aa800699bf0d4c0034cdd86a2001a66dc34f000d33661a6800699af0d2c0034cd58692001a669c345000533461a18002999f000c1a08000999b0c940014ccb8646000a664c3210005331e18f8002998b0c740014cc3860a000a660c303000532fe1808002997b0bfc0014cbb85fa000a65cc271001132de1378008996b09740044cb384b60022658c259001132be12a8008995b094c0044cab801209440054ca9844e0012653c225000932961008004994707fc0024ca183fa001264fc1fb000932760fb8004993700140fa8006993300140f98006992f00140f88006992b00140f78006992700140f68006992302dc0044c8f816a0022646c0b30011322e0588008991302bc0044c87814a0002642c04d0009320e0258004990301240024c7f808e001263ec045000931ee0008043000531e601c800098ef008c0004c758042) (q (ReplayFast.packedGroup 6 0x390604780931c813e6e0c08f9a9f3b060c7cdc4850f6d3e6661a8e57186d3e5e30d877e9f2b1ce47b74f9381a603646c24f919ebe215c3854f8f8f861a947b84f8d85ae1f227c5c1710f913e2603581f89f0f277422b89de9f0b114c3e74f838f863a047b84f8182ce1f227bfc219006602027bec2f70f593dee3e58f1f1edd3de635287b09eef1ec435287c89d031a9c74087c89eeb362c6ea4f738f92086c0b682a69ee31c243e14f6f8f2e1f2a7b6cb150aae2c5a7b5c5510f593cbe79787c29ed31f0c79787be9ecf0e041c38d829ecb1e643e54f6382121ee27b0c7cb0f26217c3cc4f5f8e0a1f0a7aec58d0f813d6e3c987ca9eb3168c32a4f5780d6015c7aac239047636027a9c7b50a22213c2844f5182b202ac7a7cf451d1a3d36791807101053d2e06a80d11b093d2625684a91afa3942791cf1b01021fdc7914f4783461ee27a2c06d00a2022a7a1c7b905a2066c0dc4f418abe159c77a4f3f830e1ee279ec0951d36360279dc6591a4a195279cc7ad05f620fc17c4f1f9e3e1cec3da4f378e1621643814f358d86361a799c5a10b523cc60f187c09e5f1c2443387049e5b086c3e44f2b81ba3612794c3fb0f5d3c9e3e4807100da360413e8215054d3c960288f2380c63602790c759055e1f2a78fce57051a1f2278cc7b51e32136c08a87b69e3b3bec7718e449e37020c3ee80869e33052c3da4f1785461f2278ac42f0f613c4e21784a89e231f040f481bd03c53c3e3e5819b050e38ea786c5db0ba6360a785c7af07f221041fb4f0980ba013c6c04f078f6a133c2a185109e0b066c0ca819d0f961edc3ab87969e071b3c3e14f01843a088c3df85a30ae93bfe0ea87be9dfb1ebc77887cf07ea33342554efb8dc21b6c6c34ef98caa195c30686251b053bde0a487b49deb0edc1df87ce9de71ebc7528d8307760fe272fc44b1cbd3bc6194832d0f9d3bbe40c81b89ddb0cdc775c6d909513ba632a886d0cb93b9e6ec806109fd3b963d683310aa20bda771c6e70dbe361a770c7b707ba12442984edf890a14da76ec1a3032e3a9c26787b69db703b43d84e398f6a38e42884ed98d8e12142554ed78e261f2276ac373086e13fa769c2210f7d3b460a387b49d9f1eb43f180190f593b0e7618bac9b4336845fd4ecd9d862eba765cec317613b266d08bfc9d8f1ebc3018ec587820fda761cba91b362eaa6d0cbf71b422fe2760c7b50336051a75fcea51b06134c27f4e75890a39d2759c7b503363aca75ec19b0f6a066c0cb81a30f6e3aee267850e9d0f3a1c5e04eb99d0e2f0a75bce8717893ad65e8823d17a53ace14381469d631ebc1f983f71a46335c6c14eaf8f5e3a946c183bb07e93ab6207840b01153aae6cd8d809d53367c12b4ea78a6a1eda752c36506f2360a751cd9904fa07e2750c4a9096235e473a4e9f8b52168c0eb87be9d1f3a3c26387b09d3b03bc3d84e9b8786025c3db4e998f5e102c30983f69d2f05d43dc4e95879a360a749c4a9096235e436b8d869d23084c1048d809d1f042c26380f49d1b083c1028d809beb1edc3da84e31be93a2e22b80db0f693a26300860b1b053a1e5de8d9d177d3a161408e838e3e1eca65cc2c119720b12740c26d0d5a1ec26bbc7030e0235ac6bb8d869cff18a46c14e7d8c0e185c6c14e7b8f6202e40688dee9cf3343c3e74e778f2a1f2a73ac47f1b0d39ce198858a9ce317842ec8d829cdf00ac18887ac9cdb1ec41358e6b806603aa734c7030f85399e6988e6599aa360a731cd311b05398630f8d829c7338e472fc4551b0d39761c7850e9cb7208c0dc4e598c3e180c32d4e578e661cac3da828f0f9539563e186ab0b461c02729c31708dd394621e842b1b0d393e0138e4d80c20202725c433084e361a724c7b70eba0f3429a4e478bd617a42f1808100661efa722c2c70f95390e6d08d849c8308341018d809c7f1f0c370868f0e1138f6240842b095d38ee16287ca9c731ed422584d10a2138de6318c729c6b31846394d939b262e22719cd93170d38c66c98b849c5f364c5c14d919b222932716cd91149538ae6c88a489c5336445234e279b222912712cd911485371e6e389da9b9b37344e34e239b9a2712710cdcd1385387e6e689c09c3b37344df4dc99b92268270dcdc9133d38666e4899c9c2f37244cd4e159b9226626e2cdc5131d384e6e2898c9b8337044b84e119b8225ba6decdbd1275383e6de89389bb7376c48f4e0d9bb624726dbcdb7121d382e6db890c98f331e447f4e0998f223f26dccdb911dd37566ea88dc9c0f375446d4d8b9b16232a702cd8b1191370e6e1889e9c07370c44e4db59b6a2232700cdb5111537fe63288769bfb1f1c3b24dfb8f8e1c826fcc7bd0b0537de3e282909beb1f1408b4df3803e1eb26f8c2870f6937b60a687b49a0f341c68087c30e121b243608dec9bdf03d43d84ded889211446c34deb8e261f226f4c1870f71379e3de87ad0f8207242ac4de5889a11746c34de38f7e06f40f481d49bc31efc2d085a90f82377e0de81d49bbb1f0c2d086d30e0131de3ab877e9b272dfc6c98b809b2328fc6c88a409b8b37044ba8dc518ed375e03980750f6a36041cb8d991b0537066de8dc11bad37166e08dc5128536f66ed8dbd124137066de8dc11249376e48c891b1bb3017c3d7837700ca1eb26ebc93f12aa255c6dd89389b7b36f46db89109b7b) (ReplayFast.packedGroup 6 0x3f245db503ba0763b2a81ed03d1d993f267e48ec2a0772e7481d503d973640f27e4cb991f91369e57b8da6a087410c8165045a08a40fa823d0472081416682c9054a0b7416c7e55053a0a62b0482b505d952e41726c8cd91205d38b6716904e9c5738ac8284e299c524182713ce2720c53f3e7e78a291c4938764d48e1c9c2b25fc70a4db99b72376a704ce091c1936e66dc8db69c1338247054db99b7231e2704ce0911da381c4588e049c07380c6ff88889f7f3c847df4ef98bce1efa71bcc5b1c6e315c62a8c531c6a317c41d8c5c9fe73fcc3d74ebf9d7e1eca7bccf790f853c9e3ff8f269aef35dc3e14e599cb23be2839c31720e53e266cc8f88a02f0dac80b4ed59daa1eca6f0c5a31bc143fe6ec837aa1fb3a0435850fb9b9e0cea665cd0319953cde79b87c2a1f3060c3dc4ecf9d9e37ca65cccb90f9543de0bd87b6a1eb0b043e550f38a721eda878c70b0f85363e6c78402a1df14c43db50ed8a661eda875c1e50f8143a615087c8a1cf1e443e550e58f1e1f2a871c3f90f5d438600d87aca1bf03cc3d850dd81e21ec286dc0eb0f61436628587b4a1af1d443e450d58a6e1eda869c5090f69434628987b4a19f14443da50cd8a1a1ed2865c3f50f5d43266d186bea18f365c21250c59b2a0d726ebc06f1bad430e2bb87bea1830b0c3e550bf857e1f2a85ec2c90f9537de72b8df6a17715f43df50b985f21eb285bc12b0f6542d60dc87b8a16711dc3d850b185561f22857c2a50f9142b615487c8a15711c43d850a988f21ec2853c46f0f61429623987b0a1470fdc3d750a187e61eba84fc2fb0f59427623a87b0a137028c3d750999b3207e284bc1e70f81425600e87aca127005c3d650918e0e1f0a6c6cd8d068d423e2bd87bea11b15d43df508b8af21efa844c5730f7d3fbe6be8feea10f044427187b4a10b1edc67b8cf90a6d420e0378053010d4206682907f8dc61f3a83ec58b0f8141ee03090798052020283bc5a30e1941d635086991b0d41ce737830f1e8a1eb2838c06d00e23602837c19503361edc3ab87caa0db06540cd87b718ee1f2a835c7c30b461aa438050698f920b3c833c28720213fbe6b78fee9e3f1ec428a8e5f08ed395e72b8f1e9e33133c78c4dc39b8622d2832cdc311653f3e7e78a52a0c73f3c52a50619f9e295a7e6cfcd1565417e7e68ab4a0bb3f34558505b95ae2b6a82ccad715b9415e56b8ad89f973f2c57550559f962bb2829cfcb15d13f267e48ba29f8f3f1c5e54fc59f8a2fca7e1cfc318053f067e08c0a9f4f3e9c6184f999f3230e265fccbf189141467e78a58a09f3f3c52d504d9f9a2ada825cfcd157141267e68abaa08f2b5c56f504595ae2b82821cad715c541067e58aeea07f3f2c578503d9f922e9281dcfc9174d40e67e38bcca06f3f1c5e750359f8a2fd2819cfc3180940c67e08c0ca05f3f3c52e502d9f962bca815ccbf189537366e689d8a0533e9c61950279f3230ea6e3cdc713e5394e3d8851f1ca5409624484811b0d408e6528c9f010d395e1448e570f91408613a82771b09407e01980350ae540763d8808b026203d280dc5e710d23a0480550199ef21f0a80bcdd906e6020480ac0270f59404e21b87ac9a4b1f2c6928d290f29404615387c89d033a043e1500f80b20202806c7b108e233bc237500b8f9205cc1504f798d9e3f4c3804f638f863d8c0838f790e01402638087c2a00f12a42568cf11fd1401677d8f8ea00718247b3500186260c1c3e74fff898e1c027fecd6f1b0d3fee6b78cfb1b0d3fe678583f70f5a373c7994ff79b9e0cbc79987ac9feb019c6c04ff38cb23fc61f983f71a863a927f7ccf71b0d3fb61e08ea69fd7134427f4fe99afa361a7f3ccdb1d4d3f9666e8ce11d4d3f8e218832f09513f8626784fe9e67168479981bd0f813f7e1dd83c11b053f7621c84291df53f6e0ce85470f693f663e4817104d60a827ebc16302e23f563d987130f913f4e26587c29fa3183c3cf877e9c271ec43d9851508ee1c6c72f4dc59b9e01047a44e018f66217427f4db5831e1ee26e9c7ad002e1f6400d4dc99caa1efa6c5c47f095d37560498d809ba3397c2884dbf9b7e25426e3cdc71b9b37346e88dbd1bb636dc63c8db91baa362c6e188b3115a37244d989a51c1e01fc4974dd19ba237046e489b31ba625426e8cdc9136a386c4d98dd1131136fe6df8dbb1c1e254a6dfcdbf1b8622cc6c58dd51b7231e46db8ddb1b7624d26e1cdc31b6a37fc43a88731c0222143ed88869b9337246e28e1112c62584709897b101625f27e7c7c314a2132c5274fcd955a3a5c5574fcb9f961edc3dc8ae703322b927e5cfcb0f962b9c2a28ae49f972b9c7a38ae49f932e7c6cc8ba09f8f3f1c3e0860f17913f1e7e387af179208dc5e34fc7979218745e34fc597de367c5f84fc398021f0c7408bfe9f83301c6d18c08997f31146238cbf1f7f1d7c3db4cbf988e3c846224fa7985e3e9c74287c89f4f1c546174f99986a30dc7cc8f1f9e3e1f2a7cccf991f4e1f22665cccb197e1f3a7dec7c30d461c2a7ddce570e5238ea7dccb150aa62c5a7dbcb27165215bc2b187ce9f6b009c0754fb3885e11ba7d8c0271f613d2e7a58eda9f6305747a64faf8a1e1ed27d6c4d91d4d3eae6ce8d829f53135408a87b49f4f30d41448c369f4b10bc27f4fa389fe1eca7d0cc5518b13e7e0af82870551))) (q (q (ReplayFast.packedGroup 6 0x42828b7c59b0ca945b6730865aa2d71efc19783370f5a1f046f1c02d1bc545a63e58f4721e940965089025141d3d2e3ef80c91e95329663e8ca51b01459e4568035115d459652f8fa914c1458e60c8ee3182d3cae4ef80d713b9437686d881321b939863128e609d173a2c7955147895e362c8a351618f621f2434b90d71ae642ca8afc963012225828aecb29039a2c9a8adcd231b06336466d90c6a2b33bec7bd515799e633c486a51559ac23bea802c433084e4012731ccdd1cc5454e72f90aaa2a33d9c3988faea29f1b1c24284aca29b435c38887311b0544fe34a869f1b0d36e677d90f0a28b2f448a28bd29f8f1ec483a8e529dd70ccc7754dff9b0e135c23f90d4a28b18cc8a24e0784d2098c6c2503198321ba460b4dc39c3e370c70b8e2113aa40c470e89ff1f82389c7038e2313ae27ac5028dcd1c3627c45038d91144240dc6ff8fc7143a36845398a6f1b722a2c5438a832082412c826912f1b5240fc816905b220236bc6d68dab16462c8458f8b3716662cbc5a68b49168a41445b28b61227d3aa60e38ea8a29735dc86b51498d8e12142565147890a361a8a2c6311b05450e5ab857f16a9450659c8b35220a2d345a48b6316be44fe827902f17262e448848e0d17c6418a68fcd1f1b0544f63e1868f1ee235ac86b513b8f62437440b8deea27300b43d6513780aa01a46c05135843e17ac3e4513396862d72898cb4316b1417e58d8b2a9c1338245984da796362cc2761cec31b4d414e8298da69d6f3adc82f512f94fe417a82eca7f20b93b267648a649f9f3f3c5324db99d9229aa819d033142944364fd8a149f8327ec50d505593a2278a70ec9d113d140a68148e1c9c2b385470e4fcb9f96382670490551d873b0c75cceb91d6f3adc7e3cfc71d933b247e1cfc3206740cc70fce1f1f813fce79d8ff29c3f387c818d031205336fc8144dc39b864432832d0651b71442e832910a9b7b41946de512da0ca44327e5d0651f9538268328e08a0ab419482a4ec3a0ca3b0a75cd0651d713ade8328eb69f8f41947e34ec9a0ca3b227e1d0651f8540ce83290329f8341947e04e1fa0ca387a818d065206140a683290289eeb41947ba4f99a0ca3e626dfd0651b7d443e832910e9c1f4194707512b8a9e1dba894c54f0e49449e31a8584a24b18d42ae51238c6a0f52890c63506f9447e31a833ea23b1bcc378511b8de6123288cc73f0ab5445e3b48766a22b1da41e95113834e0a4a888c24300f1370613d80e09b7b36f46e0510d9b7a25aa887cdbd221d383e707910ca217383c8854f759eea259a7cccf9912cd36e66dc8966a21f3dd44b6510d9f3225b2885cdb912d936fe6dc8dbea05740ac6284db1983a36c2712cc1f1c4936de60e8e24a06b40d460a5063a0c6305281dd03b1b6d41868308db6a21340ec5ed5107a0c22f6a6c9cb691b2541465b49050a20b2d9c8285103967a2d42880cb3b16a1410e59e8b529b4b36945924da99b522c92824d0492085410682490409d9b3b348204dff94ee2a3a702ca75151d3e9e53a8a909b2328946c85039944a40e26e3cdc71419386e6e38a0a9c23384470d4dc19b823e9a703ce111f4d3dd67ba894c9b7336e44a64f999b723e6263ccc5318b1380e4428e029c17221c7015027910a409a6edc887204d3f167e28c12a07b40f46ed4db7a07a2f72706d03d17ad3f267e48bd49bb73f245ec4db99b7224d26decdb91b793dd66dc8f74a057310c8154cbf988232fa6d8cc271b6138966128db09b67308c6d9503597d240d2831cbe7206940ee5cb903aa0c32e5481d4d9396fa364a828cb7b1b2538ce5bc8e32a09f2ddc7194e3196ea38c2817cb731c6138be5b88e2ea0af2dbc7174fcb9f962cb2704ce0916393f2e7048b189b4b2c146d24da9960636926d7cb011b5d36b657f8dac9b572bf46d55055a0aa36a26d3caf91b5138267048da6a0ab382457d504395aa410a820cad3208541165689044a07f2b3c8225047959a411a816cacb208d41665649058a0b72b1c82c4ec39d86416a829cac320b5382670490529d873824562504995564122766caa92091412e553904a9d972a94825504d95464132743caa12099417e54f905e9f9b2a7482f4eb99d723f3282eca991f993826704905c9d732a6c704ce0914f93ade5408e099c12298a7e3ce0914cd364651d8d90a07328f46c84e2d947238b281bca371c5938ae51a8e2a9b4328cc7154e29946238a2713ca2f1c513b267648e269f9f28ac7134e099c123f3a764ca2d1c1338245094fc3942e382670489f8a06727f4704ce0913c13f064f28e099c12273a70fce0913a5388e4d88e229c4326bc7105031a062387a70ec9ab1c3d38267048e1ca06338244d64e1b9316386a7d3c9891c3538664c38e189c2f261470c5029a052385a70ac9811c2d38267048e14a053260c704ce0912c936fe70489689b7b36f46df4e0f9c1e36fa704ce0912953e664a78e099c1224ca7bace09126d370e6e18f74a0cb41947ba4e3598be38d2701c8731c05409e43a8e029b6336c48134db39b663e626d8cdb1205136ce6d98fa6a06b40d48184fc59f8a3f0281ad03520653f167e28fc2a06b40d47644fc59f8a368281acbed20693f165f58fc4a07740ec81b503da07a40e27e4cfc91f8d40ee81d8eb6a07b40f475c4fc99f923a1a81dd03b177540f681e8bb89f93) (ReplayFast.packedGroup 6 0x38bc898d23f22614a463e48fd904224a428bac189031e45d43d94e118c12372e3ae877e9b8f1ebc30990e31cc6196a843c113210e1eda70dcdcd1c3627dc4fa8dc713ba20544ef4dbda53e36f44be897b1b96384291fcb6b247e2db2951cbb325461efc89a8bb4a5472ecc2f38bb4a2cf1f0c60886d1181d37366e692a1a5421eb48b387b1139a032c4e552a1939a110c4e55167939610d44e6529f915e4a7c3df91670f620c6c456529f915e00dc4564dc793de371a708d12d1c214a764ef846113b948be67990eea30b461491787bea36346c43db529b842a09fc8345299a1be1fac6f7529781260f246c08d9b1d114a5641490aca52700cc10c808ca523081c6c0528f962a070c58b528d843a43a28fcc7c91d021a648fc90e8a51702040458ca119063602944d10d1f9d443e2d1922a9c1f383c6dd910ea50f0c6418692858f5a4a0e0de90929edf1b847b7528192c60f244b0527fa1da339486a4ce799c6339c753527d8f6e39d486a527ba356433a925c6a923f2492a7edcf471fb549e62558853095949de3e4851b0e5e435a93ac4af095a10d46e79092a4e7165c315865ea4e31ec42498e75090611f484e84590f9d49be10e8fd8a4db0cbc21d84a8a4d734bc75e51d5a3aa1eba912c26724493eb632c87811f21349636487cb0f6e1d5c6928fad1d4e3d6c26b8efa9a4b184c3e587570e3a3492934c65910ca196a906c7b1241a42ca933d0a119ae428a932c38d2189498e7f790b2a4c31ebc19783732141497e68e8d2b1fbd38e68108e44a423484471c525d8a2a133c71c510984be0a0c78b524596722d34828909717be2cd49228b4916ae2d545b281df209e36145c9915d2211496e1c990d2a10b41bc0ca9084a4b33a04357900aa48b2f7c92251dd845a47728cecf072339495e5948827164d495658a81c9162d494e7ef90caa4a34174829517f9cde0c3c8bf8080a43f1ecc90f87b0a2ef10a47d15109965e44245a2906316c245da6ebd12d12c625841e28dd6a49f258c1e18960a317416c50c918b1f9949365348a829d17277c74589dca317462c541524b9d021a94805524997a22f4c923c241047e3602842cffd210a3c146b98d86a48b425c8a05243925e01cc4984fad8f6e184c3e5871d1a4a3eb47304f919f221f0a6ebc9492216375c497524195063f3291fcb5710562d5291ec39721a548ee73086589baf2524885912d1262258474d8dd6a4731f2c6c38efb0e6e3dba692c7cb07763f7c7308d251eb61bd432f5235890a11fc91a52379e7233f425552358d221a6c6c35233a04e0b847015231a356434a8d4c7c1066646a2917cb150aaa2c5a916c7c31b0e3bec34890f0a4573984914cf0d0cbd489e5ab8b5503c207643e6522584c23612911c03323e948869108f5a9bff37fc3db52219ad639da90fc5151e3e3e8c268921aa43b18dc7b2521b8d261a746c3521993be37944ee52179ad63c1a90acefb0e6a3d92909cb2903962c9a908c5150f69483e83d87bea41b211c854520ba10a361a904cb2f1689375e1c78dd6a40f409c1718e02a40b1ec484e8855214d480e1c78d82a403097c6c251ff9b0e3bec3498f70a3fb1ec485490a70d3a397a8fdcefb1ee147e610e87bea3ef1f0c3d88e6f2026429c3df8fdd0b4639a28fac21d010147ce11582351b0147c63ad8753233d3ff68428ffca3df10e42148d86a0271ec473780292026429a8f6cb5703be2d528f5d071010d47a66ce8d80a3cf24bc1c78930a3cb1ebc8d28f0a9d8341c476051e39f9a416a8f0cd97204147661e291d8a3ab031c06187ad065e475478551df8d9e1f0a8eec2291b0146a63e0859d23513a2e6f28da31d15476e21d87aca3b33cf41de91d79b36360a8e3c0c70186471c2544ccb9996434a8eac52f0955474e1cb808aa3a30e3c1cb8d82a39f35bc8694fb581863ed28e6c0331d22020284bcbd10c5e2f4a65bccb7212d472e8598fef095d47263d78dd900c242848e3c32f0f5946c673a91b11b0d471673a84df21a9470e3938fdea383398473b51bf8d8a1b546c351bd9cea43b28ddc6af0f7d3f6e7ed87caa3731ed401982191bde020c8d590d3071e01d47d5c3971f5636028d5c463235546b68968e171c4227548d651918f62146c72f9190a36f2d5c0ee8b54a2ab084c8aa51b586c60dd46c151b18f6e3f7c8d88d82a0ff0b7c16e82d920fe361a8d9c7b71ade3fbc6c391b189ca43ca726c7b1232242ac3d68e6f1c99469e3e583bb234e3f7a8d7cb3516922d948278b932212418c5f18e0d172240bc5af8b6116ae2d545a281dd165e360459481cf164d398e6a18e62a35b279c70e89df1c2a14044989064a35711846c351a98aa241f28d3ce610e4e39da8d2c5d50bba3f7a8d1cc192042305a8d0c7af1b063f7c1b18f28a33f1f2c8cec1970f6d466e2f18f58a333021c3f3808aa32f3f7c785519585be43128c9c3c5077a360a8c8c7b1216620f4855518f8f86166c32c8d0f21e1463636086c91cbd462e7138a6899c3436467090cea31336dc8155187a2c636da8c2cb15037e2c5a8c1ca1101f6283a8c0c7c3099a169c804517d99b645f28bfc0610f593e162278f84a2fb33547d7517b8f6a1cc469890d8a2f3113c2298ef4a2ef40bc5f18b911c1945d61b587aea2e71ed47b38d8309c243428aac1bb21314036853900d22a945c63d7832f06d2)) (q (ReplayFast.packedGroup 6 0x1ee40c48187030a05f43d787b70c361b6419b84ab219614bc7cb87a90f85388e3ad87571c4648429bac26b21b53dae1998f6aa5c301ac9705373850a4042811d023041640427b5c0331ed61efa9b7d36f0f694dc67be806700a641c474680829efb0204045806d1d193dae73780271ed63df29b7c3971f5d4db6013936b9ed6407a9b4c7b71cea3f7c879936790c243ba7b1ce7509554abe9578f62a6cb4a1c3df53638d464022640c08b194232028ddc027005238948dd87b0a6c31b443e1535f9e8a3a42712c0271cde429a65dc7af0c3a4ac28dcd1b90f6133066608cbaa4e3125c93851d5817e47527fccff90f5d3f167e28e249b9b373450451379b9a281a6decdbd226d4d7631186270f9d4d6e22187ad019e10fc3d95359815a1ee295cd2b90f954016429900499e73584679529b82aa4a6a94bc08f252d471e05f91c69e973d2c3d8513da27a1f229abcfe10f654cd699a87aea6ab05f43dc52c583124b1298cd3190f6547e634b91f8a2ff0c5c8bf51c980b64722809c0332025442688487c8a4df49bc3e44cb399661f22971ce9725c54b2e96587b8a5334a643d850dda1ba1ec2903d2070f594d4e848886f20114d463d587c2a69f1d5c753532b968a2d1c9958b40a69b1c4c3e450678f92086c8334e738d9a167c739534b8f72056c7a15349850e058499f53478d9a1e743bf53458f920b5c0b9930ca687368c72f5341a116349c844525da4ba1ed299fc7131d06404299ec1591e854cee860881f21794ce61438f26a3c72a4c8f1533784d6085c8744e7f8c4239fa99ac373066242827dcd2551f721f02999c7af08164282741d2bf1d054cc67e48be4a65f086c38a87c8a65b3cbc3c08660a3c3478477151a98f82183c8d44fb58f6205a47da50d194be421c5304ca1810232840454e659a6e399486850aba1561ec2989d3130f5d4cae59f925720bd33ce6c3930719e64342994c7b51ece4332993d0c310c64232992c6d9264718143bf53219b9e00ec2554fe799ae3f9a6eac08f1ba94c7e73a90ed21e61d6c26f8d86a63b38cc96e8b91263740bc718923f16b545868b09146a633043c0a890b6a62f030c06790b299df33bc67b84aea62b18146e553139012426a721c0ff1c854c467b390d8a61f1edc3ab90d49bc7378c3df52c18f9205ac96090e8a61b1f2410d90e89ce71f042a88e72990332046c0530b9ace355c6c35309a4f2405425553079ac233bc6c34d37a19e34dc8684cbda11232f485d53058c261dfa659c85d21ad32ee1ca8cbb211a00cc10c8082996b32d46598e44a60739bc0414c9fa1d2327c8564e859d0a1c4c85653018c26196a81dd10516c6413c5c98b5f205e2e4481d8b5b20ae2e3c81e903517c63ad65f28bdf1d6a3f227c4c27f041a08b40e28f88a5ff258c4b0924f1e7a1eda721d02525aa390a944d05b20b22afc82e92f125113a6e4b18e9b12c136ce6d992fd97c23f1460d52fb8f5a382c0068dda991724bc03789309c43388464552f9814e02b485151c5a38a1eda97bc1c90f594bd64f389fea5e7125c24990b2a5e328442438a0ea5bb2e4c81d8e0d25b94ba69748b28a5df1ebc2059170a14b0db46c150aba156214c85251c5a38a361a976c0ab1e854bae36787c2a5d315b45934e0189ae3802973c5d50bba360a972c6cf0f854b8e7ed90b4a30b04346f652538f5e46d49295255a4aa46143d652e180ae360296fd03b207a4b765f19062a5b705f43db52d99cae3eba96bc9df235627728e0c7cb0eae470280ac43f0876405486d500f804e403a8b2ca5f14c2459426d87b6a5ab2844507848702021eda76fc7b521a2217c8664fe9a4423fa47ad4dff9fb641bc0ca8dff1dbe1eda969cbe31c4a2f847e252d18e3a3d9a967cb290ad22c9a966c7b5099e4342681c2171fb134066808d03095d4b2e40690b4a5931dfc8f8871b210939263db84cf1c914b1e9569278a58b061c0be87af1c221eda84ac5a90f85388e14387ca99bb428466e8f289b2339f485151ad9d8e1ebc8da91a10c1a4282922c0291e99459e3ab8e769baf1c3c77d529fa53e375a951d2a322ce49128a0d167254645028d7d2a322ce46ba950d2a1253e46b26e1d2a125464a7c8b38dc2a07b4a8c81e4fcba5424a7c7e54eb9a5424a7c75c4fc3a53e4a847e14e1fa5424a7c70f4e1b9c36364281cce1b2071419694f9064a2174a7c8854f75a53e3dd27ccd29f1f3136fe94f8dbe9c1f4a7c7074e1da5423872814d29f205136f66de8e22a25b4a7c8965061a5464182704d2a1253e382275bd2a1253e3ada81dd2a3207540d68b39034a0ab4a8482a5063a2ce418a7e2d1671f89441e95191069c1b4a8c7064fc9a5463f22819d29f254240ca761d29f25423b0a764d29f25423b22645d2a113a944de95089d69b9b37344f84ca3885e1eca74fc7ad0b421f0401e85a30f7e06f474f8ca3226e424c6459094a10b3f6c72f90850f69337666e8d3d1b054b0e1408e570e863dca76ac7b30a2a133c76a52c1843e3be295fc71505021f2295ec7c30d4a3772737ce6f006a1ec28fdc7c30d9e47ea95dcfd3095d4ae67308d830ec239da72ece5d0f694ade737802721554ad67ed8f0721a23a9c69b8fdea567151485a52b18f5e3f7c87152af8b421f0a956c48308fa1f3a955c7b721da216c87752a9a3521eb2953cf671b061cc475e52a5a0ae) (ReplayFast.packedGroup 6 0x435290fc1972169404e0558f42a77b0b447fc87c904364ad43d993bd26921ed29decfd301563fe43e485a30f7e1ec478092b50f66193c32293bd1d02404c21790a7216647d48c6871b243e3e0c6bd8fef0efe063495d53bd9ff23a0c9a24f019ff21f2410d82d1256a1ecc05587c30b4616a42d087c11e024ef48de87b0a77b1efc3e4826b00664ef477f828703761ed428b8ca4a37b1f2410d82d10a2a4d243da4ff9a56a1c4c3d952b5a56a08643df85a30f8545f62ce87bea56b1f0c36792b50f921914328864f0c9645f47fc91bd0b4616a42d087c125261ec435281650156458493b851b21ae1c4439893551bd21c4438787b70312061c962877f0f5e1d6c8d84de9a6aa1edc7ed8507216a37a49628fd30f5e4ac46c1835f1c99458632286510c9e192c8be8ff9237a4ad42d185a90b421f0494987b10f7e1f240b280ab0f6a458429193b31e8637a43d681851fa63f8c3d751618f6a4ad43e4864b0c8a1944327917d1ff246f42d185a90b421f0494987b10e1e059405593551e861edc0c481851fa61dfc3ad9161227a392a949c0ab1e021efc0b29293210a1ed4838822d1d064552842c6cf030e1f243df816501563dfc28e87af22e21eb46f180c3258a3a049dc90d70e623ac295acff922fa059432786510c8a02ac10d92b50f86168c2d087bf0f8206149aa87b7210a091c118822f0f5e1dfc63b92c31f7e3c3c8c887b104d6378c91191710f5946463da84c71fc61eb49d981bd005214648c85085830a02ac8de8ff902ca086c3e192b51d06168c3df81870f5e421485a8fd321061d3c834926f0f6a1ec47f1851927661eb2841cff902ca02ac84290b51fa619140c291bd26aa1edc10d87c30b421f0495a864f22fa168c3df8e8303124b0c0c387af0efe420c834926f0f6a1ec47f187ad276606f40149191811a49d41c4852b0a4a3eba841c6450c9e3a0c10d93bf0efe1d6c7df87af18ee168c3df86510e261c3c8418287052e1ed48c891c722d64e9c25651918f62464472f87ad256e3782841c2ad1c8a09ac7c186e70f62392c8a350859ff2191405591bd02ca086c3e185a90b421f0495a864f22fa168c3df8e83049e45547aa92c3258a3f6c0cd82bb0f6a3dcc84287110e9e43647b390829e0308a411c824ea56b1b3c3e14dc99fa609ac6e451bd8f96193c322818902fa1edc9758c76a34f1edc91091a72379470e9e387c2a2cf1f2c2a091669ff3190432786510c8a0b5416b82d1049a1f0c3e48ff902fa1eda7fccff9030e1eba7fcc7cb0eae168c3df8c770e224d840c386f51ff2470c7b2517d8ca219148e44ce18f4e197a988c7b50e62345c688851d262142160be81850f6e061c3d781ad03121c3c3da877f0eb61d243a187110e9e4b140d58fdb02ce42148d58ce11fbe46c46c18d6f09c245f495a8f7099c31ec43d787b519c204949ad80c30f5a0cbc255852b1cea3ebc6ba8f67072e022c0438e6f1e021f0a670d2990f7e168c3e1517ba2f633846c153c98f62436c3e1826b278f168c3df4f319cae3a043a290ac996f32dc79853c59ac2210c8a34d61895a12a46b08e74a6133f4c24d848f093a4c229b8c15326e14f0e35186a50f7e00cc3d853c1965e40bc5a58b5ea77f3a043a490e89da7179c769519d833646728facdd9074e47d2652c081194a020a9dec7c9043a40c29ddc61507e2426a640c0931901462e3db8abd25e2462a9cec7af0c224e72953c19b254e1ed29d8c7b71cea4ec493e53b99b9e0cbc89cd13925094ede2d086549afb35f46bd90d49dcb39bc01393ab0f5a10ec77253b59afe43ca9d9c21920f54ec66a490f2a377009c78a91baa75f1ec40169374a75b086c8074f93804e02029c8d3911f254eae1b980270f59480e0398d3524061ed29d4d3270f7d4e9e85090a31bb214bc85b881b0f6d4e961079098a74714bc93c53a1903642da9cfc56521853bae2188eeaa73b0cdc85052a9a5521efa8c4c1691c8d40c63e4826b1e2d31e63e58c79206246229cdc0a9049d43963e58e7710de43929ccc60925614e4e3d49392a72f4e3c3e55395870a0e0c77853938c263d629c8cda323554e3e93e86e11ef54e3616987b8a71739f48505389a1be49ee93d87b4a6ef2d0492b8b3ea70f4e1c9bb87130f921ee416982cf0f861f2c42887a902fa1edc7818c76a70f1ebc0c387b8a70b40249c1cd631ebd4e061458207215d4dfe30087550efd4df63db8d510eb649f29bbd3770f5e061c3dc53798f861ea472a5377a6ee05f43dc4e8f8b32423295fc7b124963c7a9bbd3770f821c4c3e484fb09de13dc95f8123024e04a474787b9030a1c6c9bc937d1d0243a410e87bf0d221f0a9bec40b0e364de49ac87c90f861b3c3d4926d09521eb46e78e250102424c10e81c90f7e168c83b85e726f735b485d53798f6e451c7508e750ee60f648774e8f9d1e1f0a95ad0f30922432a7f6c7b70eba3fb2747ce8f0e3a131c95a525f83121ee2747cfd302461edc9ac84ef0f7242d40c48fdb03361f2c83788590f3a3a9c1ed8c76a56b3f4c0919359216a1ed409381230f6e13f427d84ef09ee150c3dc8189030e061442c92b509560f6487952b58f6a1edc2a18491256a432c3ba8ea6a56b1edc242871b1cea1ee442c87b50a863f4c1ed852f1fbe1dfc95a873d0df61bfc8d58d751f5e4a64747925f1cde42329bbc4fd09f6)))) (q (q (ReplayFast.packedGroup 6 0x5c41b883610d9a4c546c1884d279e13e427687130e3638f48a3828726431ed47b3873d1f5d4c9e2b29326a54f1ee46da80a90302062c709836106e221349e786cd0f6e4c546c181711bd60dbc3d6836b1bb23f4c85a934b1fb64a9c3da84cf1ece3ebc72b873d0e723a0c27c871b267e3a14798929524fa4df473a8d870f7e3efc87993211b2e167c720922521e2426c13a8245217937ae3db86cd0f9631dc3ab84f909da1c6c7b792b31fa612a48a3858727053dbe3e5927d0e6a3dba709c7b9031606043db81871b6a1b343d88e53085e131c3df84af1b163e6c90d8e130f6a37ac3ce87a50f961f241688287042e056c99f4deb8d9a4f3c6f5821702b6183c63b87cb050e4cfa71ec7c91d063a1494a8e811c7a1efa7e2cda716964cac5af931b16b64f7c82b8e0d27d62f8c7e48be11f89437601690dc9f8b30847e24db59b6a1684426837106c21b343d4860f233a4f343bf87130f721f2c27c84ed0e364f443e48181101a062c1d18399059e1edc32f93151cfe462c787924d252614943d892bb1fae42d276ec19b0f6a350c76e50318f9205c442685e50bda0e743df90311cae3af28c5c19b0f6a360c7b3926a9dbb350476e524d8f6a1684366860f262a360c7b385d71f5e34bc32f4f13898e3c4a7dccfb9249945968b2918aa6573ee4995528fa51e3882809d01325b940ee809903aa513459494452a3a0264a8a8d7d013235d4a8694792a09b874a3c7dc90131b853f2e8b2928f1f723f2a75cd165251e3ae27e1d28f1f85387e9478e1ea0534a3c8144e15a51e38526d2cfb91b49417e7dc905ea0c3404c8304e09a2ca4a3c7044da79f72369a75bd165251e3ada883d013220d40ce94790329d8745949478ec29b533ee46d44ec9a51e45947644fcfa2ca3f3a81cd03922ca38127d3d16520723e9a9f7d16514d14fb67dc8b1ea7d7404c5c74dcd9b9a28826decdbd13d94fa66e68a22a7cf459453653e5a2ca29c29f1cfb916414f867dc8b22a7bf404c5c853dda0262e4a9edcdbd13d54f666108c78a7af2ca42b88b26a3232d245978b6523214f5605c80c91b094676307919ca4134b3c904519d9f7e1b343bf5295a52a40428afc96322be46727a4cc211b6d32966a08ca49ac73d7c6b19008a7073f4c9c18f789ac7358c7a453d38182436a9e8c6591e7635046c153cf85ae1c4c3e453cd9cc248ec1d1865ea79717942f68fd90f7d3ece7d987b0a4771e8c91d52b78f96150439c90e49feb014c7fa53c1888210b46c35141a0262ce459a8b4f16c6413c6c992dd22822e449bb93c09e6b1b2c79a53a797be425c98e51c7925e200c4985083965e46465a2931da0264c72700ce010f65482e6ba920aa54b44cc952531d96c24c72961d1470eb6392a8aac7af066e432a842c6cf0f524c1289bcea1109212ba6e8cdd10f6949566de8dcd2072404c7dc91651c0a288481b8a71151641046d4910113ee27b45018a1d1b4229b4543904b207e36bc5918b37169a41443d88e1d13fe28647138a69150641348168dad16422ccc5a48b65209e4b745c8902f16c22d145978b1f1b56416c7e6912f15263f3c79590552219386e73a856b255940e66e690391c364bc43db4e1b9b9a40e470d9183144d37366de8dcd13d649543da91371edb3cac4fa52559b7a37344f5913721a33e1c4fb5165a2ca43443d94fb99f721efc92a8f6d0f8140e65109038a27b437473d92249c9b1d342f390109b7b36f4947c9a726b22692926d0130f66459453c8a191c5629b45438e87205a36b45909141163e36ac82d910d1f9a38a49264f6d9eda4a3c3d64db39b363f7a65fcc4f212e32fc7e48db29bd3486c78f534f8f6e15049a751618d8a46f2949c7b50efe46f43ae8d831cbe34bc8664ca59a5e360a8dec75b0efd4ec63da8d4f1aa6112c9d88e649fd71ecc2148feaa5931edc2678fdf1d4d47d6705800f1bb547de5e88e7f17a540360548231262546761e687b6a43f289c8c18a18a4af2ce45a68b4f167e495c59952fd9c1a3f245f192fc9cd33f4c73450f79af6361a8cfc75d0eaa467a729c7b10d52131c2178e529c7b1f0c2cf8e778d9a402271cce390f954bde2aa92f6a38731e43e14cfd99fa33d425750e79eb21efa9dec4a919e212b2809cb8d212a2e2a95ad2b5202605cc76b87b2a027404c9de92b50f66190432786510c8a02ac74187130f920b5c10d90e724de470a873ce830e261f249df933f1cae439c27984f509d21ec428a851f0f6a39dc85a8fd3267e395c73b90b510323a0c38987c9277e1c7438d87cb1c7a1b3c3e14e3d8f861b8471e8efa9cef3f6c8378e769c7b451c6778e3d1bfe1edc84e8183030239bc981877f0f5e49848718081026a3efc3d6806323b243da873cf6521ce1dcc9718fd31ee1404e9de92b50f66190432780ab1d061c4c38d87c9268a0b5c10d93bf267e395c809921f0f961ecc3e185a30f7e09ac3d8919d0df23bec80691f723ea3f7467c519da1ce3f6c85a521f8f661c4c3e4871b0f963f4c6e487b10f864de47b891f7201a3f743df8efb23ea33e68598cf91f45404e99f8e570ee63d9437a87c29e03131c2544ff984d6470a9dec7c305a24ef47fc85a30f7e3a0c93753bd8f864ef43d88f011ff21f2410d82d1256a1ecc32786450156404c3da871b267e395c90f87b7099e42d47ed919d1c4649748c692c91f3a) (q (ReplayFast.packedGroup 6 0x2a2c81c8a951d9641246d487cb212e08541058e2120ca385482a8fc11c564f9c5438e87208a36bc9f0910303021edc55e92f11f7246dc6c08d951b064b3c92a818b144d48ae63b81810f6d445e88b854aa2cf4b943dc82cf0f964dfc0da8d230f8637646f687b124461efc3dc82d70b460b3c3e591671cc248ac6c18775256e06043db51678f6205dc6ec83670f5a4a9c013829b01163b6c86d81410192459a78bc15d233201b48e653a79f82389c9f78a831f9a411c9448dad274d462e1f4918aa2cf1ed43d88cd519b63b7c38d93909c83063c3dc518b86ca0de41f793219cc249a27d5cfb50f594c2624f9308991724bc49891e719163eaa744d2491b2a47da818cfcf20b938669478e171c3225f47cdd24f20c94dae0bb92a726d602029d8d02f27bd3a5670a9054a44705dc9114e4982c247aa953c1771f2537b66f687130f914d860168de09bdb1f0c6f693610f723f6c1b787ad254e1f0401e836b06e20d846ec818f104606b43db86cf1c921f2c3ab8c7709da1c6c30a8ea71ede3a5484d4e498f861ee40c586cf26c2208c3db81a9035e37b47ed884d06e2066c3da84cf1c92131c21793b1095e1c6c7cd8dd11b0e395c6b58f831d0939266ec836106e20dac42692a70f820dbc3d6803d26c21ee46f681af031e208c0d481ad0f861b3c72487b703361ed42678fdb0f6240c43008e8926421dd438d927ca063066c3da884d06e20d843bf8713233e40c48c58f670cbe3af47fc8e571d0939263db819b0f6a133c7ed8231213639246c18f6726423af472b87b70e364cfc73a8e4121e537b63d487c29d47071475153618e261ee40c787b906e20d849b08ded059e3c0c3e187cb0f5239849bf8d830e72459c0c087b69bdb1ee440687c30d9e37b49b087b906de1eb495387c1007a0dac6ec8f170f6210bc26392bb26261edc0c584af1b161c6c7cd8de8a5771854367871b0f62131c217818103161edc8a391610d263c7a78bc7c31bda4d843dc836f0f5a4a9c3e0803d06d6376478b931321361edc0c584cf25763f4c89c934f1ed23a0c047809325221efa89ccfd31bb20dac1b787ad254e1f0401e818b26261edc36787cb1da23f4c0b886cf0f821eb46ec84f90e363a148a38283270642542d187bf037a44e465b93d4a57705c49654f178f7205c43e186cf1bda21341b883610c2a1dfc78b84f909da1c6c3e592cb1fa6041c95d8dc91c0a06043db91470a4a1d746da4f1798ee06043db4ded8f521f0a9b0c7b926c237b41678f030f861f2c3d48f17101a4a5c3e14ded9bda1ec43dc836f0f5a4a9c3e0803d06d637643e18e530f7e446440686cf0f523c5c263842f26261edc0c58d8b095e1c6c8fd86931ce944663da815b0f960a1c74192949bdb4d843dc8ded059e3c0c3e187cb0f523c5c406929786e20d843d487cb26fe360c2eb8e6106de1eb495387c1007a0dac6ec931321361edc0c5875718ee1c7c27c84ed0e36485487784af0956331494b84c9038a426487d8211067a1efc88c85a31bce195c1d09341211e1bdc6998f64a42b1f2c23f92151ce93c5e30a8c7703021eda6f6c7b90f6a056c96591df0f861ea46e481071fa60dc41b081810f6e37b43ab8e6109f24f3c38d8e851b16395c77d8f649bdb1ed470287ca9da33fe4709500d8f7e07141088efea6c30dbc3d692a70f8200f411893611e221efc8068e530f8540361b787ad254e1f0401e823126c23c443df8dd906d61ee480687b705ae062c05487b502b63b443e190b51ed21f2c6f68f169ed31b3c3ce8f2f09f21c6c6c58efaa6c30dbc3d692a70f8200f46ec836b0f7240343db82310152426c16b818b0f6a056c42693611ed21ec421790b51fa64aec6c58f9b1f8e1efc10b81bd03d24e6c65b8ca90f863ecc90d87a9250e00bc7bc8caf1dfe3a7c9004f6986de1eb495387c1007a37641b587b9201a1edc16b818b01521ed40ad8ed1216a3da43e58ded1e2d3da63e193610f3a1c7c27c871b1a06362c77d8f689da33f4c85a53d9a7b21f0a6f6c7b5050e057c3d680e301ce03946f68ed11be6424c6418c91038a3d5465c922499572db43e08cab23da468c9fb5403a08e4fc2997ca1101f2283a78bc15f050e0b3478b932f215950060e39092a54f4a9c3e152f5a28244b497a93eca26f39d489b53a7a7c636ac59993ed16922cbc5b293a6a3831f2c3cf91c0a5a738347e492d2a74f2d149d353ff9b564fb49fecb3527e94fee7e68a8327f34fbc7138e29144e460c88653f7a28236da97acdab1c2e459494792f4a7eb369c5a5932b23af2d948eb51f5a3ea1eb28a8c7b522a2360a8ebcd932639457e4b08e2122be475a966d05727d535ce7d78d7325994c963aa9324a7e740b49f8cdad27c54a4e3df8b3f1f6e4a4a702c7130f920a1c0af8e84a5bb1f240bb930c9c43258c6ea8960a5272d24841524d9c4e4fba7a5c7b102be3d2a9e6d0651c29390e5088e43141d3c5e143815f1e2d38f66d593ec9b1b0c546c6519da2be25826f5d10d1f9d4f3e0ad82871d094a9e95391750f71384e74090089f671ec47d9842f0d3a1a4c8a352a78f524a9a681cd030f9136d69908d82a54f4a9c38987c8a54f4a9c3dc8db5015206040c58e1306c20dc442693cf0d9a1edc98a8d8302e237ac8ce84f909da1c4c38d8e3d095212bc8a38e57050e1494994877f1ade35a42c3870ca33b) (ReplayFast.packedGroup 6 0x3b6c10e90af014e2bd44fb90970f6a2a54795813f27b6061c0468a0314f2060405093e920721edc55e897d206e4bc43ab8ecd27ca28747e88da9151636843e08b6d1d964f9c81f8a871b5e3a1c9f0902d22064fc49c04edf89de03149c88edea63b1ee498e81810f6d4c763dc80a7247e4a743e482d705a61f0c9e2897d1dae0b3c3e585a30bca4c74864871b0e3a3a0c8ae8af5098e27dc26484c11fa6425c71a8c3f189a4f645ef8f031042289c8b392f10eae31dc6e68fd10c2a40dc3e08b6d27ca3e9c0c3818114f23f8455e8a8b0f6a2a547668ecb1e5636a481f93db1b5e280c9f08a1d1b424f9c5438e87205a36b49f18b3920864e0496f803d00b2009c84d8e7b1b4648b423f84d71f4643bc1d683c91cc2195a73dce7b227a48947a552df967e289c9788dcd206e4f947d38abd1d9a36a45458ecb207e36bc9f093db140628746d093e7150e3a1c8168dad27c62ce4821925720a21eb46d28fb716662d245b292df2526404c9f693df1b5640bc8b28b5f13fe2d5c5aa89e7251e385c7079207204e380c91682db0b021f3a9c0cf2b13ee1f241359381043a00cc76d90af027e023404f8f0912c246dc97a4fe18a2e3f82864c7b9030e1eca9e2c5e508164e4a8aec7b9253a1f247818ed70f860b3c3e582d322ba354c6a586e123f63d7c6b2908303021eda8aec7b9253a1f247818ed7059e1f2c169915d278a06043db53c58e361f0c3ab93c51ac239d48a393051fa210bc728842b0db6432482b91fb1ebe332487e85a721f6447c35950838f961d5c90e8c76a2bb1ee40c387b299572ce45a69051234636dc59a8cab169236145b2915d21054a763dc8713030e1eca6d2c327090612aa713cdcd206e4f945458ecb207e36bc9f0912d1c2e4a3c6de8a03143a36849f38a871d0e40b46d693e316722d348328e151c3a27fc50c8e2727de2a0c7e6905b1b564fb459a8b4916ca4b7c81c8ecd1b4a440c8289207253a4a926ddce9522193dd67ba8dbb1f314c7631684070cad49fe3c4927e9baf375c9f0523f8f72061c3dc923f0f6205bc98e8fd31d06029c76b8e350f6629e46f487c9187e0b4c16b82cf1e0631345ef87cb0f861c6c9ec84c109922bd491587750c2625f40c087c30f961f243d887b7195e0874019826b215e020c76d813f0f6a1504267938e995f1edc84b87c30f7e168c6578541099e43549be847f245932be4fb87b11292289c3da8a9524863cac9044de98e261eca91fd31d098e1f0a98ec7b9030e4c743dc80a71dae1ecc389871b0f920b3c78187cb247e10ec21587ad20ae01646f4523f8f663c0c25787b9247e1c4c3e487c3059e1f2c781871b1dae060491587b70eea39d423f86e123f63d7c6b2921ca63b1ee40c387b10f661c4c38d87b91dae1f2416787cb0f6610bc78191ff03021eda91fc18f0f71449689287229b27436c94c8269272141468288d93247e2d8a95dc7c116da4aea8a2d14526394a1e6bf8d869f67479c6c18ca9925e0e5c498539b8f86168c34d9008a3ff12bc3e18d8b090a47fa97eca192499415e3e18efb1e5d4c6e6d3932b16962d845ad931b20ae4f7c9f592fc9f8f1e2432c4d33a41236da847c6a30b463cda88cc4ad108612ba94bcdb7241f468c6cb9162a4ab49543df4ed39da6178c9074e018f6610ac7005167a2ce37b43d981870f7136d63c08f709baf40fc6d75167a2ce06043dc4cdb8ea61dfa724cc931c914eee6e793ba9daf1ea43e1517d9da608748be865ea2cf459c0c587b8a06338546d5905527da443459a9030a2cf459c3e184c70f521edc76b8dd90d9e40143e487b9014e208483587bf043a020401487ad0862336c6c584852436061c8fd871b0f6540163e186cf098e40147c78d8b1bad4b7e8278e33247e2d7a952d3dd1f9638245a38b6126364a949ef93eb25bd4a0e0149282a7ab02043ff80889daf1f2c3dc82cf1dae061c3d953b78c1e4eda724c20b1c91459e8b387b3030e1ee28afd28122bd4a462eb916c9a1334242a44f698bca3d628a0c7c116da489c8a0513993be4e444ee4de9a4461efa8d7cb6d20a2468c6db87c1249246ba989ce17251d49562d190771ada485685d883f21194aee8db91409b3349246cc91f699b712b417984ae99af335c66d90f2a3531f0436c91a8a06340c49fa52098f7e2af49ed8a0327d21edc9788a1d1c5a4f945458ecb207e36bc9f0910b1c2e4a3c4f389ff143238ac9f38a871d0e40b46d693e324ae40e47668da9167e440c8b28dab27da2cd49fa8b4920a62d9482e8d931f9e443482a8e1520ca258c4b083cb078e4a4a894d12906fd46be65591af1b09459e3e187a922cd4f369e69054a06340c4829531da63a48246c14c8b925e24c403a8c8aa2cf459c0c787b8a7a71ec401393d2a2cf459c05387b8a317442c70b928f13ce27fc50c8fc1142241542978e1512c641926e5c6011b95459e8b387130f91459e27a9166a5cb15948465167a2ce1ee49728ded12921ed4921910b05ae0b3c3e58dd90f62488c3df918b12fa385c947909717be1c4c61f8e35189a30843e18c7909fa29e438d8d2309f22cfc0bb937f15ea48ac30787750f822db40c087b7157a062c51392bb25e23e4c3d683671cc2360c967921524aa12ac70a82eb204e36fa95dca7913ee1ec43da8f2b27b6280c9f49243221625f470b928f13ce27fc50f8e2d27ca))) (q (q (ReplayFast.packedGroup 6 0x2cba71acc2127b2483c3c58e3499231ebc308859d066e3fca6f9cf3b2561448e3069122a4031ebc871860d1c95333e3b08ea69cef1f0c2d08e76a247176c7ac4f998f063dc27f2c7b719ce4ac43048d8299cf1edc6738fe51fbe3e6288dc027018203da912c33720f93a4e3d487c29c971ebc6c1860325613e7e7cf87c8a79b44b498993dd143a36844f389ff143249345448e87209a2a4c5428fcf24864f32818cabd225a4c4c9ee913d143a368454689e713fe28649268a89209640fc6d78fa7208236a4541904d205a4fc459c904327de1ed454a924322ca4194818514fa29e392c89bd1371a9e3a4a894d12921fd33763e486af0f9239c48a653ffa0a641649ff50a586be42929b2c31726c936466c887aea733344c9cc4d1f9c22347c3bf509fa13e33726c8cfdf1b2144968928dfaa3b347644b04d0b9d023e0c6859008a65f059c16b90e8a4e349c418492aca6c71b4c9b15191a3224cbc9124e738f82186c73953478c364d1a6c6c5a5065a363280ac42f2029427e3d7861906da4282762c7af0c123b1285cc7bf2172427c0df8e6f1dfd3cf674f8cf11dd948663d78d151a320d7c95852d7a5ae48643da8f2b0f6135fe6bf87af24ce428c6a4852f199a1edc6fe8f3d0ed61db488d91230916333c1e750038c32400a7a0c7bf1e82485274fc6d9066e12b29c7d2690f7d471e8e39064a7df2ce49f751538f62109c2199152a46f1eb42169236995f05f43dc528d8f9209ac9464f018d9e3c02915c7cb1a9635446a987a3247137a63df85a324293e6626c90c4a27f11fc3df8e1b227e48529cdc7c30d964e6a952ce6f0756020288fce5721c943ee26c90ee9ae7357c65e92aca79b4f34886506396be44349d88fcf20c641745f190531ae640f29b1c59f26c533ce50c8e95140150063d680c92801405680a87b09ae74b3498e8b5aa0f3087483c4dbb9f9a44bc54a8fcf1f0e36ea7b3c7b5099e1c743ad875d1ece35cc679517789ae45da98dd2e922c6417c98d5109a212361287ec5a10cb1332605d80cd1b0942666969214a03f20e4857536b82ee403c3d6805d26d602043e0901f046a155484c5251a6b602fc7d14cf9885233e2845cfbf1e394bde97b908aa1631c4c74190b1267d36c67409095201142c640b90b09f2b3bec7ca4e139c264b7292bc7c1236e2db49268a891d0e41146d7910315063f34816928927e238f492b92bb166a2d8c6d8904f1f9e494297ad0371c75380e741871321d139769b78e5d1b05385e0148de0a42b48543df4ef982ee3be27d4cfa90f6d4a3e0d287caa05f00cc9ea4dab8f3a1f0a9f6c7c30f3a415a809c7c902da4c3299bd3370f9147ae0a991eaa63738bc6db5209957a38749ef8a8b1d9640fc6d790391d9a36a43db92f1143a36845438e87205a4fc459c9043221638644f389ff22ca38f459a8b4f20a22cfc9048b4912fa2d941db92929c6b36dc8158fa0a5474a8c71a53d9a7b238d28e1d1c31c6931e663c8e349f433e8471a531fa63e1eda943d3bd250d4946928931a9e973d7c9c190069c6b3b5c71a513d943a4fa296fc9e71b794dce1059372a7c7087483d4e2fa26638ba835c7c30d9e41aa811d0230f91356619b8d589b5b4a0c3e05247a48e42f281acb4116722d348288b3520693b7e8f090bca06b492481a53819f8a40aa98ecda72655459e913903a9ab312a42568d591ce9386e70d85611ce949563df869124a940d69099034a30b03448c253af8f66061c3dc537da52a42b472a87bea2a7454c3d852a38f964a8c9ec53e79d021a948745153a436454a9f2c4690e193be60128080a4ef1f2434b92769c5f38c48318be3207a44c696691311c5d44d689a8ef8a06f491c6ca8e7e9c5b46f46c353eba56a198281acd8124924aea883c1c527494a0e94187aca6632cbc5af8b4527622d6c70692cd2662441a830d0612069441e8839034a0c741848314e2f9c5e4faa9f4d3e91c5937366e69036a7bf4fa481b4dbd9b7a28129edd3db14094f766de8a029c3b4f6c5015029a052387270ace151c39415681490549c6738cc9ee4e319c624f7a716ce2d27c940de81b93e49c5738ac9f34da19b424f9a957c4c71fa637ba711ce571c4533061c28cc09b27364c3d85275a23249d273dc15f1cf54f3e16793ce9f634d647d84fe19fc21eca769c5e91da545f610d917ca11f423c3e14e4d9d0639329a8d351255d35366a6937ca5374a6c3e4523fa6b611129f0d35908214a5694a87c8a6774cec3e553bf9d064efa6fdce831bf5464650880fd141d484e3df8b412426464297eca8313fe4bf28b9c5d70bbe360a9f7cb4d24ae2d02714ce2927dd4c8e3aa93229ba3421c0978dd0a6234c448b9504fa09e4f726d7cdaf27c145765978b37169e2d248ebcb4523ad48ce91987aca53b1f0c2d19362a19343243d887b9253a10bc0c387b2a53b1ee494e87c90f8643243d884c7059e1f2c7818ed722ba1c6c8ff81810f6d45763dc81870f6543263dc929d0f923c0c76b82cf0f9643243e1915d098e3f4c410871b247e4d6c21d842b0f5a3bec9d787bf0b4643c47409308a47f43243dc929d0f920b4c38d871d1d060b5c7818ed7059e1f2c9bf87c322ba131c7e98e35187e31349ec8bdf104248fc5139167263a1efc5a0826b1cda087401990af1db64e047b3851702863b7c7f081810f6d4e063e4826b0066) (ReplayFast.packedGroup 6 0x40b49f893ef1f6638644f389ff22ca38f4a158b6520ca3a548868fcf20ba414c6d3932b16c238cc3e186cf1eee01643d68da50f7e46a402e804f166a2cfc5ef9239187e1f2489a820b1e1246dc6b88e751b0e12ac9878e2706661f2c7d08b6d24924e026b8c7bf0f6a1a446f485651ae215846ba856b1b06434c1c587cea4ab1b3c3d487c91da2451c874913524a948463e187a90f723f5491c87c91eee1edc3da93af1d061c6c9088fdb216a062c7e986cf1e7e4afc94693c7275948469d7871d0e363a0c3e194250f521ee47ea92391eee1ed43db84cf0316063c0c38fa30d9e35346e58e651cbe34043d8928d0f7e168c9d690b5242213246b48e751b0e49f498f84ab19ae117c3ba8cc51b063c349ae865e9ad335a490b90f0a4231b3c8a38d69242e1c329d6cfd32706451a99bd3c70cbd3c7e3dc8f77275e1ed43db81871fc1509691c87c9043650947e987b90f863f5491c87c91eee1ed49d786cf1d061c6c70193bf1e7e3c7c99b93790f7d3cfe3dc87b71aa2062c8a354258f723f5491c87c9275e086c701942504622bd455e8a930f861ee47ea8f3f14f202a40c58a270f6e4bc46e68a8b1d9640fc6d790391d9a36a436793af0f6a133c85a8fdb1a9a48e43e48f771fc2086c4a48e41189a30fc7408e830e361c7499f941d25ae395c13593ad04ce484461087bf167e1eb44fb85a32206387450e8da1150e3a1c81693f127de433c69e8fb31c32279c4ff91651c7a50ac9cb87a926f243c426484c125ee4dac786863d0c9a4a049199055221a3f3c82e90531b4e4cac9058b6d066612ac79c852f19be363c83f536b8f960a1451392f125ae387450e8da1150e3a1c81693f1285637345458ecb207e36bc9f790391d9a36a459f9103043602a43df85a30f5a25249b592151c4235b473a8d8709565034903833312fa2db47618e092656482a97bd27d0efe35b43219214a72f1edc3ce8757057a4e5a905c231043602a43e58fa10342067c15d8285241e40ac1278db703d640ec91391b71e123be269ec7b70eba3a9c69e87a90efd433e3df87c904364cfc72b871d0e363a0c3da87b7099e376427a8367010e020481190cf1f5e4dbc737806f1b0636743ae8d8124164bdc9d254258f6a48e43e487c30f723f5405493af0f6e3ddc79f8fe1099e42d47ed8d4d0436509474087c10d9e1ee405493af0c1e1c6ca0e826b275a4aa2a12d3af0f723f547014fe19bda3f8291cc713275d3dde9d7842f1eed50be3b190ee9eef1ed43e18f77285e3b5c864849f094e1ee491c8f5ea85f1f0c3d4942e9afb1ed43db84cf1afa485c728542fa85e3ddc3e187b1275e1ed43db87b91faa50940c587c90d9e10ec3d68f6720f2009c3df91db27061a4485a90f109e6485a8edc7c30f7250943e491db042a4ebc21d87ad00b210f43678fd50f6e133c73a8e510eb635348778fdb190242d40c78fd322c24eec6b14f678f6250bc9d787b90f863f540c5843b0f5a10f436794251eee4d6c3da87b7099e145c7418f671d02327ca188e751ca21d6c6a690ef1fb642d40c78fd322c2358c3078dcf0f8201640138f9b1baa4eeaa18c7c30d9e1ee47ea93831ad242d27b3c7b50a2e10f43e186cf0f723f543db84cf1ef243c485a8fdb242e3d9c6a691c4a85f029c3dc4d4f9a9e355496b542d9a96354496b542b966a32e29bac7b102e24dd27bbc7b91eee1f0c2d187bf284a4ebc3e4842f0f6209ac7418d649c931e7463b530f8f6e15049874dfd8b461efa7f2cfe50f5d339e1b28ce69b1b13246c6519d9a2646728edc0a7275e10bc3d8816f23b53c863db8f211bf946be9f791aea27f121489f537d9fa64df2a05c03b2815339e68a8ce6a29b45343e44e359c6a1f0aa09c7a5282536362048d8ca65f4cbc3e44f9b9f361eb29e5c5e9279539ee73d87b0a54b4d649524c9999323922727ce071c9d38668858e18a33b345c8ce52399dae4ebc3db84cf284a1f2416787cb0a824c3c3ab86db19e21c6c91c4f7783164322735ce811cd605bc0b98f769acb1f2410e900a9ad335a46b28f06a42f35bc90b50d1a7ba434496f54298156405a703c1630f71323e3d8929921b6323c7034e8f9d1e1efa7c4cf891ea9509e9ad90daa84b1c4c9d753c1865e4f042545423a5aa36da831d10b2626279c4ff8a191f82283c74a817912c2419296ad2d523da418aa10d359226a0ebc040519da33a464c3d7541f898e3bb2a0ec7b1098e10bc78f4fd582e605947ea541b9fb6065c7f64ded86d637b2a0cc7af0c264cca6f6cded0f5d32fe36086c91b0d38de6db902b1c6e32fc7d04cf39d0e413454a8a831f0e33cc9265417a82e3ba283cc05920f1505e2ef923aa82b4a5480887bf0bce4e4a97ece1525fa36eaa09c40b0bd24edaa08c7b1213a2114859540f885e4d6c3d984310f5a018438a90b6a81b0cbc9e084aaa2ef1ecc1b59176a5a744cc718913125a54ed69da8ea6a817373c0208d910f8150261b987b299b746fc66d8d86a1733ce485c53278f7e0bc499393c0a3b7403c8ed538b8f5e0cdc9c554079d0642da8ecd1d912c54e863d991c902d2030c9d054058baa177492953f79d623524785519392c6464c4b04f41a3ae36da738ce711e813e6e0e280632125460e885931313ce27fc50c8fc123063a547cd87b6a3af2cdc5978b4d23ad4d2610d82cd269132e65a58b4926ee)) (q (ReplayFast.packedGroup 6 0x37c457a8abd14f6289c97892df143a36845438a19249a2a0c826902d27e23734545904b207e36bc9f79039208236a459c90432516421c8c481b505a21f0c980919b0f7e00cc9dc919924ce3ac48518137194a0e5c29790d324f2364a945c7b30f6e4ebc8ea8af50f72289c3d78e0714f63d1c293853f0a7a428c7858dcf065a50049dc83290f5a1efc59f80271f6e022c7cd8b33026e4a2c5a48a93236e459471e8b2f168a40eca0982cf211e30f471a54139baa4a726cdc7130f6606243dc525f8f721c4c3d981890e264ebc3d7861b0f6621c43e186cd1f2e32bc0c292c50f6e0cdc8518eb10a5e3a7c92f80ab0baa4eda8cbc7af0066009c3df87ad0bb2465a92fc7b90e264ebc3d783bb0e223f7c1df83c1076e493c366861b1fa625ec3d98e0714f61c3c438817d24be06146268f9718ee46f45138fbf0a5e149c29687cb1f424b5c97883370982132426384ab1b362bd44fb935b2532504c4a480331cd639b486d8c21187a09a4815920f1b6e46e47a180d103362f7c8fb85a1234a40c48788ce10286408473f90bea3733f4c94c87b50e62364c93d90d30e960e5c698839301161f3c8dc85950cbd366e38993af0f5e1ecc7038fd3030a0cdc43886cd24be3e5c962861b0e1e1c4474184c11b3614bc293852d077612ac9ad8e712827504c7a187b50a3a45426cdc7130f66131c9d787af066e21c430d86cd24be46f4962817d1fa6381c38787111d0645548518dd91096366c8da8d830f5a365466a80c3004e42dc9578cb1222a022c650901d18ea1ed49188df49b371c4c9d787af0c361ecc0c291550f7e1a8c2cf833710e21b3492f91bd0e1e17646cd87ad242a4c9c2b28f629b37366c38987b301861b349d787af0c363f4c703870f10e23a0c0be925f237a0cdc26391552146376442590b7004e4abc658808b222a407463a8c830f6a37d41cb9231a356046408d8dc12222037c63d80769ce31efc351859f1fa64ebc3d787b31c0e3f7c2ec936d1ce21eb403090b70116497c8438f97237a149c26392af203a1ed43988397246139c67ef87bf0aa239c41859340a373019c0298fd305a23d0c9aa90b50f6a1edc92f8fdb1fbe46f47cb87310a5a131c8dc51158e263a0c85b8c8d255d38b671592f1143132fe65f8e2c9e8330843e18d5325d2458c7a04e7187760f047388fdea7c31a3c3e15213a4263602674c7c904be3592658d0db196237baa00d3af0f5e1ecc6e7832f0f5a01840139400a4131edc26785411d4d37c64ff8a0113ee3e1c74a4f199e32133c6f8509b8952356c7504dd59fa642d28afc15b25293b0676087b499a3109c6c553ff9b9a44b498990651c2a36f450e8da1151a387c5008a19249a2a24825903f1b5e3e9c8208da9221a3f3c542904d205a4fc459c904327de4bf49ff91eb9c3e44347e7905d1d723e1c54a508b8f861e947cb8f830e1e422a64bcc971936014c8f55255895e12a429283ed0efd408e3d49300a01f1f2486b870f0e5e4c7a6d3c1571e2943de7e9938321ee3d7a9b1d3630f8538666fe86549f53136c7d44ddf8b361c346878658a41b483485987bf1d0200bc6ef4e419bb237b478b4dfd843a37f27a5cfd31e953a467488dfc9eef35ec3bf52398336065c9085425987a4f6269cc6551a72195a78fd3871f4548463dc921103164322908c7b9014e1ee40c38a7924214eb67e9939b2759484657a8abd15261ee43e18fd5275e1ed490885150f62062c51387b725e237345458ecb207e36bc7d38ecd1b521b3c4fb8f1f129250943d48bdf24721f247bb84cf1d061c6c38e84f5251a1efc59f85a322064eb485a8e4125c631346e58d4d1f664b5c70c8e1d13ce28744ff8da122ca2a1c71e8e87205a4fc46d3900f226a408c76884a9095e451c92a90ad198e1a443d68e570e1a009c7f78d6d0116434c8468395072233448405023a4721f2478f93af0f6a1edc2678f770f8650945ef92110a2a1ec457a8abd15261ee47ea818b144e4bc46e68a8b1d9640fc6d784f51f4e3b346d48e83251a2cfc88187a90e361b3c3df85a3275a42d49718e41189a27dc6a692d712921c746e58fb31c32279c4ff91651c7a387450e8da1150e3a1c81693f11b4e403c10a9135204650ac61f915f095611fc73a916325d2308491687cb1f423a247a0902aa2bf1f0c26084c912921ed49d7871d1f661edc8af906515ea2af454992f11b9a2a2c765903f1b5e1c6c2678d4d25ae387450e8da1150e3a1c81693f127de38644f389ff22ca38f4a158b65166a2cfc3df87a917be48e461f8dcf09224c3c86a90f30f963e843ba8cc507c63754744902b1eb225f484d920919d24f8474a8fb70826443459791151f9e2d141e8905d16c236548298e3323e636045b58ca716aa3f12807d3af0e361ee47ea8c3f0f92380c99f80870102403c77c8267272e321c0188c210f5a1f2c7d0819f0576483c8158bd11b6e3dac8a04da7a75e1c6c3da87b7099e1ee43e18fd5242214543d8818b1eee50943d486cf24723c7c741928d0f7e168c9d692e31a9a4b5c38e8e411b963ecc62690b5144e27dc4a48bdf187e1f2457a8a9300b2028404f804f00ba1eb44be896124aa13242608da71c064cfc133939718421f2c7d09249241e34cc8154da795ea2af45498a270f6e4bc46e68a8b1d9640fc6d793af0f6a133c6a692d71c3a28746d08a871d0e) (ReplayFast.packedGroup 6 0x331e9d7921d0f52184c74182d725ba3fe47f6871b0e3a05c410d90111cae340c3da93bf01561edc7ef8fe52592360c75790f3276a1034202864d0ee6331c90890f119fe46cc8698cc1071e1f3c9818d0d1d1d355690e8abd20b638f4a1590391d9a36a488187b71e82475c65f92cf1aaa46c2678c21b01563a0c16b810702e233c43a792e3269640440c28e570f661c748e04cf181560b5c0838171216a086c3db82d70f8605c47ed819b20de33c48ac81850f6545663e5871b267e135c8ac4cf183361f0c0c287b30e3a1c6c6784fe99fd206143d94fe98f6e3a0c16b810702e21c4c38e8fe91ede1ed42678517200602ac10d90b520223f6c96c5003a43a4ebc801838725613dbe0558f6f05ae1c6c38e87c30f6e041c0b890b5269606147ed906f0f9633c426b9159043642c27b7c7130f6e3a0c16b810702e23dbc7df906f0eae42d43e58f0f049241a27b7c2d702e2041c7b780ab21693dbe2748fe90e361c743e18fdb03363f943e5879d1edd3fa6205921c99e348743e5879d20de3f6c3db90d51d4e3e8c6788fe91fbe3bec6978f04a3934d6485a51c1a43a1edc3e591c10eae47229cfc5e51cc60eca785d1350bc64042930d3af24c1504e6fe8de0a44b48743e086d3244932266468c891bdd4f3e9e7921ca533454c8534e358a4e14b47d74fbb82ca1ee27f8d3af1fe24872a0ad415243936b690e8dcf066e36b2714ce2925e244329fbc10f216d4a165b6858916d54fae90e861327d64c027f2d3af0f6e4ac43ba8fe4a32f3a048e58f829e971d3487452eda43a05bc10d94289b3713b475353a1a26a3a0c72b87412021472668c8ce69b6748749d786110b423fca7fad3af243a37647fa8db32195420e90e8d191a363afa9e7c7a31cb13cc638d87b29eb74ebc4bd521da75e1eba86ccf4721b1386e01480849abb357470d4fff9ffe1f0a6c5c42b1b1548e66ec8ded010d4b2e7f087b2a7cb119c9f24fa59f4a1eca8acc79d22b1484695a821b05ae4efc80450c99ca212ba651d3af0f5e05fc0be8ca31dd94ebe3dc93af031643229d7c7b9275e0604908521f9b42487c71553af8f724ebc38987c902b61c6c74192eb031e06043db87c325963f6c91c906f0f961e74724921d1df63c147ad8f310c6e3cda90ec7b9275e354c26b8dfea0af362c82b52cb8f7206043db818b101a4ebc38987c902b61c6c9758dd5259648746c593ed0f964de49e7521da5961ee49d787130f92056c4068dd50e363a0c975842b085e4fb43d887cb26f23e7a965c7b903164ebc38987c902b620346ea92cb0f8606043db818f0e363a0c97587bf252a395c14387cb0f3a48742158efb21063d7a90ec7c3275e4bac3e58e490f3a1d5c38d914727061b8490e4db99b721f0a92fcff921e1455e3db915708fe12ac1f090eca45f1edc7b18e75245e361a8c4d1ab1cbe44ea9e4d2eb2792462492f87c10e264ebc3d787b31c0e1c3c38888711d06184c97791c90f5a030c9d090b71b361edc84387c325da3f4c3dc929d256a1efc9dc8f4aa5db372c9d792191b064bbc3d680270f66030c2f487af25da373c9dc90930f7e07242d186a322a342ec6968660a5db4ebc3d78c770f9648646e593050f66381c85090a30752149c3dc92ed22a14f268c4925f0f821c4c9d787af0f66381c38888711d06184c2f492ef2392195498087ad0186009c9d08d9b0f6e4c1490c8ca50f86466c3df93b92142428c1d4852f095a49e47e986fd2792435a8c4d25f0f821c4c9d787af0f661c444388d9b0f7205f43db861323924bac98291d52312465c8d285e323ca428c3df8dcf2509462638987b3275e1ebc30991c91d06381c3dc817d231202ac0db81b325d61edc6cd8871260a475485b908718ee1f2c7df8e11035a1c3c8b0925f0f821c4498093f71f761f0c8cd87bf00664ee493390a31cfe14bc71d84ad02664aba7ddc7b70f6a3eec71a91ab1cbe4a643df919b0f853eee3d7872f1f761cc46528e75281a090411f8eb11b2a1eb46c08dcf004e3e6a71ac7af21a6149c85193b90f7e466c3e153f78f5e4c047338dc6a3134bac38993af0f5e1ecc30991c923121ee40be87b710e2366c8b0925f0f82381c741930518ee47543e590b727ee38d43da819b0262504c3df80332772428c29787c3255e12b2a09c7b928260b448cd87c2a7ef1ebc04591991cde009c3df87ad065e4fdc78590a10a5e12aca0682f50d2a4e7a71ace3510e2366c38993af0f5e184c3d987b902fa1edc63b87cb260a475470891c92312458470387110f864a2c3df9413253a168c35181ab20da067c33091a1222a022a8d0c7af1cde009c84687ad1a5a0cbc8d051159d061c4c85b8c83098e1c3c88a92af196237d48d58c7501be370408c528b90e21c4c387925f0f822db46cd8c4d0f661ee40be93af0f5e184c8e493050f6e31dc3e58e831c0e475485b897b249e44b4989916125ae279c4a487111c223ecc8328df115ea2af453d8a2725e24b7c50e8da1150e28649268a83209a40b49f88dcd1516412c81f8daf27de40e48208da91672410c9459087231200cc7bf93b923324c049338eb1214604dc65283970a5e434c25691ab255d38d643887130e1e497c3e08b6d1b3631343d987b902fa4ebc3d7861323924c143db8c770f963a0c70391d5216e25ec927912d2626458496b89e712921c447088fb320ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4f069e0921ca83f507c90e4e718c2648728ecd1d9243945de8bb921c9fef3fdc90e509fa75e427aa06d40d243933ce7ad8cf2a837506c90e538ba75e4e2aa02d3af2809418e7ad9062a85350a490e4ee59dca4872739ce7324394296852921ca4334ebc90c4d8d9b1a4872891d12324393cf679e921c9d3f3a7c90e5201a75e48029a3d3472439339e673921c9a3f347c90e4d91a75e3642762d3af1d8937ce9d78df29aff4ebc6bf53cd9eb64f32725d3af1c9540c67ad9030a327464c90e4c91a75e32426ddcf5b1b7535666ac921c9d2b3d6c74a4e159eb63852989cf5b26254f169e2921ca3173d6c8c55085a10a4872982d30524393846708921ca5934b2490e5155a75e45529dcd3b924394e769d7939ca34f469c90e53aba7564872999d3af26654e569ca921ca6d34da490e4cbba75e32ea99ad3af26693fb67f6921ca7274e4c90e4e9b9d364872980d30124394bbe9d792eea3734c1490e52ffa5fe4872929d3af24a546b69d791ac9dab3b5490e52b1a75e4ac28d8d1b12439371e9d78dc6a1434ebc850529fa53e4872927d24f2439499e9d79266a4db49b490e4fe39fc648728ead3af23a939b6309921ca3cb4ebc8f25171a75e45c28bcd179243945ae8b5921ca34b469490e4dc39eb6370a7e5cf5b1f953ae67ad8eb89f873d6c7e14e1f9eb6387a75bcf5b1d6d40ce7ad90329d933d6c7644f979f2e4872735cfe324393fce9d78ff2a02f405c90e4fdf9fbe487272cce5924393b86770921c9de74ebc7794ef59dea487277ed3af1df93bc6778921c9ddb3bb490e4ec7a75e3b1a75fcebf24393a669d78e989d5b3ab490e4eb1a75e3ac2757d3af1d5d3a96752921ca22b0cb490e51a186524872945c32b2439438e9d790e29cfb39f490e50cba75e432a782c40d24394b6619b921ca007180c90e4f6f8c2248728acc60924393a3e30d921c9983184c90e4cff86624872981c32f2439459e1f6921ca2770de490e536d880a48728e0c8512439460e205921c998f0fac90e4ccb87ca487276fc3e7243942c6425921ca7130d9490e524186d24872711c373243946469d781909c9b0efc90e4fe9876e48729f4c3d924394a861dc921c9e0f0f6c90e4e8587be4872724c3d724393a9e1e0921ca5670eec90e4f29a75e3ca2851d3af21454a9e9d790a0a2370ed490e4d25a09e4b4a678d21d19e2376430981850f6637b41b2837906e61eb49768d2522360b3c0db87c30f964a9c73091351bfa197a88dd21d031a06143d987131d0633c4976837906ca184c0bf87b7020e05c494687bf0f86168c88d92b324761f2a88dd21d19e206143d98e83031a1c4c0b8928d0f7e1f0c2d18d2525da4eac1bc83650c26376488d942127a2421288dd21d02e2041c0c6817f0f6e06143d98cf11bda0dcc3d692ed09ea1f0c88d82671d023a0c389928d0f7e168c692871b09da0de41b286131bb24e4c32f935907ae472473f92a71fb60a5475387731c91446e90e8e830e264a343df911b27a6380c7cf8e85226a1ed472b939308ae3c1c8e44d258f521f0aa04d21d018202fca0487ac99e333c40bf87b699e333c40c287b299e348740c68cf10f861f2c3ab9084a56748749ac86130f521f2c63b92b302fe3492678d21d1eb6061453c818d0e2630fc38d871d1d06493c89693130f8633c43d4861317be31340838171059e4a8420591c902fe252457a8fdb03362af494687b515261efc59f90d1099e3fb47d990651c2a37c450f8e2d27d22a345438ecb1d0e40fc8168daf27e23fa489a8e4d0c76174c87482bd057230845e992c904ce46447d08c171c4644e450c902b13ee3a549208db69fd348747ad87131d06102c9468af51526493c89693130f6a252438e84cf1fda3ecc8328e151be21efc2d191c90e361ea43098bdf0cbe3fa47408267232228649c490b1042a40dc3678e49a43a1ea43098e49260a43c47df8edea7133d6c90e8949249e1c742678fed1f66419438d826722723a549078c21157a44b498990d11c2a37c450f8e2d150e3a1c81693f127d22a34765903f1b5e2cfc3df8713187e1ea43098c4d057a0aec7d08bd1205636dc36793051c4627dc920ce29248235527f4d21d0f6a133c7f687131d064a343df8405081a1c6c38e8e851cae3fa4360877324ba435475392c927a64e241ec8e630c4613cc6658f389fd3487472b87b50e3a133c38d87a90c264c148de8e2327a6040c9d7921d0f6a1eb426790df2356434c698832f1d5d4e269289388a54348749d782cf0e3a1c4c74187a90c2637cc2d18ff91aca1efa9ccd21d275e345c9cc4cf182fe33c40c287b299e333c49508fe901560b5c3e1810702e2331c69acfdb2169331e10d82d702e2380c7fc933f1cae3a0c3898d030f6a1edc26793bf01563ebc6638d2b1a694a867ad921d0f6e493c896931319e21ed48688a9302e20b5c7f4821b277e02ac4a48abd1d061f0c0c68c4d020e1d3c95092e315ea42d461f8d0320224b740c287bf167e395c610826723221ecc53c913d143a1c7438d84e90a2a40e454591391fda27dc7668ecb1f6627fc8c18da9207e41947168daf1d2a2a1c8818e291d0e2a0c8168fcd27e2416c9f78e3d285647040d0819f057a483c7d0902b1b6e3fe466392cf0ba62cbc5a28d3521a64e449b6810322754db6012936d00621f045b691669a6b34d41cb93032119) (q (ReplayFast.packedGroup 6 0x3642867d0cf0f661ee496c8d171a3639f4865818516d6450c57a87b90f6602ac6438abd14f640e497b87b725e2373454590411b52467489693132486345c68d8d131b2242c44a490651c2a36f450e8da1150e412c81f8daf208644140a791f71b3a46a4679926b205a214c21893f1229e1eb49f78f4f27662d8c4fa87bf167e413c97e92e920b62ccc71e8b49266146a63dc80ab190e1edc6ce8d1325b2345c68d8e7d1fea053c3d88f4f1efe1eb48d487bea4d72dac8a18af50f721ecc0558c87157a29ec81c92f70f6e4bc46e68a8b208236a48ce912d2626490c68b8d1b1a263644858894920ca38546de8a1d1b422a1c825903f1b5e410c8828d9d25b239f47fa814f23ee33cc81693f127de2d8c827926b23521efc78b93b313ea4bf482d8e3d28562d7c9d886511c1a41845f28fc9259a2d6c98e905323d6409c177907ca4d72dac8a18af50f7249ac3d980ab190e2af453d92f70f6e4bc46e68a8b233a44b498992431292419470a8dbd143a3684543904b207e36bc679902d27e24fbc5b1904f207241046d49043220a36749b88d1325b2345c68d8e7d1fea053c8fb87ad1e9e4ecc4fa87bf167e4bf482d8e3d28562d7c9d88e0d20c22f947e492cd16b64c745a29053165e47ac97492fb1c1644dc74680111baa021c0969406a19f4b6468b8d1b1cfa367485190cb26b237646f68e230f5a3d3c3d8842f1ae24f5401487bf167e1ee457a8159270e49ac8678ed9208e1eda76ccecf1945411e5b5914325ee4674896931326b236743d68f4f13ea4f749ef89492486419470a89ff143e36845468a79150e412c3d892f119e641146d792fd208e4fc49f78b63209e3e9c8248da92086414496c8ed91a36344c8fb8abd1b4a38f4a158b5f27623c149b68e0d20c22f947e492cd16b64c745a29053165e47ac5948b2725d2376c70585630ade44dc96384bf0dae3edc1728d86a19f433c3dc52f7944e433c3dc4f5da5b21b4c2d08f5c9a7b0b4c3e450cf82fe06343db86d91dae384290bd0b1219549ae76b82d105aa4c943e54e678b464f3a695cd2b1a523af28fad38726ad32ae9f790651d2a44347e7905d20a62cd49fa942b263a2d845b68b65209e32ac8fa92d29dbb44ec76e8e6724d63a929aed1350bc643a266bc1830f7149ee09d927a9ad329ec9c38a78a57f1edc242875b25553aee96c8e8f2145379e3e186cf0f3a39b463b51259abe44946f352d18f6a145c3db92d11d753cfe3cf9304a70327fc50f4e278f961e743e14d7184361c4c3e44f0984361c4c3e44e2fa26638ba6d2d24f225a4c4c921894920ca385455e92f114f2416c97e89f51e563d3c74a87ad14023b5454a9164a2971f0c3e487ab0b42452a92ec7b5099e4ed492e52d18f6e133c7f692d0a65737646f680809d9f3f4c72d4c7f8ca6191c9534c85990a31fc7674de38f7e085c6f14d3382b63a8c10d80ab1e35450642c84aaa3fb46ac06b87b4a6ef3524871510382fe1ee2821d04322064ddc59b4f419a963d0299ec7b901564cf2a02cfbb234a501497c8ed30f59454e8a991fc9ed72d6c9668e36990f05f43dc4deb9d0e41345498a851e5637aa7d9cfb324861ed28fad1f51f95378e3df826b1bc54a1e94384ac9b234b646c85397952a04e4549514fa5b2453a7b7d2d91ede428a7e2c21b010d35763df90891aba42327a5d1351e953be677c8fc5098e1f0a77cc6cf0f853f166ab817d0f6e06240c291b925861a4c3e14ca78f92085c99751098f5a1f246d6821d017a4422745cf871d1547ce6e792d926ca1f029a0c8710efd4c9e4388e10a313456475390ca9a6f207485a4fe19fc21eca787ce951f7133e667c87b09c5f38c48988e2ea03f1f2480f90e899772f4c5e8823f212e1f2a8f2ccc123c946168c287b49f2f1b347cb4e8b9d161ed2755c22d1d5632ea714cfc11c513d3e0ae80271e9d46d63d8815d1bde05040415251a0ba3dd46f54e2fa07a38ba75ac4b10a523ca2a09c5a30f7e00a476894129f87387c5138fc1249a2a0c7e6905b1c7a2cd49fa905320ba3f3c8868fc3285a40926f5ce951bd538be7178eb520c141f63e092d91d1e1b6483e4ea380e241c4792821504663a8a70dc21d1c355026a049250a4c7498c7b84eb3885e3bb299cc45508ba1ed499c8eb2a71b1b3c7355231a6a61f0a86cc7cb21824cec86c5387a70e1c4c3e44f73a6061eb403080c32771333e3db8ea7199d4e563da93951f5d4e1e9c38f7324624e3427b91b50f72059c27784fb0156086c9df8f0f1baa1f0c36792109e1f4c0c3d68ee7043602ac0b38fdb1e1e009c71287b1098e1f0a787ce570102023409e88011f5d4e1e9c384fd19824a9a7b9d231271a3a0c3898f72a4634e1c27e92311982438a918ccc1246139e66768e78a4631ee40c4871b0e3a1c4c9c392610f5a13f4953938d09ee46d43dc816709de3a0c0be81270f6e4ac48b092311fa612849828c771f7e149c78787b51a6e397c8c480270f613c3e3e58f0f20d218a489a865aa46346d43db923109f64bac982852f095d4e368da87b9271a0b3c78187cb198231dc0be87b6a46306143dc51b58f521f0a9ffd3030f59506624a852f21954a468c18d19252148760bf817d24da1eca8abd15724394ebe9d79418a4ab495490e4f5b9eb64ffa8f5cf5b23d537c67ad8df0a047408c90e508ba116487297ecf5b25f9) (ReplayFast.packedGroup 6 0x37547778e910caa1f0c9cd908f19961a8c6598d771ad610ac7505169a5d64c9a700cd3b1c021d7484287c29c03345c69d8d131b4e346c7258d9d1d4e400c8fd87b102ba4c543d680271e9a3f443e08e010f923a8c1058f251d59380669d8d131b4e346c3dc9003284a367475391fb0f62057498a87ad004e3d3489a8f4f19ae469c3e582cb033643e46ea8e910312197c70087c3253a4e6c8478d411cfe1a8c24c8d771dc643b4659828722d1469e66b87b91b3a369c69d8ea7200647ec3d8815d262a1eb40138f4d226a3d3c6898d1b1cc23a4432f53159c464c52748c02702b23d1474887c2a6a31c4c6d34cd78f561f0a8fdcded2306438a69dcd3b0f921c4c6d353498f3a4d226d5cdab23f534ee3db8d3b0f72060c84287c2a6931b3c3bf4d9185a63642754c0c91d5134ee3db8d3b03061ee269dc7b91a76369c3aa93490f9534ee6d387550f963644741815b050e350469d87710e264cfc94a91350f7e197c2d187c29b4f1ecc3dc8da702fa1eda6d3c7c31b4e1d748424d919dae0b3c781937f0f95369e3d981890f714c8e2f185a30cbd34fe6ce8d1300c24ffc7fa5315a60650927e8c7b91fa21ecc0c493149cfb1ea43e14fd19fa24b6468b8d1b1cfa344c69f93231b4e1edc6c8942526b2056485a8cd71fb61f2c2768cce9b4f060c69f5323a6461f246d392d90db24d42991cd3f1a26345c68d93231b22060c3db53519fa64d42991d3231b4e4b648d38fd31b664d469a884a89b671b4c3e151a7a646056c69f8fd11a36344c66b818323921f2c3db8fdb1cc21e843b08717234d4c8e0ad8d3f1fa24b6468b8d1b1cfa367468993231b66335c0c187cb0f6e39846c8942526b247248be8f5c9b6734fc6d392d91b661b4c3e14db39fa60634254532382b634fc6d392d90f861b4c3d187cb19ae3f4c0c684a8a64b3a8c70d4cd79fa2344c68b8d1b0336335c8e48d910f6d34fe7e887130f92056c69f87a90f8534fe69f86d90e261f2496c932526461f2c3e18e83050e36cc9be91c89fa33f449a382d30e261f226d3cda7269a3f463d9882526294d369a69347a68e1c4c3e4534d85a64d326d3cda71fa2485a6d3c14f1b4d3f4696c8d171a3639f40cd81951fb61f2c3db8761199e3a9ca1290ed09d6125c3d981891fa1485e90b8d451a2e346c6898d9127161edc0be8d429a8b460c6a25217a5b2345c68d8e7d1b3a344c0c4818d03061ecc3db842b087610bc21e92171b2250943d687b11f624d646ec84f1275644d46ea8e41011645243df87c320e2394410a86912295369e6d387b2a84b3a9c8654d3f9a7e1ee4a1292d91a36367468986d9251e46246ec81830f6e3a9c3ae8ec5242e4d640ac8f7d031206343d993ab0f623acc93c8fd31baa3e7438d8f431fb6351c91787cb0f3639849104d478f92351c7e25189a51e1ee496c918903061eda947cd3f0f7250949478ea70f6e065490e8c8725ee1eca947c6d91a7e1ee4a1292d91a2e346c73e90a321964d646ec90b1243a056483793410f923a0c10d8087027a4042a12c2d505ae0b4462694249a7f34fc94781950f714a3e94787b8a6bf00a49af9244a51f34fc7ed928f1fda06243d94fed9a36345c7f687b71d4e39f42769154a51f1b6469f87b9033641bc7e887caa6473844991928f0f6d34fe69f9105219e351290ec6d9015605646ce8d131a3642d47778fd31dda4b6490e87ad1e9e1ec476c8eb308661edc9939189225237ea90ecfd3015605646ce921d1dd649b43db87b10f664c9c9b88e8301ce4c326a2cd171a3639f46a287b726c61eb43dc81590db24cd48e48fd324394cd699a817d0f654d8e3dc8d450f6e345c68d8e7d1b3a05649b191c9190e3f4c3d98ca30e261ec43e187c91f6242143d48d4122f94d8e75d8d49210a1f0a6a2cd171a3639f43ae8d451d4e345c68d8e7d0f9205849b1935923923bbc7e98eed262a45546a1c4f90f654d8e68b8d1b1a263642867c7b91a7e433c6ce93630f92350c8ce8d33030646a28ced19d03061eda8cecbdf1a7e4d8c6a187c915ea05649218949219e345c68d8e7d1a2647dc8ce8d9d1d4e33fc3d68ea30312063453c8a2725b2364497890cb25f2376491c8c991d5a08546c0802725f61ec44fa8f5b03062af26a1c1890f654d8e3d38d3f220a36749b187b11a8606247a891ba9a8744149b187b102b2350c8e48fd32579350e96c8d171a3639f485187c31a8643f29b1d36303121eca9b1d36321f21eda9b1d2d902b2345c68d8e7d1b3a3a9c97c90cb1baa39049b187bea377060c3d991a9a3521eb27a8c159015606247a890b50f663f4c29091baa35333fc3db5105a20a20943dc51058f724d1c3e48713262a1eca9a3c2cf0f964d1c3e14d3fa5ee1ecc90b87b702fa1ee26a2c6d92681485e75392169ddf3bbc3dc53478eaa4d1a97bcded1a2e346c73e92d926653d7691c8d47827a3c9a67fcd171a3639f47538cff1c46432a867d0cf1a8e345c68d8e7d1eba1f0a8a1c9ff140227d47958e94a19f433c96c8d171a3639f48a187b321461ee486590b102b22bd44a48dd926b229e45ef92f71a2647dc8ce8d9d0f861b4c7ae85a11a8a34fc842818d104a060c78987b70f6227dc97893ab1e5640c40459421028a197c3d58f26a2874c540c487b8a62b1ee498a817d0f6d4c5636c93150f521f0a90bd2d91a2e346c73e8d13242e))) (q (q (ReplayFast.packedGroup 6 0x375494e87bf1bba1eb498192ef223212a49118dd92831377677693290f724a943e18dd10d9e1e9c0b3817d0f6e4ec43e582cf1baa4a743df87491bba1f0485a8f79212a37248428fbf0e2233043a6802d27c63784806918305324bd432d540f8f864ca495287a70f7233c43a484c7281e3744842906b0d9e3f8c3878fbf02fa1efc7688fff1ee21eb49b082990f6e0a746688f1c9ba306243dc540fa652503c3db87431ba1503e0be87b89ba34ca43dc87c31ba206248424dd18f7241bc3ad870f0f6a146c99492a50f4e1ee467887c3257a1f047ed81671ba2503c3e184c720d63c047b987bea1bf376409290cb21be14b493d52a58f4e1f0c95287b12652131c9c687ad00c21ec495284c726521ee40c4874f0e9205f43db90850eb6059c9d886cf19821c3c7df8cd126961ed494c8e6f0eba1d0c38892c308aa4c44931940f210e43348e8808aa6971ee43e582cf20da0a1c78e8f70a4c74a943d884c70d9e1c3c3a7874924c612ba952d329030a1ee2994c7130f653bb677687130f6606243dc4eed8e261ecc3dc817d25d6383477687b30e9a1ee40b382d7043602ac73787c30f4a1d2499487b127920eac9528e4f0f5a4ad49a590091ef243c40928dd526ea3f6c3df92151ada48da994c7c30e924bac3d287b9256a3ffa988d31110b64ca2776ceed0f6e1ee40be87b29ddb1d243a188710e221c3c3dc80ab04361ecc776874d02ce45343a78e0d0f861b3c7088cc12372458494c93c923063c1472787ad2606494c89f80332446020c6ec83971c6a432a94cc7b1098e4a62776c7b91dda02ac95a934b8e9221c47bc934b25fd3bb60be87b8a29b453438987b2a29b05f410d914c9d3f38347478e9f1dda4d04297941921623aea8a6c7b7229a1f0c84593b10f95422e74186cf0f62131c3da8e0d0f72056c16b8287055a1ee40cd82870f4a1c4c3d987b1271a1eb43a7870f1d063344352815b05ae40147c7908b23963b8c3e0935b21ea3e247ab93f6a29b1ed43dc815b05ae4bfc143914d0f861e9474182ad19ba4d646e4934a99bb38349e4514d8d9e1f0a97fd2ff0d9e1f0a97fc7b70f961e6c3ab91b89e8f1ed410c87bf04361f247dd88051e9e44d43dc935505a21edc6ea8f4725d64c9c97f851d229a1f0a97fd3550f723eec40287b50f6e3d3c10d87c9226a0b446ea8f4725d64c9c10c87bf25fe1ec4357851b0f4e3374959900ea5ff081410788051e9e086c3e4913504324bfc0138e6f0f5a1e9c3dc935525d606143db87c927921c3c669913f8e224c0c99387bf0c924ad49b6916124a644fca0693e125c94bfe4a48af526aa2af454987b9270e29ec81c8ecd1b521ed497f912d262643443db92f1227a2a2c765903f1b5e410c7dd8185144e28746d08a871d0e40b49f893ef20a21f241688dd51e8e4bac9938b3f0f7e30f46268f270e224f243878fb320ca38546f891651c7a2cd465c8b65246e354ca1692e924ee3a5459789f70c9244345a28c771f9e2d847d0905d1c6640ac829905f1c5e1f0c8b18c211b6d48de38787110f6e3eec3da931f1e0e3f7c72493e9268245843988f630a5a361c983923721a601848e94f278f4e1f227e8d1351e9e3f4410d8f27100a4bac3da87c90a3a1ee41688fbb1baa3f6c9aa87b7264e1f0c8a6c7b70f921e94351900f25664532793c21b0f921c4c3d94fd19fa64cf2725c1830f713d3e7a781890f713d3e10d87c90e261eca999cded2665322e9218c8b0f694af626392bc9ed739d479a84ac9c1b46dc3dc53b18eae42128dbc1850e261eca81ad30323593aae1148eaa992b4fbca158b651976326c64a87c116da40d48db904f16be4ec47068f6a9b4f4b647b987c09ed72f8c7b553519bda460c9584d3b8f721f0c69d935126b2369c6898d171a363d3c6f68e4a9e9f34ec7a7875d21093d3e9a880ab2006344c68d93591a2e34ec6d38e4b1bb206c47a787c9262a1eb46c88fd1050e36747938e1b0f7e066c3d490031a26346c9ac85a3247649a47ac8e7f1e160ac471d4fd19e9e1f2469d935103624d646d38fd10f8236746898d171a361f2c3b087c320e602ac8018e4b0f46421498a8dd926421eb499287bea0e734ec9a893591b4e344c68b8d1b1bda392a751c51f1f454c866898d1b20064c827a7c7131b4d4d4669d8ea71b4e367480191fb262a1eb49a8935f0f7e34ec7a7875d210a1f0a9a8c1590f713d3e76b8da71a763a9c80191fb1e9e4d443e48161262a1eb46ce8fd10f823a8c78d820b042a36048398f250116009c3dc82d31d823c2489a8d131a2e346c84e84c51baa066c7ed87cb199e4ae43b0916d24e6482426b8fa91cae43b49b68ef7090a12449569075284a116c27390aaa13b369c7a78d3b1d4e1ee4760842f213a1a8434c818d228e1d7435086991cea43bc26b91be9d83060c3dc509d9b4e3d3c69d8ea7200647ec9a887c902c24c543d68d9d1fa21f047518f1b041608546c090731e4a022c01387b91e1244d42178d131a2e346c7129205213a060c760876122da49cc9b68f0509d243bc956845919864da46af90c29d831f241698da71a763a9c8018161262a1eb46ce8fd10f823a8c3e5819b050e3b0499c8f192736379473a942e9e9f369c69d9003262a1eb475391fb1b3a1ec40ae8f4f004e3d347a291351c0237646508d81042a1f243dc916919ae469c3e582cb0336) (ReplayFast.packedGroup 6 0x35c49c3871320221f2421780ab26a61f2c14387b50a2a47d43db92b521214d4e3dc87c3256a4d4a848c7b9246242443e581971dde3cc48e54ea39bda3a8a814caf5144e44b4989902913fe387c7e0924d150644347e7912f20b63f0c71e8a93166a4fd47958eb89e2b47c43dc8af51e2a1c4c3e48d6920723a0c38e91f71df63b5c16782d31b22208416b8c4d1f66360c3e18bdf27b233049d8908519b63d7c94887b7157e1d4ca1693d71292486c0da81b702fe442c3d889f7144e4c4c70e906327be49344f38a8b150627fc8208a1f243e36a4543904b209a40fc8168daf27e2410c599910f0f7e2d041358033169242bc76d808323ae04fc8f18e3c9b3743b42488d9b21953bee38e8f150e263bea6d5c7131e2a1c7477dc7b90f3e1f2474187c31df63f543678dab098e1ec478190e9277e497a781c79f1982086c7afd1351cc237f432f4dab8f721f0c3678fd51df61e7c6d58f5f1bfa4efa78ac7130f923c547818dbd0f863bec6d586cf0f3a4efc6fe8f5ea107345428a90829b7b1ee47818dbd26b23c547678dd50f6e3f6c3ab8ce69e0747c43dc8af51b7a4d6478a8d151a32464c89693131a363ecc38987c91ad240e47418ed7059e0b4c78182d7189a1f0c6f08f3f27b23bec782936d230647040da87b7157e1d4c4a48cdb02fe4b5c8328a2713ce4b7c74a93df14022a2c50f921f20822a1c6d4904b207e36bc821921b0f6227dc83192bf205a4fc49f79051278e13047fc8db9245a3a0498587bf16822ca410e8033274e42bc76d8083027e2a4a7fcc7b1271242546fe85a10b363fe484787c1202a1eb477e930305b242e29e3c7c31f064e1493693c70f59486e3e184c7243636aa78ac7b90e261f249c381711e2a3a5a6deccc11b793a5e3dc8d151d2e056c84187b49b7b1ee438987c902e62bd43dc8d151a32464c896931324c24e248718ce31bb63dd470a8dbd1a363ac496c8b6d0f824ac455f87b719ca1eb438987c91ad240e49c38e83280a3a8c3d889f719e227fc3e18a27143e487c77d93df151a2a1c820904b1b5240fc6d790431bc62f7c3d18f690f7e00b49f685170f6a2a548af8f2b1d0e3a548168fc127f24fc454193ef1f9a414482d8e3d28562d948278e7b1fa61b3ca094e7b95ea47c43dc87b119e2289c61089f71cf64b540c18c4ca8271c4c3e487c30f46504c7af53ed8e261f243e192610f5a4e1c7d1849b195e504c7af4de38f721c4c3e482d7270e4e248718ce5280a3a8c3d892610f5a346c68c8eb125b21f046f18d1525621edc97593ed01563b3a751c42f1d455016930938921c6338c6ed8d191a2a4ac455f87b70f5a1c4ca0287c30f7247c462689491a36346475887c91ad24d2477d86cf0f3a1d4c66d817f144e3864a0c82cf05ae4f645ef90971f22385c84784c71f053e4657a92d725b22db468a8d1b1f6634648c98db91ebe3e449168d67092227dc5a08b291422370a70cd13504363862a0cc7c9277e1e743678dab1b72131c84754059a324e2468a92b11c961eda8b5ce0d1d021a8c347916b1ed53c7e78f8ccb095146de8db87b8a7ff1ee48e093591f763b4c9ff9404a6e74dcc3e45119a2be1ed26eed1630f8545ee38892b09e231f041178f10a23f4a548af911e99c31ee43e18ce103121c6c3d94ce18f721c6c96d87b2a3e330f46e88c3ea0df1a4479b52bb99764aea8cfd3591996375425450df8f861ea4660937909363fca847c7c30f623fe470b52a58f7202ac3db87c31cb63f4c8ef87a92421494657a8dcd15163b2c81f8daf1c3a28746d08a871d0e40b49f893ef20723b346d490431c1e4c4c4f389ff143249345418fcd20b638f4a158b3523ae4fd4967905323264942908c7b90e2648443e451ad9e76195432c8d1d0c3e3bca929d253238246b2994ce152285503e3dc81891c961edc21792caa2bf1ee43e482cf050e457a78ec17f0f7140ce8198f6d1eb53e663678f99210940763d98061004e407485b4f778d823ddc7b84f0fa2164c4c4f389ff25be287474d8cbb20ca3c3a95fc9f70f623a1c8268a9315063cac74a93f8a38705bc7a79428a5ab4b548e15099a13240d2783c7b722c23c1c95f51b1a5d24b3c8d84eb99d72414a733cf0d1ccd37863ab8f3e9fcf39843128fe72561339e68c8ce6a08b41146d75381a7ba4f7c5458ecb20962a545438f871b42279c9c053c79bfa385e70b93c6a28345042584dd19ba21ee40c487130f6532be25292a6a447369c3df4eed8f66065c0cd8edd0f6e4d5c3da4dd19ba21f0a982d2d90db23dbc93c852f260937463dc87130f6606143678dd10f62131c77690851f7e488c9ac87a70e9a4e4c3df8cc10caa1c3c3a487130f661ee473587ad195e087401481b7035a1edc6f08f7119a20a5c78e4dd18f72488c9ac8cf12791488e91187ad1ba2503c99492a50f7233c40d593c92306393c14f8fb4a4471ee46e88fdb0f863bb495287a719e21d2491187bf0bc6423c2d18de91ada437c3a7908519821b3c8cf906f23e23384a0687430e221c3c7f7917aa1bf4ca40c487b8a447330499487b90f86488c3e5818925b74ec496d5223a54a09ac99487b9260637449aa819b0f6e1ed4977922303124ca43dc8dd11fb6503c3e187a702ce1d3c84291610e861c3c0d590de9ba31f0c99492a50f4e1ee467881671ba2421466086cf02fa1edc9d887cb059e)) (q (ReplayFast.packedGroup 6 0x2d145a0821927893db69ee8f6d27b549069209303275d45d68ba8713215145d692d87b2a82f505c72587b6a82f505c99087130f653a8635187c29cd7131c7355417a2f2460ca0b4e5190b21b0c3658f351cea394475084d727d243ba941d2831991505ea0b87cb26421ecc81f917509ae4f2a8bad1750f661f2c69e90910f6a4bac38d8f151aa6362c6ff8e371ba9505e8ba8e83282e1ed47a7932125953d3e69e8e8322ea3d3c87490a126421eca850d1751a7a3a0c6f6842f0f62340c3df877d214232bc24d9378a7971c6c78a51758f8645d498187ad25b2373c9e587b11d064c843d98ea3281e394c26c87b50f7e457c15a8f110f9545d69e587b122ea460c990903f0f663a8c2178eb5098e1f0a9e5d17519824f2a8c3cc210f861ecc7f090910856461c7d053cb9d0634f49e5918321421f0c7498f68a30f461c8154f69a3060acc7b486550f7e0ad47fb53fda0a638f49fe4f1185663c447998e589d53424c7544fc1a60610ec25850dd8f624c4c86e50918f663f84215843d1e293cc66d490689b0f1b9436e8d86a4533a043548d650f7d39de3e187a91ced32568bc8e371e5a0202819caf520653c3e57a8f0ea387470c3dc52dba5b61ee28f8d1f11929396e72d87b89dbb3b743dc4cab95ea32aa695cd2b0f713b8605587b89d9f3b3c3dc4dfd83061ee277ccef90f71329e65387b89a6f34dc3dc4d5595ea355269acd350f714fae9f587b899d333a43dc4f5b95ea3d6aa0dd41b0f7150a6a1487b89acb35943dc4fd59faa1ee2997d32f0f7140c657a9030a4af2bd492b53cba7961ee2951d1f1254538f657a8e3ca7b347c49ec4d039a061ee295ad2b50f713ee657a8fb898f347c463c5345a68a1ee294dd29b0f7137fe6ff87b8a5c74b8c3dc52c5a58a1ee28bad1750f713f6e7ed87b8a4b349643dc526fa4de1ee26e1caf51b8541a683487b89f972bd47e5502ba3e240aa829caf520a541b683687b8a037406c3dc4f9d9f3a1ee2805d00b0f713f5e7eb87b89fb33f643dc4ebd9d7a1ee280bc19f0f7150860cb87b89dbf04143dc4ed182de1ee2995c1b30f7138660da87b8a10306dc3dc525b82fa1ee2666c8190f713ff60bf87b8a4fb06143dc4d9b85a21ee271bc0ab0f7140f60d087b89c6306b43dc513183561ee2899c8230f714fc60d787b8a05b05643dc4daf83361ee2864c1070f7140fe0c687b8a1af20943dc4d2595ea2ccc5a48b2f168a2d8481c8ecd220227d43d893811f9e375c82e93ef23ae414c5b2905f1a4945ce38987b2a57b1f0c3d592bca82f1ee47a790689cb31e8c8c18e59282e400c8b94cc9999240426e8cdd121ad37de6e88df6a6870a0c3e44cc9850a1f22941c2030f914a2e3dc82cf0f913e163dc88210f9145e63dc81730f91460614a87c8a127099c3e44ec7850e1f227c5cf8b0f71502e13287c8a3d3097c3e4531384d61f227c6cf8d0f7136a63dc815b0f913e067c087b89a7b34f43dc50ff842a1f22854c21d0f9135fe7df8d7ea03b40743d84fe58e3a3f92906d20d2151497692e87b699f333e43d952bda57a1f0a968d2d10f65420e84187b2a24b348489251859c0e46126d6d3031b593a8e75187b2a243448487f519183264642824caf5209236a2820caf5208236a2766caf51d9a36a2885d10b2625383e7079312a25b44b4989504595ea41126ebcaf51bad500e57a9402a7e72bd49f9532183121ee2733ce670f464c82a11caf52346508c6c25271a4e21ec28c6c5a3224637ca7d7ce230f5a00a49c4913b1bb23a043d887b50a2a33042678faf231a43341cb91e91d4a502c0e08ec721264d6c25190b2a31b388c3d68dd90f861ea4660918d2302463c8bc8f852146373c94587c12506332438d9342a53f1ea454987b5253e4c4c9ee93df25e228746d08a8d1d962524a1689e713fe30848048f371ad22a1c81f4d059a0a1b9436e90c8a07f1ee457a91f10e361c746b484c919824d649b691c91cb63f6c0cd87b7157a2a4c92792f1099e40fc7439165283635346d7902d1c7a3ecc8d8904327e250ac597906527de2d945a28e9520a22d848868e331f9e4174829905f1c5e44cc8988e31207a2f8c71b8c4d0eee366c86a927d1ffa4b246668d6b24b6420286fc7b91d021f0c3d48f3721be13cc9ac91c91cb63f6c0cd8d7c9e3f1ee49ac93e925c643ca789c7c30f523de2835c7c3098e1ea483552ed8f721f240b980ab1d9e34d4879524b8f96492c27a8e830f924bb427c84cf098e3c4c78f9167234244543d48e24a3d344ec1cb806f23d23bca712c7b91c461eb46f68e250f9205cc6ec84cf1c324cac042901121d241a40558e571da2377c8598f851f5f14fc1c88faea4971f2492592ed8f720b3c1698f4ba7621f2a925c7b91d063a049a287c902e6492c6b28f4b25da4e4c3df52ed8f721c4c3e487b125da1f0c9d5817309ea13e46ec935919963b7ca109017228237f423f871b0f521b3c78a865f0f960b3c76e919e9fe3376c8144cf18f721c4c3e492ed0b4633c40b882cf0f6e4e1c7418cc10f521b3c9d68dcb0eee3bb48e492691e7619547f8901b1dc24022776c7b91982506c77692289b971ee436787a91982168c8428dcb27a23c348cf8eed0cbd4d4e3dc80ab270e1c4c6b890e91d0240443e4842f26a61f2c79890b501d24242798c7b9050e065c3da87b70a2a4d5a848c7b90f62) (ReplayFast.packedGroup 6 0x4c846b48a872096375c82193871d064bac61087c30f62381c73a8cbf281a365c3d680c300c2009c85b9427190a4b64a0091ae9953496c55e927d144e1edc97889f7249e44b49ee8a1d1b424c846b48a871d0e4fcc3e185a3189a4bac6f08fa120561f2c6e68fa7151a41048258dd720864e1c61087b11c0e344465492cf23ee41945998e151be22d248b28e3d1e82475c6db8c17057234dc6ea90192736401c6ac920f28021f02991d0091e0a4db492d932124fa3c1c97592c50f6e1f0c38892e723ee360c99187bf253a168c7de8ea11fa634347d55323a4b62af48c1927d0f6e4bc44fb924f1292289c9908f070e1e4b5c9e693f31ad21f0c84292eb258a1c447d9918b249a2a0c8328e95221a3f3c897905b1c7a2cd4a158dcd225a4f7450e8da1151a2a1c8258dd727de2f7c6268de11f4240ac3e58fbf23824d647d39041208630843d88e071b4e00cca13852f08fe39d4865916327ae37646db80811d5a4fd48eb821320a62d0482e93230b463ef454990371dc636bc0a290bea0133a0c93e92eb24b61edc3e187b11c0e40247408d57268a3a8434793c30f7e39d46d39426a0131944326925b0f6e4c8493e92eb1bc21f2c6cd91831e0a4db43e1908523823c1c9ac8e83258a1ec47038f1320123cdc85a8f431fb63d1c72787ad260634347ec8f7f00661c3c3888dd9024a364c0418d8321960e5c398852d21a5343690a8d6d1a1a50346b98e749a071ec470393211d061f0c92d87b725d6340c3e5928b251a1efc8529387258a168c78686550cc23cb48098e131d0242643d691251c9e1ec47038e8325164a343df87c31b1a168c97592c524b61edc7e884c1265e3a0479b8cbd1dea42ea852ce8324fa1ec4703935921024f24852928d0f7d42969ac92eb258a1f0c2d18f0d1c6e195277acd2d1a1a3bd48524d038f3a31da9a7c7b7256613849a753339d064ccaa13c4ad09563f4ca135173a8064a2471e92baa6671f0c99991731a061ec48ba87b31bda3f5436784c726a545d693e917326661f0c68187b10d9e39ac3d6806122ea496c3db5175a66638dc99991731a061ec48ba9417194e379c3e58f310f6a14648438d371f02404415d8cc91cda1f0c3678e6b0f5a131c72b8e81230639dc84287a90f821d6c6d88d0b037a454c1278e6f045a4e5493a5087a2e64ccc65387c322ea3e048088e571d024e1c68187b1282e333492d87b71bce1b3c3e58f31210e47cc85b935b210a3c4c2cd9240a3e733348b993331a061ec43e18fd3271a01843d65087a66645cc68187b122ea496c3db9417194e33346f387cb1e621ed428c8fd30f861b3c668938d1f02404472b940b1d02421c090811f23e648148a984331aa2368c8848f6aa3e71ed428c91f31e021194866839b073e0e1c84f51738bd245ca9bbd15926ee1dfa747ce8f1f2e4b6475d8d491d6145ce38987b324b645cc3db87c30e1e1e943d8933322ea383497593af1fa64ee49de916b27ce37441d693c8a77345cc38987b31b4e1ec29d7d1730f6e1c4c3d987111faa1ec499993af1b9e4c0c96c87ad0f82030c01681bd03d24ee48708dd31bb2323c65b91831d554ebe70691730f624ebc85893c8a7cf3dc46b58d60a2e738348b9925b0f8645d4a0b87a527ce1b3c3db84c719a21c3c993872d1ce232fa993d17324b61f0ca0b86cf0f6e4c9c3888fdf21494e8e9d190caa6674ccc38987b32602496c3db5301a82e1f0c99987a70e2217a48c19301198245d490c9171210a32949f393c90f614f9e7ea852327ce37428b8d3330e2649f43d95333a82e33048c193330bbe175c8b892191b061d7484287c2a2e339f43e191751faa43a47ec87b10f6e45c48bb8f1d8e361ec436784c7085e3c748cb51778f6e496c3d951718f6e147c92d87b2a66745d47ec87b1282e4ccc28f85190f661ed48af87c322e2496c3db5171a7621f2a999d3330f6e45d47ec87b1282e33048c191710f5a45dc8b78dcf1d321f0c3d493b70d9e42143e0852f008249e28bbc7b322ee3a8c38d84cf1e2a35fa8b7d1751fb227d499987b7249e44b49ee92f1227a3e9c50e94171982460c8b887ad157a1ec45ef8c4d1f02404472b87c318421ea49db916f0d9e421426393b11ad245843e087cb1f422a2c7988cc9205641043da8a931f0e454c76589e71bae27fc8218e2d150e3a1c9f9927d144e4904668916526b610cc8b18e3d26ca36dc95d92e0a6674ccc92d87b2a66745d47ec87b11982460c6f6933321c6331480587c31d021ea481193b722de1c7432a8ced0f82371c84a83b3061a40043d68d07098610bc9065175a2ea1ecc38990a89aff1ed48af87caa2eb45d485450a5a306330490c90a524014e5623f847d090e149429593951afd49063da8519098e3c04257847d0a4a14ac9ca5175a4fa1f0c8ba84c70f62460c9e45175a82e1f0c8ba87b724824ec43e55241a2ea49f492094170f861b3c3db870f1d3e4b0c8424e9f8f6e1f0c3678d611b4e1ec2920d1750f6e490493e87c30e26505c3678e9f157a289c9788dcd1f4e29ec54590410f4a4c9c3878c21249e44b489a8c4d1aa63544a16868f1c7e458c4f392df1ee23e8450e86e31ada35ac8158da1165237446db8a870a46147482587b113ee2a546eb89ff22ca3a1c8218e3d27e62cbc9f7942b1b4e2db436787b7095212b491f8483088e449c6fc8b572076)))) (q (q (ReplayFast.packedGroup 6 0x4bc46e6924f225a4f7450e8da1151a2a547658dd713ce27fc50c924d15123a1c9f993ef22ca38f4a158b650f6a490c8328e95221a3f3c82e9053263a2d847198fa72082410c82890311c5e36646af8fca9a9730843e18d531a964c6a6d3d321189a496c3db927d25d635846f08fa120561ec470387c3269e1ed468f89490f964e1c6b48e830f5242146608bdf1e564bc49278a27184227dc6d38c770e1e1c449e49359203a354c8b18db7206232ec7fa8f16a03b458497587c3197e4a1c7b1940d1fa64d6c80e87ac9ac338dc9a787b5264249f4975925b0f6e1f0c3d88e0719821ea46f092b520da3a0c3e58d9b267a375483393831ac24a749114d1fa78a460c6f087bf1a3e1f2a6afcddb1c170b9c705534f8f861ea499092eb24b61edc9a78de10f954d3e3d88e0726423a0c9a7870f18ee1efc93e92eb258a1c647d98d5f1aae367c783938724b62af43db8a270f863304842939b0b46475483e92191e1a45446c15219989a4bac6f08fa120563f4c66087b11d0631dc59f87bf25164bc46e689f7249e44b49ee8a1d1b422a346b48a8720963e9c82087c31a32365493392b309c2486481a8e8f2562373c24889490f5a376466c802726e64bb483290b71bb63e6c5ef94151c2a37c46448e1f1d1236049cb8a192346443492b534f9e0e4c8493e92eb24b61f0c3d88e07269e41bc68f87bea0df49f4783906f27921ec2837c7c3264249f492d92eb269e168c3db8cc122c241bca0684df1aa6421478393871d064b148f38f0d27261984a008d111a5e37ec3918d03273a4b647b78f3d22423d8c2938fd1260e3cc47a94d039e0e33048f38d02a8034c8478387c323ce33047478d02a3cf49f492d87b726424bac3e1934f19824584837940d0f5a2af451392f11b9a27dc927912d27ba28746d08a8d1ad22a1c8258dd725ae279c4ff8a19249a2a0c82693f327de31346f08fa120563c1c3d8908523aa3e9c8209043270e308468a8d1924ce479c90c8e8f2562373c03089490f82336401394011bb632547cd920f17be3a248148db6a0df4c84626925b0f6e49f497587c3269e37847d0902b1982458496b8f070f6242148ea8d6925e2493c55e8a27184227dc8b18cbf1b6e41bc68a8d1924ce479c90c90351d1e4ac46e789490f5a1f045b68dd919b24f246d380271bb61efc59f8c951f364ba45ef8e891b8541be3e1932124fa496c975934f19821edc65f8f07270e4b143d88e071a3e1efc2d18f0d0d2241bc32a86611dc6366c9e4823d217a35b484c8e8f224a42ea85ed3210f8649f48428fbf24b61edc9758de1218238c485e8cc11e0e1ec43df85a327064f248378d6f0cc21a448ea93871c0e1cf42b28de92176423469887ad224a00d486c939d21b646041d28e4e9a3f3a0c9e48c77a5164a32837c7c30b4641ba9a7c7b70f961d5c2a0934f18ee347c8ab8f94a81b354c23f940c9e0f496c9908f07270e3a0c97592c50f6e1f0c3d88e07210a37847df90091a2a34646ca8ca10f5a030c03080271d5a42dc09b8deb1f6a3a747e98edf1c3244c463a8cb5191a37d408c8dc101be47f4387939b24de1efa6f5d27d24b61edc99092eb258a402468a8d1919421eb455e8a2725e227dc927912d27ba28746d08d69150e460c4a491e720ca1ec470a8df1143249346f593f323823c1c9ac87c31d024ecc3df85a326f23c4c9574ca1a606494a957cd9524b61edc99092eb1bc21f2c8c19359270e3a0c3e187b11c0e030c0308027255e40747568ca1216e32c463a8c8d071e37d408c811b1b82444403b8c7b207a037c6ea91fd0e1e4a2a9d9d25b157a49f451387b725e237344fb924f225a4f7450e8da1151a4c846b48a872096375c9f792b31b2a346468a8c4d25d637847d0902b0f9625247d3904120864b1461087c30f62381c9898da704d21c3c92990cb241e1eb46ec8cd91b6e4ecc8e68ddb17be32ec8145009a642313492d87b724fa4bac6f08fa120561f2c8c189490f8642148e09359157a289c9788dcd1f4e27dc927912d27ba28746d08a8d208235a4543904b1bae410c9628c210f6240245ef932319064c4c134870f0e22483c89c8fb323ee360c6db93cd20ca462c9f98e95249a4fbc814910d15063f3c897905b1c7a50ac59a93f520a6417454993d51682475c59393d703a232fc7279206a7ab1ec40198e810f86168c0e98f1327aa04948da4c83a6463a04804925b0f6e4c8493e92eb1bc21f2c3e190851f7e460c782936d23823c1c9ac93871d064b143d88e070f7e168c78693790cbe3c4c79b8d0d0f5a030c03080271c9e40749578ead194242dc6588c75191a320c6fa8119023a370488993f11baa48dc80b8d6f01bd4fc63e593f125161c3c3888df7235639fc85f827901bd48de3e593591c0e37547ed92372126460487f9021248d4c8e92d87b7264249f49758de10f963c1c74187c30f624c8c945926f0f7e168c9608f2f1e6e3f4c91a86911f6a50343d652c1a4b62af493e8a270f6e4bc44fb924f225a4f7450e8da1264235a454392eb1bc21f2c991928b1d061ec47cf8a931d0e4fcc3e1918324de1efc2d18e0721d243fc59f92c1215a40245ef8c4d1f4240ac4a491c11e0e4d649628ca91b061c6469092d7244a279c4ff91651c7a509c348937aa84f496c55e927d144e1edc9788dcd1f4e27dc927912d27ba28746d08a8d2082) (q (ReplayFast.packedGroup 6 0x41046788fa319821ddc38e877b0ef237cc9d6935925c635348e28d530d22458c94f4cf19f761f2c72587b70f6a133c3e18ed121ae4a343df9389227613d46784ed39da2435c946906b0f7d46de3898fbaa3bb47747dd5361a62642a49b0528d9f763a0c389928ca65b1f0c3d1941723064ccc84287bf198217942d1932ca69f1c6c7dd51dd8e263e3277ccfbb09ea3eec76e8d2b0cb940e681c9143a64229e27ddc7b326434c847dd4df19be2450c3da4fbb9f763be48ee934f0f4e3304387874b0e8e46dc76987ad24b61edc8d291e527fe458469d875d1a7e38443da92ab1c8e397c97951b79df247749ac91b70f5a479492d87b6a36f477477c8e3726b21e9c3a3874b0e1e178c3df85d519824d3c8db80612792496c3db91a522f6428c6d6935b0f86131c84286cf214e4c5c3ae92c31bbe472c92a8d0108b24f949738ef10c7233546c74ef98f863be48ee87a70e1e4ff49a791b7098e421436792c31ad63e3a77ccef91f7647743d3870f27fa439c62693cf269e3744291851b0f6a36bc3e18e0d26b2366c2638eef1a421eb49d890850d9e01847d08fbf19a24b0c771902b1bba3914a0f90c117be490c6108db6a1834d3c87391dd0f4e3eec77c8dd10a46146c3da87c31c1a4d649e78daf1b36131c7778d210f5a0184387908527fa1b3c96193b11f7e33447718e45283e1f048608f550496325aa0fc6cf283e16849ad846b0e1a501c6b6813523324ea2921d1dd269e3be46e8851b152a439c53d93fd0f6a493c89685231292490c83293291c2a3db450f8e2d150e3a1c9e78e0d26b23eec6cd9355157a4fcc6d78eef144e459471e93df15163b2c82290391d9a410c3e18d210f5a4aec9af906b0f7d366e70693590f8647749a78ef91ba2146c54a90e714f64ff43da924f225a148c4a4924320ca4ca470a8f6d143e38b45438e871f761e9c3879039189a4f3c6cd8bdf184249f4513900524b6131c84286cf20d64af49ef91651f422af49c68cd125863dc43df8b41151638f48158ecd27e61eb46ee8d6d1d9636dc9af8b29208a440495d4e0da3ba1e9c9f587c3269e3be46e8851b152a439c53d93fd0f6a493c89685231292490c83293291c2a3db450f8e2d150e3a1c9e78daf1a763eec388870f198240e46268e0d24b64bc49d884c7210a45843678a27271a4f249828abd1f423efc96b8cd1258645943d689f516da3b349f9902b1d2a377471e9381221a50ac6eb8fcf20864fbc82e905116ca414c827931d16c23b8c9eb917b1b0633646ed8fcb23e24cec11e919b168238bc6108db6a3e34f3c8ee8d9b21022f7c8cd8c2123e24d7c3df53d7a79e477468c93d70c5247dc8608d9b17be466c6108b411a493b8e8ee934f1dc63e3a77cd1dd0f4e3be49a74dd190e23742690d34f1dde131c9c650e78e2647729fed25b0f6d4f3e92d87b724fa1f2c8ee934f0f42401293fc65724fe4f3a8bdccc122f540ce885906526522864819924d1f9e2a0c897905d20b64ff2909d3ef20a22cd495d9212a3eb10dc711851523e93f1e37a8fc6a3bb4d3c8ee87bf21ce348468e8e8325b6348c71b8f2d24b245fa691d0e71a424c8438c8d231a3a34448ee87bf24b61edc93e8cc1269e1f0c73e84c70d52448c84290770b46197c6688cbd26da4e8c6c38d0f1de1344636787c2a3bb477436787c2a3bb3a0c8ee90a921ce344468a925b0f6e49f499092db1f024d3c6b287c31d02131c73590851cee1eb469187c100c200a483d81bd26b249d42979200a1cf4c8462690e71f4240ac3e5925b157a49f451387b725e237347d38de113ea493c89693dd143a3684546904125b633048ee89491f024d3c73e8e831ad24e046eb9043238e3e1c6dd93cd2806416c9f78e3d20a250ac5b2910726863b1c54987c318421b3c73592c50f5a3ecc03090651d2a44347e7905d20a64c745b08e331e961efc5a090a9005241ec6b28c9526b2502c5ef930519561f045b691f72846499c05e8dac9e9741ac9a75107a69e3a0c96d8f81252a41ac3df51c7a1ce1f2c741934f0f6a457c83587be9b7744b47c389e713fe28649268a831f9a36ec8e38a92a1cf496c3db932119821d5c9a487c29fcf1edc3ab93591c6e1e7c934878d1fcd45fe3df8f81269e3cb495a917f21114b6e69e928b0f864b6c3e54ed78f863e3476b91352152439a8eed25b0f6e505c3e193b1269e1f2c945933320d61efa7aac23b00c23d548ee8e83220d3786741932124b61edc6f0928b1e961f0a6f0cf81269e4a3483587bea2bb38f48ae534f8f861ec4990925b0f6e4bac9a787b5198242143d48de120da3efc3e58da70f7e168c7958d9f0e1e1a6c9458ec71e6e461471c4f2ba4b62af493e8a270f6e4bc46e68fa713ee493c89693dd143a36845469041269e2a547658dd720861ec43da8f2b13ce27fc50c924d15123a1c9f993ef20a235845ef9321189a4bac6f08fa1205635a49218e070f8634ec68f894920ca3a548868fcf20ba414c8b28e3d263a50ac5b08b651c66369c3df8b3f1a96168c3e593871d061ea4660906d22c2308465f8e75281a1eb40618061263240c46db8c19182e1bb4375905f25a62f4492482b725364f247508f132391417ea068d69144e4bc44fb924f20ca3a548868fcf20ba414c3e1905f1f962ca459392cf1bb615bc67e8ffb19ea13248ad8efd26da4632818cabd0f6e) (ReplayFast.packedGroup 6 0x4fa46878d05234243dc3e78cfd24c93d269bf91c90572305c7a4510f9f761f0c9bf87130f3a4a343df8cc10b463e34887878721ae4cdc701510f9da242127c6ced10f3a4a343df85a31f1a421486bce8126fe1dcc3c290f09f1b3eec741871326894dfe7688c4d26fe3e349ec537f8f963b443cf937f0d9e1f0a7c6cfbb0f963e34660871d0f3e435c5a087c320d64f14887894923f5435e81c8fbb2286435c55f8ce520b638f43db8ffd0f963e34660871d1f66289c38d8f151aa640946e68a8b2082353c3cf909717be1c4c7c58ed31b0639849488fb112923a6c8858e151be24b7c50f921f14322a1c926904b1506375c826904327e64fbca15905116ca475c8a28b290f7e349c98980332152197c0408083212a1f0c63e8eff0b4232749094ed3a0724c848a18fbb21ae1edc7fe87cb1f1a1c747d98abf144e1c6c78a8d53204a373454590411a9e3b4c84b8bdf1a324e2426e91931f4644b44f392df143a3684543904b1bae410c77490651be228649268a83209a4fcc9f791fb210611b43da8a952066357c9c687c2a3f74c8481c8fbb2286435c3db8ffd0f963e34660871d1f6647ec55f8bdf212e289c38d8f151aa640946e68a8b2082353c68c9193225a4b7c50e8da1150e412c6eb904319ca416c71e89e720ca37c450c924d150641349f98b3527de4fd4829942b16ca414474a93891da613747d189f7205244347e7905d152a2a4c2828503240e432c86293031c15481e7dd90d70f6e3ff43e58f8d19821c6c78a92070f864bac26e8ed3212e2f7c3898ce322364a846ed90c724da498423d8fd309924d6494990dd2152005481751fba0723eec990914321ae2afc3db8ffd144e1f2c7c68cc10e363c546a990251b9a2a2c6a7871d1a32464c89692df143a3684543904b1bae279c8328df114324934541904d27e64fbc820904309ba425c5ef91fb25de3a8c67189f71fe13ba69908fbb22864e2486b87b71ffa1f2c7c68cc11da61c6c78a84dd1f46354c8128d4f0e3a425c5ef8a27157e1c4c4a4918323f64bbc75185170762338c3d689f7152a3ba46ed87c324a24d843df4ce5a6423eec8a190d70f6e1f2c7c68cc10e363c546a990251a9e3b4c38e879f19ca25246f6929123f64bbc8c98d83225a338c26e89e71bb63a8c7d18f7513ee145c6f88e95152a28649fd4ce5a2864c847dd87cb21ae1edc7fe8a271f1a33043cf871d0e363c546a78d53204a3ecc76987131f16442c4f38ce5225e3a6c6f88a19249a2a0c7e68a95210614547308feb1bb24eac7d88081266e1f0a7d8cfbb0f963e34660879f0e263e2c7d84e9b9f76435c3db87cb1f1a330438d8f150e3a1e7c3898f8b1b7e41949038e9b23b2464c0138c9321fe18947918fb1a6b24204934928d0f7d44be7dd914321ae1edc7fe87cb1f1a1c6c78a8d53204a353c38e8e83144e1c4c7c589f720c61f0c9268a831f9a44bc54a8a931f9e443474a8dbf20ca481c74d91d9004e324c87f80631e463ec40429081028a5052672cfbb2642450c7d9910b13ce4a448fd92ef2326360c672906519c63a8c6f88e951bb627dc50c93f915063ada7c6cfbb21ae1edc89987cb0e263e2c7c687c30f3a1b3c71b8dd52421435e3e58ed10eae1e7c97591b8a28f1b3c8a35337a26a42a499b4ed18f863b4486b928d0f7e358c8db8e83282e1f2c83385a31f3e3a0479891351b5e450478991c8a2831f0c9c987bea82f3eec3e18e4b0f6e40fc7699417228211fc38d8f14a82f392c3db8d63282e3a0c8db8ed121ae34ec3e1928d0f7e4c0c3d693671e6243a48088e810b46389c91a8f37256638dc78d813d203242d2959cfbb0f6e4acc93f90ed1e1a1e0c87d53679f761f0c3db91351e5a4acc2d187a3246a49fc79b869b1e2a43b426b9366a4ff1e8c87687830f1249fc663865ea1db1edc3ab90eca46b48d43e14d639f761f0c76890d7251a1efc8db8e4b0f6e40fc3da84cf1ac615048e1930f1e5a168c95990f3246b48d491852b3a5664fa4733530f9f7646dc74190d71da243a4740903f1c964a346b191c30f6e1ed426787c30f7e168c98792318932124491851c39f761f0c3db8ed3228211fc38d8f149da73eec21e842b1e29358e7dd93210f86358c81f87b51da6470c72587b7099e3e8c86a91411f3a435c74191b725ba3a04768928d0f7e168c36784a909924b8c3d68f291d4e4acc7f487bf1e1a343463f8f369e533ca48e090caa5c73eec99090d7236e3a0ca0b8ed11da63cb48088e37207e1ed48e18e4b0f6e133c6b18fa321aa1f0c36784a91fa64b8c8a08e5725ba3a0494687bf0b463c6c63f8f371f761edc3da84cf0eee1c7438d92c91fde48f286acfbb21ae3a0c8db92dd1d0238dc3e18ed1251a1efc2d18e4b0f6e133c36787770ef24de47bc849125c643526b1cfbb236e435c7418ed325ba3a0471b87c31da24a343df85a32386392c81f84f30d9e358c24d93789ac731fc6b14ed38f963b4c67890de9ac73eec6b190f11baa3f6c6be50df9f761f0c76890d7251a1efc2d1903f0ef61de46b18fd321be4c22678cfbb19e23b4c72587b70f6a133c9f484950eee43ba678cfbb1da61f0c27c8ed121ae4a343df8e4b0f6e33043bc918c9da73eec38d914320724c847dd87c3282e3b4486b928d0f7e168c5ef87cb1c961edc3da84cf1da627dc59f8abd207e289c9788dcd1516))) (q (q (ReplayFast.packedGroup 6 0x3b4494687bf0b46412474192830f5233347768cc11c464564a1487ad1c6e3cb49a29067267e3a0484987b51cae406494b90b51cb634d481e941b25a24e847918f1b193639747f392c9072e434c9c88def01824c849758f37222239546808d6f1fde01dc264931f1ec63c7c6c48e4d1cf21982964c7b5252e33347768fdf2592360c9da8773071e43c48698ffb218950a67118dd91bda50a43d891591dc23252a14d42923ba37b471b933d1cde42d47ed8e5b227637646b880871dc23a0c8088e571dda4dba737cee122f150a6a148ee122f150a67708fd31d06388c3d68ded1bb2325401487bf1e5a50a43d88e6f23ba419c92c87b5262a48129b7c7b5237a4a5c9b78fdf24b940b68ee902d1c6e3bba711ce230f623b543da8daf1dc236a49458f0b26b23bbc98190b51fa63f049368ec726ba4db47828e831ab6426c94a906923f21efc89a830f24e2165c6ae4f0b8f86388c3d88ed50f6a3b847638da925164cde99f8e831ae25052711ce230f864cdc9458f8b251a33343df8f0b27323f948ef8e37272633042e98ef29e171f0c99b928b1e1634e494b8f8b251a1efc7a4935923be3f6c6d791332836168c3d4930d27434a5c6668eed1d0644d42e98f0d20364e840418fdf25920e3c9da877321a646cc878530da61a3c2c76887c3266e4a2c666929726b2477ca0d8f8b251a1efc89887a92382168c6d78fdb1d063bb47a4865f1a5a34c46504d2d8f521efc2d19297266e388c69690d31cae34bc8568d831fbe494c74090c505d20bb48444d2da3ea4a5c3df8d2d242a3a043488edb08c232fa696ce231a5a35d46c18fdf232a32fa986c7c31da24cdc7c5928b1e1634e494687bf26b2477c89887a923824a5ca0d91331b5e3f6c8fa8ccd1dda3a0c7a48e23192a3cb4986864d01064cfc74090931cae37a49018ebd21a63f9c6ba9391197e37bc67b8cfb002a3c7c79c4d399a723f82785c7c3266e3e2c945928d0f7e3a0c3da8daf1d8e477c785935926564cf49c94f499c463d243e193371f164a3466687bf1fca477c71b85a319821ea46f94fe58f864cdc7c5928d0f7e33347418e2327323f6c8998fe51a32168c66087a91e1a37cc330930d1a5a3a0490a51f5a3ea3eea8a1d14322e53c7678e8fba9ca339447dd4fc19f823eea78acf151f754c8699091909df73bec7dd524ba4963eea7d7cfaf1f75372e9908dcaa62b13e47dd4ee18e263eea673cce71f7541263898fba9c4b38947dd5211a4223eea9c0d143270146b68d68fbaa07340e48244dab9b563eea952d2a51f753c3e9908f0ea053450c8145251a2864942820d03920813b3681c8ecc9dbb3b747dd525da4ba3eea695cd2b1f754d469a88fbaa5a34c849684d719ae23eea67cd32119f135568a18d549fcb3f947dd4f5ba2863d6a7d2d3211f493f869908fe0a83b50747dd5429a8523eea648cc911f7547be8f78fba9c07380c7dd4e059c0a3eea7dcd3211f714b269648fbaa67f4cfc7dd5357a6424d5a944d14325113b569908ed4a4db49b47dd5261a4c23eea82ed14320b93f767ee8fba9fe73fcc7dd4dc59b8a3eea773cee71f753bce7798fba9d7f4c8475f4ebd9d7a3eea757ceaf1f753a967528fbaa52f133c7dd535d886e3eea69cc43b1f753f9e2798fba999b1c747dd4eed8e363eea89dd13b1f754e269c48fba9bdb37b47dd4e239c463eea689c4f91f7539f627a8fbaa077450c54151b1a2862a1a772d1431515489e2178fba9ce7134c7dd50178a3e3eea8dec5151f7543462768fba9e934bac99091431f764dfc8ac935923be3d2476887c328421edc927912d21a21c6c76a89f7099e506c6d78a93157a1c747d98cc10f52460c8de894925ae41944f38df11d2a287c7148e2d15062a1c7e6904d2806416c71e90391f76450ca15937f22b2477c80b8f490062009481e87c300661efc739922728421edc927912d21a21c6c267941b167e36bc5498abd1d9a3f6c8878ee525e246c45b6913d22022cbc5458b451d9640ec6eb93eea3bf3eec9bf933725163e2c8ef4f499f7645649bf933725163e2c3da8daf1e924d648efd0b51dde3f4c8ef926c9e933eec3e1933726fe1ed4763928b1f163a0c99f8f2d2829456601387aca21f443c99b8f8aa21f1f0c768910f22b24dfc99b928b1e9239f4741928d0f7e168c6898eed0f6e44cc367908526ee35048e4865f20364062776ced123be3842689cfbb26423d24768937f266e4a2c94687bf0b463a0c73e910f22b2344c68d8c4d09f213d42768eed233e33347fe8eef23923f9c69c8fa126ba4a5c815519f9f7613e48ac8d131a361b3c842919f27a13d269bf933725163d2474192831dc23eec9bf928b2549461e8ac875526913b869908fbb221e34ec3da8ed122b236746268ee1230e4c543d68f2d004e3c8a7a4c71b1f75443e9bf933725163e2c88753378e263eea887cfbb1da231348878fa120561f0c38992971c063cb48428fbb1da21f0c3b98c4d221e3e8481592971c0644d47418713215a395c9bf8e050f6a4a343df85a30e361c7473e8cc1266e195432f8d8326da3d246988fd3219244c47978d7b21ee33bc6c584d121a63c8488b8d08a52f3eec38d871326fe424c6109296a66f3eec9c4928d0f7e1dcc2d1871b1d0639f4660871326fe38148568e030f6a44d499b84d30caa33ac7828f491fa643249c292871e5e) (ReplayFast.packedGroup 6 0x2db45ef89491ffa49bc6b28ce918f2442c5138cfd13ea5074a058d8527ba279c9c08ddb152a47b450e89ff1bae36fc76690431d293e167c58e610ee23bb43b98cc11dc247749458f850f861f2c9bf87530f623eb484a85a30b421efc3e092611e2a131c3d68d531b2e06f476b8e8123d2502c7c1941d1b0a37143da90eb03b642043d88ded202e33e27c5cf8b0f8639843b98cc10eee1dc471b8ee125161f2c9bf87b11f5a16845b687c10b462d043df87551f661d4c5ef8eed24c23c543d68e1d1daf1f0c76b8e169c3b36a4945937f13ea4b5c70e8d53204a44f477290411b2e1f0c3d884c7244e30846268c791f0a3a048f48cad283a36143da8a9523da09cc7658cef1bae504482189491e1e4206840935e9f174a5c73087730ee23bb47c58ffd266639f48cb906b0f7d465e9138ee11d0649bc6b287c3098e465a999d2971b5239843bb877119821dcc71b8f8b26663ff451389491ffe31347768ee11d064a9c9bb939d250a3ecc3e0910b273e49a43df8b4124de3594a0589f50f86390c74593dd2702418c78e8dcd143a375c715924d237a3b948d8903b0f6a2a548208e871f9a457c82193f320b61f2c71e8dab1b2e4a8a9cfce610ee21dcc7c5939f237a1ed46da906b0f7d36d67708e831aca457c3e18e810f96131c6da539fa52e39843b88ee11d0641ac3df926f1aca3c743e153339bda405c99990e30f7e0c5c9cf92689fff3b847c58e83198239843b987711c6e195489a900b1d023ffa7c5d2971c46330473087730ee238dc7768ee11d061ec49bf87c31f164a346d79133282a1efc3da8e570b464e4c9348f3b27a244d46a087871d4a39cc80f901b21c632b49bcd379231e43c46768e63098235ec8f08f210ed644ac88e854d0dde34248e74e37a52e47747708e8322f238dc95a93451cb63a047894e618f8643e694b90f9210936a67118abea52f1edc711ce230f961d5c3e18e2326fe1ec43e587a31dc23a0c94b87b51b52398468b9359269243947b28fdb1fba1b849d892291a6a3bbc7e98f991c96338472891fea7631f0c71187cb1dc234f49d853499c464a5c77087b51b523a0c9a487bf0f961f0c72b92951a7a4ec268bce611a2e388c3e587c30f46333488f8f6519824fac6948ef2a23f3b8471187cb0f861e8c88f91dd1a7a46e466086f52359447e7308ee1252e1ed46d48e831c461f2c3e187a326921efc88f8fdb1982451c8168fc7207e46e28a3c7c31c464dfc3d887cb0dc23f742638eed228d39866668e230f9639849158f7b0f1237f46734f7b9dc24a5c3da8da926921efc741922b1a7a4a543e18e230f9633349bf87b1245239843d18f7b1fb639a46608d189cd318fc73491c8a457388c3e593b10f854a5e68b8e831dc2388c3e587c30f4633349a487bf26fe1ec494b91bd0a8248ac7b086251fbe3afc29d8fdd23de3dec6bc9283252a34f48dc4f619c464dfc3d891bd1a2e1f2c3e187a3199a3d8495b8fdd1d7d345e7418ee11c461f2c3e187a3199a4d243df937f0f62345c69d861f20064d443da929723ea46f42a08f61250642a43d690e51fba00a472b8ee70102420494a4e959d2a3ee29a4ce2326fe1ec49a492270f961f0c263934f0d9e1e7482b53499c461f2c3e1903f0eae33049a45389898e1f0a941cee122f1388e71187ad25064e243d88ed10f8645648248cc1199a1ea47eb928b251a1efc9e285a31b5e1ed494b937321fe018c7c993591c624e4c68c918d27a23fcc7868e7d1f2e373c8cf94091f361f029b9d28327121ec46d78a931da21f0c741904925163f5c94687bf278a4dcc4a48b3f0f5233347768cc1249e44b44fb93dd221e2f7c7118c8b1d12419470a8df1143e38b48d88e871b3a36046ca92fb1c3e38a481d8fcd28064bc49759161227a384496b8ee51b063b247659039259e41748229101166641648ae4d9d9b3a493c896938913ee4f743d887c325063b44824928b1fae4a343df93c51292333464590651c2a37c450f8e2d236236bc5498e871d122cfc3d48eed198231348878bdf1c461eb497892eb276242148b0913d1f424b5c772902b1d2a3b2c714904520763f34a019143144e432488193d31aaa4de47ed8527094647248515143a49e44b49c489f727ba1ec43e192831da241249458fd7251a1efc9e28949199a322c8328e151be2287c71691b11b5e2a4c7438eed19821ea48b092d71d2a38a481d8fcd28064bc489e8ee51d9640e482290431b3a3a2459f910f17be450c94492d91c7a3abca1592cf23ad36be3e1904925163f5c94687bf0b463a0c3d48daf1d8e3814a0a8e811ef247229c4d3890f85346668c8d1b1de54e269c4922726ae1ed47708e8322be41ac3df5357a37a4d5a9c4cee1251645e47419283271244ec73e8d1321a242cc9d886cf1b96492c88c87bea167434468990b319963c02859d0d1098e344c770928b1d0648a473e8ed12166506c22a844b21363cd48b391a1222a492c3d18e24a8373b849458e8322f24a0c3da8ec7282943468688ee1251645e49418eed28363bbc9ac93371cae4d0c763906b1bda37647418ee1251645e49b992831c461eb43df90a9005249bc6b28faf0109506e89d8daf28363a943da91bd1fb6508476e8d2b1cca397c9da8e851c92196c4358ef8a5074a0c6b894291d063b848bc90690f6a4a5c8de8fa4a5071ec43e191dd1fae)) (q (ReplayFast.packedGroup 4 0x1f0c36787a921f24df49368ec70f6a2a4c9088bdf20d61ec44fb910f251a1efc59f85a31caa43dc9c18e031a9e33f481290ff1bb63a24928506ba0d646f48cb87be9c971f0c94b8e4b252e3e148c191dd26b23b848bc8ecf0d9e3bb477d93bd27d2258c4a49187210a3ecc94b8da9144e3bb477d8d53204a37347728d4f24da33f46ed8e0f25be28744f38f751be2487c8d8904b1bae2864926903b209a4fcc9f7904120861e7c84b8ee122f248446cb8bdf0f6227dc814910ea3bb4a5c6d48ee11f0a460c4a491dd251634f45ef87c30f964dfc626934f210a1b3c84b8f15230e1ec44fa93d90ea6354c7d993891ffa40949e093bd19fa289c9f48ddb12c63d6a7c2cf851cc21dc477687730eee33047708e830f863f547c687cb1c4648a499b84c71d8e3ddc90887b528425072711ce231f0a3f543d892a528434a5c71187c31f0a3f5494687bf0b463e343e59421198249843d68f8b1cc21dc477687731dc23a0ca0a8daf272649a46488f3b27a2395c3da91351a821f047528e732016406c754937921c53e367c287c31faa33049308e610ee21d547d98d970f624dfc9468f8d0f0e4e3a6cbd2971b523bb477d8d53204a365c3a992d7212e1f0c7ea8c210eee31343b887731dc23a0c91484c720d63dc473b9211265a1efc5a087850f82) (ReplayFast.packedGroup 1 0x199a4a5c7fe92971b52289c7c293591dc245e48ee8ecf1cb63a0c7768e4b0f96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2020000200000001100020000000000000010000000000002000000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020000200000001100020000000000000010000000000002000000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2020000200000001100020000000000000010000000000002000000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 61, 112, 173, 188, 192, 225, 245, 253] 0x2020000200000001100020000000000000010000000000002000000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ false
    have hv : Q7.OrbitH7.ext p d 30 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 96 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 122 ≠ false
    have hv : Q7.OrbitH7.ext p d 122 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
