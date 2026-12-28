import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de33c4784f)) (.fork (leaf 0xd619c31843) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ea1d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xca58d240)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1be35c678c7)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x128820)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x133836))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de3ac738af)) (.fork (leaf 0x102a03) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd95ab248)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xde19c2782f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xba56d236)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x6b056)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf25dd256)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233448851)) (.fork (leaf 0xd219422825) (leaf 0x105603262))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x140850))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd1d9c336)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d639471863)) (.fork (leaf 0xfa1b43284d) (leaf 0x138840))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb255d2b8)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x10d18f) (leaf 0x1478de))) (.fork (.fork (leaf 0xb215429845) (leaf 0xeadce252)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdf5b736c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61ec39863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc357f23c)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4d88b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12e8ac)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c668c9)) (.fork (leaf 0x103163) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ea1d432855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xce595242)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023846c8d1)) (.fork (leaf 0xda1ac3282d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1be36c6b8d3)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e27c4788b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe75c738c)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xd219c32829) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1131a7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c5786f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdc5b1360)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de39c63867)) (.fork (leaf 0xf61dc3a873) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbf57723a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644b889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x109159) (leaf 0x12d82a)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da394668ad)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd5da4246)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21bc2782f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb6565234)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x4e01c)) (.fork (leaf 0x16224446889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee5d53a8)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1d61b435863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac568ab)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19623445883) (leaf 0x144858))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e23a4728c9)) (.fork (leaf 0xf21d439865) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc6d8623e)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2844f897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfcdf23e2)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1c61cc33863) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844f899) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d638c6586b)) (.fork (leaf 0xf21d42a835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x121812)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe37c6789f)) (.fork (leaf 0xe21b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x112a23)) (.fork (leaf 0x15e27c4888f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf61cc35863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de3ac678af)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdb5af24a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1de1bc2782f) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf45e1258)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x10c177) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x123896)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb4561234)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x5)) (.fork (leaf 0x14224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea15429815) (leaf 0xecdd2254)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21a432849) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19226444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c728a9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10813f) (leaf 0xc4d82302)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfbdf025c)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1d432863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1c629451883) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1dc39867) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x122894)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ce394718a3)) (.fork (leaf 0x1da1b43584d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de3ac738e3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x19e27c4780f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1298a2)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21c434867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22a453889) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1161ef)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1cc31853) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc157b2f4)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12620c09803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf85e925a)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124898)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1bc3584f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb8569236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x5b036)) (.fork (leaf 0x340580a012223846010) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf05d9256)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d61bc35863) (leaf 0x114621440))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2444688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe3dc024e)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1d439855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc8589310)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xea1541a815)) (.fork (leaf 0x17e27c4781f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfedf625e)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe619c31843) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x760d419823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ea1d439835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcb58f240)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x11218d) (leaf 0x14585a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x10c17b) (leaf 0x142854))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12581a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x125643484))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbc5712e0)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x72064)) (.fork (leaf 0x16e27c4b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12c8a8)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x720dc1a833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x108177) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x107147) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0xda1942682d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb355f2bc)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x2023e460881)) (.fork (leaf 0x11518f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12a824)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a432849) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xe05b924c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xc3d802fe)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfb5ef25c)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344678cd)) (.fork (leaf 0xd219431825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844f821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21dc39867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xcf597242)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1378be))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c728e3)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x110a1f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe7dc838e)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0xe21a433849) (leaf 0x10e615428))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622a453889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1101ef)) (.fork (leaf 0x12622c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdcdb2362)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61dc39853) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc05792f0)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722844c889) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf75e725a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda19426845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd65a5348)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da39471865)) (.fork (leaf 0xde1ac3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x11b806)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x5602c)) (.fork (leaf 0x1a228448889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12b826)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d61ec3686b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de3ac578ab)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19623c45883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e23a472869)) (.fork (leaf 0xf21d439835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc758730c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12f8ae)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe61ac31823) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4c821) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfa1d42a835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcd593242)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1b235c6a8d3)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe6dc638a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b899)) (.fork (leaf 0xf21a433865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e440879)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de39c678af)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdbdb035e)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021c434831) (leaf 0x13b846))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11d80a)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf55e3258)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 19 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021e43b839) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd4da2246)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d639c71863)) (.fork (leaf 0xe21bc3384f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb5563234)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x7)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeddd4254)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d21a432829) (leaf 0x13583a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x11e23445883) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12789e)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d239c64869)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11f88e)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4d897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfc5f13e0)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 6 1 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca19431825) (leaf 0x131832))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xde1ac1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13866927e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd159b244)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d6394718c3)) (.fork (leaf 0xe21b43282d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb155b2b4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe9dcc252)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646a899)) (.fork (leaf 0xf21a433829) (leaf 0x110619268))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22c454889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023c4768b1)) (.fork (leaf 0x18624c41803) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdedb624c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc31853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11e88c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4d893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf95eb25a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c698c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd85a9248)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13a844))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb956b236)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x6704e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf15db256)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da394668c5)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe45c124e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239454869)) (.fork (leaf 0xea1cc32855) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x120890)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619431823) (leaf 0xff5f725e)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac5586b)) (.fork (leaf 0xea1cc2a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xcad8e240)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de39c678c7)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x10f18d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1288a0)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee35c69897)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x20238440861)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1de3ac7386f)) (.fork (leaf 0x104a07) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd9dac248)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1de1bc3384f) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbbd702de)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x6d05a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12c828)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca19422825) (leaf 0x105e04262))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x106a0b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd259d338)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb2d5e2ba)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x2023fc60881)) (.fork (leaf 0x11018f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xeb5cf252)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d21a433829) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da394568a5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15224444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdfdb824c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61cc29833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xc357f2fc)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfadee25c)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x10a163) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xde19c17827)) (.fork (leaf 0x14227c48821) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ea1d432835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xced96242)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1b43584d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21a433865) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3345688d)) (.fork (leaf 0x1161a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x2022043f861) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdcdb224a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de39c53867)) (.fork (leaf 0x1e61ec3a873) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644b889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12d8aa)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba15426845)) (.fork (leaf 0x1ca2b452825) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4346)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e63ac71863)) (.fork (leaf 0xde1ac3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb6d66234)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x4f01e)) (.fork (leaf 0x16228448889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeedd63aa)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61b43582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17e2ec578ab)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15623c45883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d439855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc758723e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x420740c815)) (.fork (leaf 0x1be2844f81f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12f82e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe61ac31843) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d632c5586b)) (.fork (leaf 0xfa1d432855) (leaf 0x13f84e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x121892)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x116a2b)) (.fork (leaf 0xe21b43582d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3ac678cb)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe6dc6250)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21a433865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xda13425845) (leaf 0xdbdb024a)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3a473867)) (.fork (leaf 0x108a0f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf4de2258)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021e43b859) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1da1b42682d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb4d62234)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x85)) (.fork (leaf 0x16224447889) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d21a432849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x15e2b45582b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1922a444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12781e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d239c72869)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10b13f) (leaf 0x11f80e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfbdf03de)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c64851)) (.fork (leaf 0xca18c22825) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15629c51883) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd0d9a244)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21b43284d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe95cb252)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646a899)) (.fork (leaf 0xf21a433849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722c454889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c4778b1)) (.fork (leaf 0x14624c41803) (leaf 0x143856))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc29833) (leaf 0x13c848))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11e80c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf8dea25a)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc33847) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd7da8248)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac2782f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb8d6a236)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x5d03a)) (.fork (leaf 0x16625c49883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf0dda256)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2444688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe3dc037e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239464869)) (.fork (leaf 0xfa1d439835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x120810)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfedf63ea)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe619c31823) (leaf 0x130830))) (.fork (.fork (leaf 0x760d419813) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf21d432855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xcbd9031e)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1a233c668cb)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13e2444788b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5250)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2bc53827) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021f43d86d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12589a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbcd722e2)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x73066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf3de0258)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x106605262))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10a177) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x123816)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1da1b43284d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11a804)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x20238460881)) (.fork (leaf 0x12223c46889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12a8a4)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21a432829) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x17e2dc578a7)) (.fork (leaf 0x15e2b45588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15226444809) (leaf 0x145683504))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12de54278))) (.fork (.fork (leaf 0x10413f) (leaf 0xc4581300)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c868))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfb5ef3dc)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c66891)) (.fork (leaf 0xda19431825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21dc39837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x122814)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce394718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac728e3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15e27c4780f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x129822)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23646b859)) (.fork (leaf 0xe21a433829) (leaf 0x134838))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722a453889) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x114a27)) (.fork (leaf 0x14622c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf61dc39833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11620c05803)) (.fork (leaf 0x1b22844c889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf7de825a)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce19c31847) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141852))) (.fork (.fork (leaf 0xd214424809) (leaf 0x124818)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1de1bc35867) (leaf 0x12263d272))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb7d68236)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x5702e)) (.fork (leaf 0x1a22c448889) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b8a6)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d61b43582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1722dc5a8b3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689510))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe35bf37c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1d439865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc7d8830e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba1540e815)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfe5f525e)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xea1941a825)) (.fork (leaf 0x1822844f891) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xea1942a835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xcdd94242)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023846e8a1)) (.fork (leaf 0xda1ac3284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e4748d9)) (.fork (leaf 0x15e27c4788b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe75c7250)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646b859)) (.fork (leaf 0xd219c32849) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021fc3b83f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdc5b124a)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de39c638a7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x102159) (leaf 0xf5de4258)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021e42c839) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd55a3246)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e63ac718c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x139842))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb5d64234)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x87)) (.fork (leaf 0x14224446889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xea15422815) (leaf 0xee5d5254)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62b4558a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13623445883) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe25bd24e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1d239c54869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc658523e)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227c4d81f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfcdf225c)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233464851)) (.fork (leaf 0xea1a432825) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd1d9c244)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d6394718a3)) (.fork (leaf 0xe21b42682d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14785e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea5cd252)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1d21e434867) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d22e454889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023c4748d1)) (.fork (leaf 0x18628c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61cc31833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12222408809)) (.fork (leaf 0x17627c4d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12e82c)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de3ac738cf)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd8daa248)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb9d6c236)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x6a054)) (.fork (leaf 0x16e27c4c897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf1ddc256)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19a2b44888d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe45c1380)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3b47586b)) (.fork (leaf 0xea1cc32835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc9d8c240)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26da1d2c87d10c50e8e409881513a90a9615282918522271a1cac7b110050e362158a3708590e2e4de8805150e200a1c3c7830ead0e16493866912921f44488436d937a0db451c837286ef1f64488436d86ee26f21b5c23d0a6104fe09f86331389024e04989b90b9e27021b4c4e913910d9e1a0833d04150d964de8215066a1eac4054355936e056c25a8286865f0d14197435382b610f21a6c9b70c821b1a1a5c2210c4a19bc30e433b83aa26da19cc73f06690cde4038a8310150cd640b881104290cce4de87e9127e200a198c3ff0a3a1392197c34304150cb64dc851d01220912195c103020a084a194c80913790c9e4d883d900fa0322191c39f073a082a18fc82313850c561bd838104250c1e72f8e6e851b0a3465d42fd851a32e217dc28d196d0be61468cb485ef0a34659424384862f3a17ac24317990bc61218bca85df090c5e442e784862f1a0afc15f17810b8e0af8bbe85b3057c5de42d782be2eea16ac15f177105860b08ba285a705845d042d182c22e7a167c16117390b360b08b9a85930a2c5a042c785162cfa15ac28b16790ace1458b3a856309f458f428385062c3a157c28316190a161428b00851f0a1457f427995e20a3c13c8ae2855b0a3c56f42ab935e167a154c9af0b390a9e4d58580854b26b4191414193520502151c86d13850a8618a87a513890a7e3db88d4853b20cc4e1429b936e1b4452b86ce853326c402080c8852f1b54315869a852b183c30889d48527333466782918f762702146ccaf000232c2143c1d1136d0a064a0893f136e01444de427f80fa01ca13dc8af1162084213bc35900be0d82138c5cd138105865cb82211731057e5da8bb702bb05743238649137205844e3415d936e05740af89b90c96271a134cba5141a2e9a121cbc3044a2f12074cb6b01ae2db2005c00b16fa2dac5b6824300160a241458b7d01d22cc45a08b5300162dfc5ad8b6484872d145028b4681d32db45b58b2713fa2ca2005c29101d20a2c5a18289166a0a1c5928283162a09c4134827704f609fc121800b1cda39ac552400b80162aca121c243158109fe13f8aca84f709ec56c427784ee2ba2134c26915f109c61408b0681d30a2c144827d05060a145ab8b59168a2d1c5a08b3116662c9c5948b21161e2c04074827904e22b845718add15a2062456740e995e22bac57680e905190a465ad8b68851f0a3c566821b159d0a3e1388ad0851b17d44d9428b966e088c59c428984fa0a1c591427d85120a2c13e827904e22bcc57a8aed15c22b8c56e8ad1030e2b3a145c28516050a261418b10850f0a1c142828116090a1e1418b12850b2bec0018afc85072c2410e8b0a850309a413e8af684d309dc1348ae684ef09ec13b8ad684f709fc13d8ac884ff09fc1408e6b1cd22a8a140c00b156109fe1218abe84fb09a413c8ae484d309dc1348ad484ef09ec13b8ac684f709ec13e8e691cce2a8213ec00b155d09ee1218abc84f309a41388ad284d309dc1348ac484ef09dc13c8e671cca2a7a13cc00b155909de1218aba84e309a4561827104ee398c7308a9a84ef002c554427184862ada134c26904e239947318a9c84e3002c55542699572090e4d68ab4801726a4553400980122944005423f8012293c005423d8012293400542398012292c00542378012290c0054007801228c40054005800a27940034225800a278c0034223800a27840034003800a277c00340018002277400142218002276c001421d80022764001421b8002275c0014215935e26ac4e84213935a26a44e74211935626bc4e6420b935226b44e542098016269c0044207801626940044205933a002a0ffc98b001507ee4ad800a839f223c00541cd8f8e001a0e5c79b001506ee32e8006836b195c00341af8caa001a0d6c5d1000d06962dd8002834716d4003419f8b62001a0cec5ad000d065e2d58006832b16a400341938b4e001a0c7c5750005062e2b98002831315bc00141878ada000a0c1c0070ad600120bdc0070ace00120bac0070aca00120b9c0070ac600120b8c0070ac200120b7c0030abe00020b6c0030aba00020b5c0030ab600020b4c0030ab200020b3c0030aae00020b2c0030aaa00020b1c54d0011052e2a58008828f151c004412d8a5e0022092c52b0011048e266800882430ce4002411f866e001208ec3350009046e199800482330cc40024113865e0012086c32d000903f6195800481cb0ca400240e1864e001206fc2f90001037617a800081b70bc400440c585de0022060c175000902fe0b98004817b05c400240bb82de001205cc16d000902d60b58004815b05a400240ab82ce0012054c1650009029e0b18004814b048400040a3823e0002050c0ad0009027e0558004813b02a4002409b814e001204cc0a50009025e0518004812b0284002408d813e0012038c09d000901be04d800480db01c4000406b80de0002033c06b00010196033800480c70194002406180c6001202fc0610009017602f800480b70174002405980b60012016c059000900ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x74c4db41c7838e26d2323c1c1136901a60018068837b06f44da461f838626d20e2c1c5136918760ae89af0c990bce110861c849309244dc424b849626e2123c2471371001e00382f2849b09344dc437186e226f230dc8bd1389186645f89c48c2f1a644da46158d2626d2308c69b1369183e34a89b48c0b23044e24603847e266a1bcc37913790dbe1b789bc8c0325844e44009801226822ffc75b137517f645b89c481f703ec4d940f981f226ca273c4e7139117ee30089b28bef18144d945f58bf626ca2f9c603136517c62fe89b28bdf1d744dd45e58bfe26ca2a8c75713750b463a989ba856b00242a8428585a20ad45c58b8d17062e045ad89b1021626cc5b58b7116be0a145a28b470b9b17944e142b5856a2dac2e689b116b62d7c1428b45016e2d1a2f6cd7109c235ca2ecc9bb0eaa29cc3ac41bf837e26d22ebc3470692082a2eac9b70322055414345d3980e1b6c60440ff81fe26ca2bbc21b0fa6164c2bb45d192822454544890c8b03160457742b5856a2dd2208c4111c65173e2088e308b9b0ad45bb408981122c6a0e8c1d1165516f649a89148b7700f4032835a8b73383470785b70986271a2dbce0d1286383a1c1cd210706348a2dacc570e6a31622d9cd71109235ca2d8cc570e6e31622d7c35902260d6a2d6c005042516ae64a82e1192516a66328c6718ae31646258a2f1885169e69088191a45168638f89b88b3f26c406489ff018d16763c18752897b178c3a944b7897a26f44a784b7138d166e0ad84448b330d844f4835c8b0b014c2cc89b28ad7248c2b541d983b226da27bc9c50622143c213444d936203444f480cc8883271418884fd084d0f1625d817f090d0e3e337867704210b864dd838f05c21e1c4db438f8f1626ca1bac5cb0bf50b1e22689c8856326dc32284f6851704f42884289878a21244df427d86ea26f2134c6870d120842121c9c507ea123c21341618882271a0afc21b0aed04fe341867b042104f609e813f136903a6417882b04210356690838f1a45030e4e18a8f10c5002e13485850486057c1418bb302c20b1c158800b04fa0a241458b9317022e545a28b5b01aa2d145c08b17018626c206acb1f166603a45a38b4517062e045938b2901aa17b44d940e996822cbc59f8b5516ca03a45bc42b185622d3c5ad8b62858f2d6c1638b6516f6002c5ca45858ade2f72134cbf117de16145ef826917c116161418baf05c60bd4169c56f17b50a0e1698585056a2dec14182c716cd16165c882b516ea2dac5b68b8f1706281c5c042b585062d6c5b1428584f22d2a141c27905622d4213cc2b50b0a166c14182850b0209e22cdc089163916160e88b2c8b0316142c089b315d616645764585937a16142c089b315da165c5754585936e2bb402b8aea8b032bac0298aec8aeb32840038ca28ae7336c0028cdc8a0b270c67487ef19d513b64e18da109da367a280c5050a02271470189331c0914164da8e0309563812280ce03094e3812208c4111c5e14147164411938a104471785011c59104620889c88ae3393c11f8e508593395c0048e58858f0ac45aa82c903a20a2459842b1858e15c404482b08ae307445974089962e26c40448b188adf2f444dd868b17a50a4e4e0856f199e33341498321138d15be4de8ccd0f72333a122c245137109d64db81e3008a0cea0eacc5704ea31620e8cb2701262ca2054c9b703a202a40ea456d842a088c109456b922a2a2c48745699bce11646f445678aca1d041d145658e861d1c19a456387360e4c109424f849e26e22b0c90f14ea245a280c5010abf14144e244eb89d627222aec7830bf5156e44e889f0421156634b89b48aaf19d44dd450592ca14144e4411f86c209dc4e2842f084e047c05d8212857b1db415e89b48aab122424989d2846327e41184553936a05fc4da813503be07122a7c255026a08ca2a6c03f1369152e0ac824480ab1f843f3821080a7015402989b687ef271424883f7084d151e22784510425150e206840b0415122e245849513a5150640f8821042906b64d985ff035a17ea29ec9c701560304221453b862a0d6a29bc8b9138914d612a824c8a63091412580ab0a5f095c109452d8eda26c41ec852b810e0322294cde711d637a2293c9210fae243a288c22d13ea08c2283c137071913de36389b680ab01542cd89bc81cb26dc4de845b097610641b781d101ca02a410944f58faa0842208ce2d1c5e10444b489be89db21ec4e044e990962752270c85910a6085226eca1103ad134e45588a904210dce1b989bc899b303461144bf98ae096c62c44af937619943ae44ad936e076c509833a8943189c30e449f9c2e08e470c427187ea13ba080c1011365024e04982711365126e6a18d56891b36ac11b8dac88df252448c44579c72115a234ca4109d9119639489b888bb0fd4273432589960c9222dc9bd09760dca1f8c3f11c85115e1f88e40884b10944df445591ca238c4ea4453910e2702226c4ef144e1392225c8db138d10e63008a550c0510ce281820109d510ae37d861c87af26041eb4425876e28dc1dc441d9292244220cc9b709760cea20bcde708a637a220ac9b50d4a1ac434b44119c5a144471743f9901a295c40543f390aa27521f8ce3d047a38fa1f5c9270fa219cc48843d78c8a1c7a1eac7b104210f3e3398914875719a448c41db83b6) (ReplayFast.packedGroup 6 0x85419a87ad0cb11e1e4e286050c321e8c3178214839b18640e685368ef7219c43784548ef3225c44c82108edf1d94339875e8bdf05fc4da87650aae17ba2dfc5bf0e621d762328a6b0d291d6e47388e904291d66170865e8eaf26d40f1803d038113764db84dd06751d563398923123114ae4d882bb0a5510ce21989c88ea71dfc4dc47518432085c1054037806e1cb23a7c2e105a11d360c082d0858b0b1432f474b82aa19323a0c407080a082a39fc9b5094a04ec0de8a17037d1cde0ef81e304251cce04383b28e5b0c4425283588ad719cc2b54729806a06642674727810e26fa1edc86d07b626fa392c9bb0cca1d942ff46cb937619f42f482d08d9326c406889f701951b1e04186608d7b371c6ee46b19b8e3762178cdbb1b2e0bc2352cd751b0d1a8e6a58d668d43352c6b046519a4e34ea149c2931a2116ae67d8d108aeb33ec68b45058aea14122d2cc5d18e5168e62e8c788b03127c62345739862311a2b8cc3118990e6e1cd8c22859b0b345ff456f97ca2ffa2b6c2cd17f1148e5f28bf885ef0bdc3658d7685ef0bdc3648d6285ef0bdc3638d4c85ef0b3c35e8d3c859f0ab42d58d28855b0a4c2b98d1285270a4c15682cf05ee3312149c29319f90ab629182ad0d62322a291c5010d4a31d2280c4cb0d46317a265c49f0d42312224fc49f0b0230ca24fc39b0ae230921cdc2e70ade303a173c2cd05ce2fea13fc21d00260c8c13f42cd85aa0b345f3402f801e003410d804d06ce00ba1c9c39b103620741c9856c885719e444c82210c8218a42154453911616921f3c9570ca10f464ca895485db26542d142eb85da0baa13cc3e707a1051626581448287148c0a141d184f22dc40e8850117110b5613c82d5093e2dca208c45308211b3636684108e4737946fa47219bc637d238fcde51be51c4e6f18df28e2337046e9470f9b823742386cd8f05f51c2e6b78d828e0f35b46c146f99ade360237bcd6d1b011bc66a18d588ddf347469946ed9a3e34ca374cd1f1a691b961778d06851b31fc14646e199020a3236fcc5518d11b766298c688daf315463546d3985630f2005c00b18351b460058c1884f31b4413c8b4c8da32d245b042c99c8e0b2217ace4505910b8e7238e4a85a7391472542838506300a147c2831801002e141800b18090a161478be885071b4416982f505c60a141418bb08da30a3c5f646cf851e2faa164ce4905910fc671d83f0882338a420845cf9c4a173a229ce0108a51b366ff845285fb37f417e44ed9bf60bf217dcd9d05f50be66cd82f8891b366424684ed1b4912362468db08d97357c364cd490d8f34e435ecd250b57343c2b9c29319f10bbe66582ee85b3332416c42d7998e0b5a282ccc3059d0a4e17b85050ae633041498cd08ae715cc66f45058a0a33b2146cc9105190ace64782b2855f3234157457599120ab217bc6b105ee15d464385ab192d15d62ba8ca48d6331c4352cc5b0d473114350cc2f0b0330842b8cc0b0adf2fdc173c2cd17c50b565c381d0859b14042b782e705aa2ea45c282cc8adf15bc5ea450196de127e5a48b5c81132b74044430795b60222164c307059215c472a42c985923972183c307093e15c4729449f8592396a229c4531c2a14047054453893e387a17ec2fd1c26140470442fd893e387217dc2fb09da36a217dc48d1b690be617c84ed1b4d0be62468db285e30bc42768da285e312346d742ef85de0bc41498cd885e315cc67342ef8a0a33d216cc2d905de0a4c66b42ef8ae6339216cc50519e50b5e16b82d90526335216cc57319c50b5e2828cf0859f0b3c16b829319a50b5e2b98ce0859f1414677428d851a0b3c2d58c9e859f15d465642b385fa0acc2d58c9c856715d465542af85f60abc2d58c9a855f15d465442ad85f20ab42d58c98855b15d4653428f851e0bc41428bad05b10a3e2b78bd883a3074417782d7059e2eaa0e8c56f17ad022615981d101120abc14782ad0b010f9602089b0854736546c982a31b260f6c6ca42a3854626fa0d5c45313660f944de8883138106a60d481ab017a14ea298c5311371049e110819102aa049a34dc9bb0f0612f2039c21d016202440394633936a248c319869a8463095409a82310a9d09c64e484fd04e1128611084a08a0f271422885068a6b26e40a78534852f0a5c4da433185c21e5a172c2e105c9070e19889c8838326d40e08a0903850e361c689c487f30fe44de40af844602ba34ec6cb136d139627289c889df13bc4e4443d887a271a34cc72713711a5e39189b88d2b1c944dc46938e4226e2348c6cd136d1a3e36789b68d1b1a744da43b3876626fa345c8bb13891a0e46b89c68cef237c4e3467591b2271a337c23d132119ae46a89c68cc723744e34549900626f211fc23f0a91198606689b08cbf1d644dd465d8eaa26ea32dc84513810bfe00082fe866f0cdc4de4659901a26f232bc80b1379195640289bc8ca7201c4de464f90c6270a213c42713891936110812687630ec44df43b5876a26fa1dbc3b7137d0eee1dd89be87d308dc1f443b9877226fa325c2250cc1192610e8072818f031c4d840d181a226c2064c0c91361032e06589b0819f033c4d844cf843600ba0ebc1d7136d10be21789c4885310a44e2442d885a271221fc43f138d111e22389c6888b11144e344438886271a0bbc22502ed08e611c84ce83a7))) (q (ReplayFast.packedGroup 6 0x16ec109495f917637323b4c7650ed206fe4da8185037d257625d8286925b1d9c49686028e4f21a4393894e92b728cc1db415982b205824abc9c7096a10f24aac9c7096a1112230c46111d6271a07dc5e90bce084207cc0f913fe03ea3cac1910f29253e1ed8869076d24a64dd85e91251250e4df83bb13ee0ed2494c16902ca24a44dd45a18efe168222dc05108b503964db80e5137a26dc02484bb06e6019420c41bf936a125c0df493390ba000c10946cb8d9626ea11bc23713a524a63b2879d0cb9237e46f89b6837f00fc0df453b867e14ea492c03b110d20260228212823f2714188811e8bd717ac40480ce849326e412689fb0491244e4db81d713da0762480c5eb101222c247ec12f11f70aec11540e580a2039247bc3d90f8123ce472835a819f26c401d83d9019d23461ec88d091e326ec37f87650bb10eae4a087d9075523be160822a8edb1db4063803b136123b6332838691cb00ec10948e387b621a41d948d791ae26ea470c5eb10120342065c5eb1012032a46fc04511bb0b6c14348db8cca184246cc5e313651b2e3be86ca9013178c40489b091af1df439240cb93621d943b489b50072032a46ac7650ed2191a0a6c14d030a19322e6c305041502de05b85cd136507e668589bd1a5634b42d38cf70b5507de6038c0903ee07e410948d18622123c1ac48cf837e02d432348cd9366179452c85f2817308ac05c822e91930c2c1b04107820e04244e947b98242084a2c2c9b50c62248c307445d939213f422e405780ae16144de43218f720c844de42d583a20b544248b6a918b0d5c51e835e8f93140c1d943878bc60e1a386c9b702a2077c0eb45b9844a0852142c5b717ea26dc4da8be110220a145fe8c10860f0c1c3e442a385461c32178c5b905460bc2246c2a309191b3e2db86ce8a0b1f5428242d78faa0b5a280c5b70112140463c42d98faa0b62372c7d50dc90a3e2db828e918316dc14242cd811216dc16642838b6e0a0a156c5b70faa02241564293811216dc3ea82928b0316dc0448580899716dc04484ca859f02242db87d5059e34ea2b6c0890b6e15b245fc0890b6e1404639439b8b6e02241cd42e78b6e022417342d58b6e022416a41d18b6e02240e8449f8b6e022424f8c4c8da7002c36946cd860e1b32208c30708210bf618382fc89db0c1c27647118b721c42387c5b90e1d0be615182f885f70a8c6c882fa917b16e46de48bb8b7236fa45cc1590c9916762ce89ba916f056c1264749897e31923a2c7490e8a0852459c7e3137922c606789e70cc122be25a8157050d22b608c82128ab326d43468a630ab1229e0e98a1d03b51cfe4da803f05761cfa452cd210726348a451c0350f2122864de8595129a152244bcc5704e6316244ac38100760d7a448cdef1be214a46eb8dda911f379c42e8de8911b02242db82e7099a0e6c2e98bf491170d6c444c37d06fe274a443c9b1019627d406745798b0e15e40af452b936200fc1ec852a9107056c0ec480b8a1e202a43fc3831a5520b61838de1105a1c8c20884ed10f70fc42e7845710d9118e4758463138d21ae49089168da3021c4d8400b8b6e1b4443d8bf30f9621ac005487b851e002a3e5c81117bd16e66db84091b7116de5d2813d174d0c1e2dc89bd0b6e271c70787cb1075022604483e5060d21b672682c890d70a1414145e18bc2163c3cd48658ba62f82431c4b30879217e09d81be90bb23f447d8214898b131425a891090b70f4c1ee89d29097084409f85e10b1e057a424cb8302162e02422c5dd0bc20842026c04d1089211e4a48548908b00cc26741898312061c2fa48418bf606542fa483f896a121a403c921100d20ee4a489b68757249c1d548398f6e238231cc3090c1518ae4de89490b2a1522305c31d05fd1826305860913a90a6e4db86d50c720a6a1c4c38904250a5e4da86d50c560a5c529868c905f1b5410a482d9bde37c420b8dd51bb5202e043880a9057301c0f88c08904f315c39c8c58904b174c5fa85228a17142c11f41d196b60742410cd2b103f33fc68a46e7980e1b9c60448159bce23f46f4405b8cc2016c0644811980e079c60447d38fa626f20b0c9c702c228e4222480f9b92376a403c9c5124e129c40389b4901b30b461a480b827608aa404c10513651cee62b873b18b1201e09d842c836b1a540da85a0900b249c4874803898a26da329c08f015d0ca64de865315020ca23ffc04503a51fee2ca89b28f7726e439787ba8fe72e0c5c087e98222045c10947e785e608423f0cd691af901d603a86488fab32f41508cbe833f183c0cf86108fa71edc49f86588f9b0a2410947cb9c1a131470747c98d9a13b41f885cf05a6115c17a47c7986a312a3e2c9b3110226cc2e585950be915ee2bd815e8bef17dc52d85e48f87271449088930ebd1e1e28184e68abf26e432285cb13021682289c5130abd1d7e4e2875b0f0d16fe2df89b886271d943ce875e85430a8418989be896f12dc25d85488f83125c01f83588f7f0924508824a8f7b084433e815e8f7718f434c47ab8eca1ea6332875e8f4f26d42d787370c8d1e961688a6f0cbd19f633e867904211e860c2820a8f3f27144ea84551256186a3cec6710cda08423cdc57d02bd1e5e019852a881322cc4e48409115a271a3cac1570c991e4e33f894912191e461ad8a3506bd1e3e33684a08f17) (q (ReplayFast.packedGroup 6 0x90e4e28311048506360c687a0947316942824063842600ec0314a37938a0c4427e842e946b25844d9426198ae098462c4a339362020c1ec88b085cf28bc4d98b6d10920b9a518c9c11522196a127c52f049d0b5616a8a2f968a02dc5a34a2d986e312c5094a2990462702512c8031a311f7627e83f508ba28ac27747d78fae1f7410847db827627fa331c6fb0dfa08422f0c7db0bc10bce34382f28897112c54286628abf26e43c6855e80db26c4082806c944734842b18d22943f0abc6308c768b7334842dc8d22943b02f41094a1b8262109a04dc3b301360eea157c613055d141630985048567184c15946e18c261b82146c61305190ab630982ac8527184c14942cf8c260b3a364c3d9137d13e627984f913e908fe27c823e80db26c401c86c880d701ac03682448893056c2244a19913e274245ac5b31ab9203663285a90b6a2032287c89f0ad5118e287822a88c311842318212894f129c45a8409084d1a464db858d0d211bae60386eb18112076690881d1a45284e25f8c609267118c49949a5833e269430847c58f8a1e344d944fb89f608fa508c7e50b261522335c9c70cd62a54341472b8de6235a1c4c78d0c8a1caa06acd211a4603541c4468d8d1a294c30847638ec61dac4ea469d8b1a1b6434e4a0f800a0852499c4611265283605d842e940f171c2fa49a38102268a431c863138d096612c825313a52816261893f06a503fe04780fe93df26e412a815304910de64de837913de09f23b0c7610eea17fa2a0cd210a82348a501c5e704d122ee4e384c106a512ae25384ab138a248c4da4613990a0b04641428391760a0c2648bfc85070a0c60a44c9980e30245fa8a2317e5130e26484c3137a24fc4e345fd8bfa2a5429b460d8c1a184c10a4a0183fa100c45c49ff810e0aec1158a25045121062e5884081fb038407e83b893fb048408d83b8929f21a41ed894f02320eca18cc31905fd27ee4da87650b090d4e4e3851d06a527e63ec88931282248448c478793920c8c3c3404d831a01324fbc9b107b200fc2cf427f92c209fa345c9c50d1629f430c45db8bb6177c10849f583ca07844e949f393822a3432d49ed842614bc04289eb812e26a403780ae93d32f842b789b51822304c4088bf30a450ac64db8595056121366bc8d7b0b66357435043f3909a0fca02bc9b50daa18b4308405380ae014c4d94291852227024f2c281050d278e043822a856326dc3c682b0930f37ac17e49799066270a4b2cc5704de31624a8c9bf077227e41dd488b8efe0b4236fc96d0cdd1b5e36f86d718ae31646278c43145e3102388c7ed121d07fe29b81ff0c351c3e2aa888a88ab271422a89d512da1a2a151c2a30e210bee17d871085af0bec38742af855e0b5a147c28f182922ee1418c168e2322ec38842ef9176373a16cc2d90faa0bbc68448af85b23412401c2d91a050be66c682f88993130c4e38941099226da28fc9c1130e147c4dc44c3898626f44a8880285830b044d848a78e7a270a3c5c78b13791c0638086730eca1972399c16902ca1fb44bc46538042194a14fc29f138d199e4df850f0e650536094814c8bc3199c2f0404d8166013231cc191115d0fbe1f786388e530d14394459b938e14742cd427f801a09fa305c3470c150cf6202833c8b73206c2b1881d0b7115de2be85768ad3379c6f4856912c91e5620187948f4b229c4db466d8f4a26ea312c6fb0c4a19b4179456f8d9e15ba363c6c713612786110820a93bf14744dc49dd8fda1fac10849db9392150c273460b8802182a4eccd8b05f1275e02784ce93a318a417947af938e239c3d786748d231b6434843fb87f60ff410540b7816e26c24e7c55b0ac12736151870e934326ec3be87ed0cfe26aa1ccc529138d0e5e1cb839913a5165e173839b099a20445f941a7892e22241ae4143934227042d989be80af015c2cb89b68203050c0d340ff936603fc4f7810080df01bc046822e93971f7c3f289a6935f224c49f8754917b35e4246c8bd1b1212324d6c9bb004200642a8865d05c229ec298808f137126ae4d382d091eb23d46f447bf8f7e26e24d4c09b014208ba04bc097013a08ba417c6d9105d269e3828703042126960dd82149347008400f80190a5e194a4d0cd71079635ca448c021003e1fcc4d8486d938a370c6e48de10e461b341f8886d08ae173c44884ec933f26444e1499d9322270a15ec9bb057a266e2a88a7b0cb926664c889c2873334841cc8d22872f348c1cb8d20932f348451f8d228d4b1a941784995937619943be85fe9327270c4c8c8371381263e4e984b103ca0cea4c6c9bb0aa219741708a7b049513d63ed84f4931717a42f384d2931326cc43e85f492ff1a1c455890c866726f43db833292f726d40e389eb038911464e3845102a6058214fc93f053d22c645889b092f3250409f890c92eb26e462085b512e3312c63042d593622d6c16a46538656194a297c2550a5d25ae4d8803f0576031a21ec43d021a11121ebc3d713711cf64188835042116c662b8c590b621cf44ea433d873a0c1419e860a92d300d41ac45a998ce16a46208c4a92cf20cc4e14439887226ca413c8270e7608524b2c45f13a515de33385768e8b0b041c3c38713750c8662b874518b10a46190829086bb0d74519835a80c7123c29d405f80be018c0634961816202cc10545bb8b5e) (ReplayFast.packedGroup 6 0x11e0238068957330b461a8571157129ae6b58d7c917f30b42658a3914d222fa0fac2190659001e0fa8006926700840478530865b26e416d832c8ea7379c4998de8864f0cf4193820a8dc302dc101875284ff004c00a827e8acb22ac37d856485b31b8416c428d851a0b62372c6e10dc90fc614686e485c70fc417142d387e20b4a378ca6b0de12b1e5358d5494e329ac6a9428f851e29c2141c28314e10ace63e82b294db304c5364ac5958a2722445c88b13752a1e3398a86909727744254a8384061972066c2c10199284656389ba897b12f44dd49a1950626ea36ac6d513691f763ee89c8920328444de48858fd62682395c9011361194e00f8652881f1024207413187fa04c231bc8990c6d1bd637a8884805f02cc017444b8896271a201c72b13750536201814c8c7318e44db4a638e062264321878e828304f40a042a980a60aa2315c62b14c5293e0508a4e95a300e42d2c10503c6011403445058b4a1412567c67f158d0f5e4dc87050b921df41eb49ff8a0627fa509c643062d16865c18b8114261fca18bc9b90b96168217fc31705fd1e66160865c853f271c321829e80ef022c03b43318f320cc2566c17d02f2082a45fc8bf0a092b2e3f1890c95930914046824c801325f40044ac78efa1bcc1684a2d98c2168a315c62b145914066ad8d64855f14041574ac589fa0c8c1674567937a1edc2b34ac38462140c4f641bb83761a0a55bc4cd0ae116962c084bf0b49279e18a835e8faf224c4e2461f8fae2a5a0e2c1c513ce187a142c28514d927a64f48a6c94eb34b453a47d792421a1c34487d7156d2b0654b8aad8bce2772505ccff157518ae5568c60885f26f443e862a885327142178a0b0851222e2ed888a8f7716fc3dd8214955b16d46214a8f955a1412509c0050c191eb64e388e70f5a19da098c179026120b650989b888d711ac21747239bbe20b43918dc91b8a14a45474abf8fc62a5a25ec77f09792a260f08a88957b0bbc6ef42ab80a60aaa556c6510b4918de37a8636903b33dc4de8d0d07061dc23d9c7b3137913c66908d23103a13c23d9c13f0f6622824cbcbe1136a26dc5fa8811155907e653a899703f12aee68a8aae9573298c25f8c60956f156c48b4ab598f60aca230cde708c237a2559cc1114d92a5e4888a9712192ac61bd88c8955f34ac53a4aad8a461332555c20d041e082a3f7c7ef138521ae3e8886a8e5f18f4474862f0e5e192a504c22d141208ba554c4cd186d129e25389108ca313342b945b98b5616e43284aa79a023452552c48d19fe35e468a8d65154734ac53a8d4e9037206c53a4aa18b9e00144134a63986e298a54fc2af186e31dc531cc4112ea312c5314a9d9aca22f254dcc77055d2a562668c37189501de03b8648846b14bc11a4a8f9bde13b443d4a8d89562452410c82114e911b6235846d042521ae449893f10d50a6e4db877d05352a2e6f3885d1bd11b5636a862d0c2d1a7634e89b695130ae432346378c862742310c04b01661ca22b2c6210c6e0bca098c21702610ce62b2833889f70bb42c1402f806a00ba1efc2bf07be13ea543c20305a110562be84150f352a16320862495071e0c2ce8a790aa10a4e14983830ca11dc62d586508c071dc430140f981f226ca540c7d91231159e02a856684cb315c1328c58869719041a540098f0a002253fc08f042529f64da86691246015a53bc97313a928be4dd86730cb928064498754930f080c32e48219a1a26f467b838310410a7e14f89c6910b19ec31f8a1890ff164c0af47498e26257c3a4409f813e084a436c9210fa2246240dcd0d137a340468a887e8fab221400447499bbe372439acdef1bb6261c43d4613825e28022e7cc5704e6316214fc981053d16de11182148087190c25040318062010a2cbc2930ca113c640d821489df2724278851509dd115e2e7845685ef12e444442f18e9228bc2cb40898e6a28bc3a4861305e21f5404485b705ee361a3a5c74b10d920b63a5882c911b1d24517888c860f1d2c18346518e6a1942280ca2f0e921402378c7350de1126e39a849a859b28bc1664293945e1d241494581945e1d242c044cb945e1d24265456d945e15b245fca2f0e9222fa1cdca2f0e920e6a0e8ca2f03a113363a484cc893f1d24517849e8da71d24369400b8e92002c6158c3e87e31d2c1f844578e96115a53ac7351a7d29c63a48c2894db1d246134a6b8e6a3502515c2691231159e4de88810b22152219cc56706720e8a021c043099d0b3e4e484ef1456139a156c7490e6a28bc156865114860b3a43dc74b082221ea534c4bf18811d4e100875305a12176230822310b9298e6318c2d0ae529864918673121d296e43e8a598fc6193a52bc749145e15b426687cb073515ee2c3857a8b47168c1574a558956243a529c053050d294651d83568603084c18a830106bd118e0998462949f0484526c0c10425292e3bf86f30edd12b601680610959291625283569487342c4cb8d0c8e9727043a589c71c6a260c71b474b9c6a147c71b47359a6e26444e145a998a216a222dc45b1379099639a8265137109ce139826f04251a163428181136d04c6098874a8e9330741018c1e8e1326e46218c4f0e91080e4dd8709040626e2520c03d07020d7251fc03d0a7528f64af8dde92d31f7c3f2821087cb0f941ac47a187b225a22e8c67f0ba1)))) (q (q (ReplayFast.packedGroup 6 0x40c3634bb993fa03f4221431986060c625dbc3050c15159e4de893f0acd2ed624b835c97432e844e3434186f60d7c1ab87ef068212ac5a78ba2965b13740ec804916590946050809504a101660ec8059050d2ece4e185e310fa030a5d8c55114f20b42413c9b5057604ec4138a1703792d3e5a78910975f1ae45d6ca1703a52eae0ae82869753248c01f89b48c0f02dc295410b8bea042c3034825904a27a25d3c9b50cca015a127c24f13712e9641989c89623146c588407380fa01ca5d1c9c70e822e8618d88ba973f021450448058ce620125cecd6b0e16273438986cd0592115c2768b9b9bde377c4af89d9173314046bf42cf8a26258c1674b97924215825cacab30ba627a2340c68113752e4e5bd8229017a02ac3d24b91909e215c4ea4159938e14740ac4b4d91262d32581c9bd16060dec2cc4b8f8b66351a59fc9c7167e084a5c6c9b90a5e084c28880a704912e2e4dd86ff0e492e261578a9a970f225c0fb4b85810e26c21cac87507292e066bd848c8da30b04368822a96ff26c4182830b12c2084c19580ce96fb0b6c07f4b7b814e02d43d2453192b60ecc08c8213003202542984b7993620f6401a859e96ef270c41989c096eb082c184842684e70c2c1394b7384260c5418d8378969702145a58a08947f125c00c801b147d2b8e571821293c70aec4f14b71936e1cdc109815112252dbe04c8b4a96d326c40ef873706562d9e04188b096cb09fc593c5d7164d2d8e0ef814f03b101d604580749437286c4e24b61880626e2438c8710c9d194e329825f04c6274a5afc02d018d2d76020859e96b326dc0bf84bb0a152d5e4d882bb0072167a3f3c6410fcd2d5615d852f13d604d42884b41968227225a9c9b7097601442ea4b5185821d944fb89b489470f742514b4f9532243a5a6c9411229256e4df895b07692d2e4df80a112b625a2412c6cf136e2fd45fe8824901b30d43848c5110192b7e4e3894d15bd2d264de88750fc61edc2a44969814202641da462b8582080c32e449f92d2270a157c2d50d9e2ff45598c37093e18ac1574a89951226d243dcdef09da21ea14bc9b50cca0a5a55cc9b703b210f439b4a4b9246243a47dc823138507160e289b480f701ec47d495793662db4424856c90570ffc4ab474d8de6292c3a689b48a6f0034191807f0c9107de6038c0903ee26d42e989b7105614da534c0a7016a244a413c8271369142e0f1804909b9128e251850a899b26c404382bb13ed132e5ad89b113662db442488be855f0b543678bfd1566148c2668ab9185a132c1578a690b452d1e101866c968b15fc2ac45a192ca16825a1c18d092e121a5a0c51d06d12cfe2a3831b088d2cf609c89ea91f704ec47d4b3b90462702099c1330a212836506842680ef082c555896100ed1ae617086b881bf037c05f44cf8166133a34bc14f0d2d2ce60ad89b8966f178c5254b3589361bda599c2030cb91226244837f0b310f7e29983de835706ac0614b319382208c4e14b2f95561e1a32dc5c10cb52cb60a78212965705fc594c73703b92c9e026820a964b1d9431886108bab0b6c2ea42b58a360f8c15a4b238db2185a590c9b9134e0c5a312c6430c491556444855506c126964d2861894bf277450049eb8a5e27ac10945f18be6297c2f84b1f938e056c4aa4b1d817e082c02783548a6f07b4109445f84aa117a1b9c04906e5117e12b806288b3248c44d8536828b05140a041eb88be11644e941e983d607a44e9425993a6096415b822e963702ec1144b1984ba22224b4c87d12d2030a58bc2db06a92bfe43c85e315f2030c37d89dc8bdf178c379877f0bdd02fe0cc8afe815b02b405f89128d73057435c8286962b1d942ff4b1393720b6c5834825904a1f2c5594a7b8ec61dcc2ff43e982120fa234bc1ed0f491a4e349869714f626e247ac8f51bcd2c4628b8554961f02040684b0d938a18b4474861a93d702044f54b0b8af208424d7c7e3135d297608c852e8f3f29744b441ff83fe1e7a584c20d041e175a583c9b90a3a056c12244498a3a112245bc9b90a3a22da582c7650cc619724b8cc3512e22a6a249c49707890f7e24983de904b15bc559882514d90dc63bf837482270b0406340ff9366040c07f40e181c2044c1b8413984aa04e2581c0e102260de2580c0dd04152bfe0c8820a827304e42884afd8dfe1d9457c4afb8fa228ae490889314552be632e8a5f0bfd2bde63082b295eb10244864a139372260450944fb89f60aaa4c4c2d513112bce1348abe8ebb1d744dc4a5b94b6270a578c9a904250b9e4d88b5b05cd2bbe69786f0957722fc2c08aba95db169c67b4abb8b6a28e24c4c56f1565129e253890c8a830354111854090bf26f468683831575209e15d885e8ff71fec4c442e3904e000c2e742c985c60b22575c7d9122112de02984b69143080c37f84e4910326f43db888111412ba62ca81ac8cf31e0c33c867d0bb6281a573cd7905f12b964578d1895c700e40e04073843201ca11fc2c3047d297610e85428fcf19f43f3446594ba1192309c5e70ab506160c2861295c308640e142f5919e084a169c2d305e92b7e4e386450cd525d64ba8a9a95bb2e0c3068b8095b7291c2734ad983a2148a56bcd2f14e12b566ad86a09417282c6a746358a06021c1174623913e1c0c311863505e52b4e33e89a08cd7271c4c087b70cd5) (q (ReplayFast.packedGroup 6 0x2ad463646058c0a271254fc20118da2a7a486c9dd09a62432476c8ed13751ea63be87a886d70084011801d138a13f45b341eb93a60dac47581eb138d17f62fe89c4895f26ec3c184ae9533271c33a8a990d0506260b489b30f1a212c43c8188984b252455f4c23989e3192610c55b1495307e4e18bff106a277260ec7d9172d28764908a1c86eb26cc3c683749823150c24945b78dd616da3e0c3050f812a0628f87ba8ef7270c3ec877b0c9d29465308a6313b928ae49f87e3122d0f3e49183ce8be71f6451545e592422a02122c9b30bca17cc04982448cf31fbc19f8a968cab30444e345c7829e077c4f841a3937a26cc0ba858b034619521a6c9b310f226dc3c189bd11021fec2ca87e50fbe171c33c834d042128765d484ab14a102364dc815b00b222dc583808d1439306e01e81e30c8d30660ad805314ca0d5454b4c178956125c48a42318462125c51f8ab10425303e60789b6833b067432c4c159282297a11dc23b0c69304e09e812f0c1d06d64dc877f0b9606d2608c63d138e23a44498674981f13041434c05822e031a528ca5118090c0e4e4851d08d10bfe18182fe981b35c41e08d7294ab10242388a5485db26fc4d4808516de02ba154c2ed0551302e25589230ead2fae1bd8bea980b12ac5d48358980726fc0438503177503564de8d0d01aa1bba3c9c7e30f25279e6b881430bda0e8411289e694cb014c26186c5050d18163028a650c35300631787430c952ffe548864e8d3f18c434f497d8c36067c3ad434186160d022d1c7d912422d3a2c0c581097e168a31bc6870c6d17de2fb89b28fab25f43c4893d0fa92eae4e8842b1755180630089c893cb130c4f24acb972235ca2d6c93f15950c8613085ad0641243633f894112192f964938be488bb264c061845d137d1ed63da867497f7044404180c68e5b0f6401f872c97f3123c25d848697ef02d405389f0884326dc0f18420874b270c3e783a486971bec455834a97e3270c3f18bb288db1fb40af446b93661e0c2f187fa835b125c19f8a40826f271427e846d035a0e3409b8212835b2714187846a834706b42f281a304292fbe3188a208a9b26c416087650a9a03225f6c2d5132d21ee6ef871f10f52fae185835e97d30efc4fa4a6f94de18522efcddf0bbd2f9e4db819900962c5a4a8c9bb0cda178c4e145078a0e2544010888293571df44d546718042008c4de833f062a0c6c259837889eb059427a867081cb03944de4be58fb22f6a4f8c9b703b227c40ed4bc3937619cc5ed85e30fd61fb45e14be393761bcc5eb4bdd840214425edc673169d2c563798b1497b326cc2e588790efe178c2fd4bd7937619cc25e407180e2027412345b78dce16dc0fb4395872a26f244dc55b0ea9180644d8600946726c40818a328f5b271c49f87ac97ab17b400187cc943b28740a8821297a726d44e28631124607341c789a490db208c4e046499292022a300c9630c01022e2ad886c80f301e4045864892a3141c4a84a938a3e2a4c13843c58bae0f125cdc5130d1507260ef813703910fde4e2830907ed16be24b803f0b5d07364e28631124607325c4c9c909fa0fb45a04b7d938e14741f6845088df1f8c23747d789562d3c48c848f0fad0c1e6a78d6b0e1627343898b9b060d1efe03887be95ab1234413cad51af506262e581888f37209c4db46718ce21e6a56dc9c915b613aa5b3c9c507da25464e282130a8e2542596c669169928864da879d0c1d26163be84ae869b26dc2ca894d06991c3602985950e19260e16d805103b922364e284910a0d220e4d8832b16ce084a1a2c9b7096a220a01bc345006d202e15d880a838b26d409b81df038920fe0bf883e85e3223417889b48a3f147c4e3898313811cee25f873b13710f9619f83e4851f0a3c603828311822f845ef8a21181106864da8557034114864e389b9130a1482153c9b100820a9a2aac33f0aa92c7659689b68e9b1dfc3a647e782ce1f9a1cdcb1d136d0abe1cd82ae82a7271c4dc8153049203040b04b6387362e2233cc6791365159e0b28566962f2c5c4db450b8a1626da57ecb7d136520ae41589c68a6f083c29b4ae196c626da368c7650da12b3e57e89ba89130cfc24445d58baa26da34bc697136d254e41189c286e30dc44d94493867e124a11fc3dd047d252e57089c88013252c00448b9959e26ea34cc4c312a513962038217117111a64e4846909c918064e48a930c01128e5d889ba80e70e7c0394075816201d2161c2c3094511964dc84650d3117c62f889b29337266c4dd4af995f226ea026c34900991f363e68d70972b2e544124bd1935202144ad4bcf803a00640fb4bcd8046007c0fb424585c21dfc1224bcb808203225e4c93f10d91d6616d88d90eb12bee49f8afa8ec31d844dd4bc78ba2271a27bc9c50276129427b4277891e09da5e2c2f91af235ec2d98d470d412eee5dd89be960b26ec3398b0497872c144dd4bc1844a17b250ec1d900b228725dfcbbf0fde124a5dfc7e3137928564dd879d1609111e4e38447142a110a2efc9c51b86177a5dec0a1012a091a4a8c30f0851095612a81df02ed1f366b981430f991cd60fb88be8bbf372439a455d9366163c2ef855c919326fc18588c9023a2542333c9bf0622199a39ac9c71baa14a439a4bbb860a0eca210c0490675107e2108137083e250c04d87b88d8f) (ReplayFast.packedGroup 6 0x287c54d8c9b897e314264cc48d17aa35e23a5cab30f960742391c2ef0e461d2a328c6510f9615ca64bc737042607b432c4863898612ec48a440188020c744314c9593721d445894c938c9a26d22a5c2170a9532365ec89b88afb26d4498857c96af0a842fe4b2587b62d5a42ac3231915214659289b484bf2bfc384424b8596097c047824a8cdf19bc42a88510429322e28e820116ed321629186508afb15f45f74c83906a270a631c7390c9531466208650941b12d459547b9946e28343dc4c4d9372310c25f8c3d98962bda423c7e3108d30ee61e89c083a307445598a6d09922b625e8cbe317fa29b46298be115b126264da8bdf0ba62622369c6d318a12ec62b88aff0dae1c246464bab91322eaa563c9bf05a215445d8820305822f42166cbe3059929c66988a70915f34c456346f19a621bc2374c8af0dd130e64578d1a9007200c3744c379006346a159cc6305652a6e6318a9a851f0a3c61c4c19851e30ea005c28f00150a0e1418c3895ff0a0c61d45718506002a178c2f10ae115ce17885728adf0bc461b42d585aa15ba367c2d50d9d07460e8856e905330644db4581938620a457f410d821a26e2046c08d136d0abe157858097ff066c2ff4837906e27220d1c17303452fe619f8bf8962b2c544dd49ab935626ea3f3c16f0fcd27964a089e48257064409546918d2226da4aec95d136d299e53389b68d8f1b1c4d8492d92de24b25f6c82313852f264498bc889eb059c27a47ff8ffe26ea34ec69d136d2e5662689c894af20d44e049e997fe270a2b3c1670acd20965ad86dd05aa295c41289e90eca19941c389c294af31b416a86cf0506322c3798a570eca19cc57c4a5785aa1b3c1418c6d19162fb4379867f097a270a36ecc6d05aa1b3c14189b316da320c4248b95190a322c14686f3156a1b7452b82f111ae2f82648c4091009322e6428c8a991f1cdc26e4bef936a1d945f74a5797ea26dc4d98b6d1092295a4cbc28517ea0a3c36e82d5132d09965fe826515652fb65fa828f050a3214636828d156a2fb436e4c518dae3142645c28d19162ad2646cab505193146628828c991730ec3844c898cfe30925f1c1d10d9d1b7661d8c370b510fc663683f11912002c64286dd0dae30e46168c8b05aa27a45f189c299172db40e889e908062092644c28305aa1b3a643c9b9188612fc6114321937231042da8c2284cb09945e786eb06411b7662189b9001612fc36e4c85801630ec36b41c9894a0722641c9b316da21241664c818656034a63fc28f185a002c61c86d68b1b16344da4c7d93ba24625e6c2c115f1076e0bc815503b5285e0358029041524ee55785ab114a2f34282468d9a1634540fc46598d1a26d229bc0130a6d0e8e4de83a313aa24ec32c49e58502130c4db81d3142e27925d7c9b705c205745d743f787ee2c9a63dc20102710dbe1b789bc98b70cfc05f8bf8975b300c10548fd810e140c10688fc8f430c443d0407b938220cc4e1400d802a0034555807a96eb278c15d813504260cac62d45bd923a16f20e2c9b5138a13f40e2817d07f62dd2502c0c10a212136351884c85630ac44db483b940a20ea0a4c9b703e205223ffc673159d19364db84c102b61e2c16d8051175905264db82db0ffd04ae0958149081a193217ac9b50616125c17a4c79808200fc3074c6598ca2722413cd470d46209a2fbc9b30b1e1e0c2fb419d833a15222dfc9b90de61dfc2df485f8aae19941aa41f990be07e45574c77939213fc1f6820116812dde2818a7596ee31322d5caaf14ea290c2d54c75810e02e262fc42b121929be62f89be91bb28e445dcbcf0dd62a82333c9bf07b2199a3fdc9bf18be2aaa364c6c917751e2e4db8051098223722eec9c7063a22ea2e2c9b30bba17143fd461782da05940b589bb0cfe03ec4d5458d94de185a1e1c4e113810cde4de8335066e25342c6878a877b0f0c1de89f498e726ec4d384bc896f26dc0ed84b703b1299e02884188d3b05fc011801f003612d45b8454f8576153a348c69d14ce1a42638c0730a8528864da816902ca24c42be8a2092ef147c4bb846898df02dc1684c6b926a246c48c47398e72096c4dc4c69975a0a1a633c3ff121d31961ff830290f734344de83830ddd177e4af887a89a3375438985de8133026c04c84d10495026605080990771152e4dc851d0a9506a60d481bc98c304d45ee4c5f87b2300a62ec10518b700e40694c5590162712459c96101a510be459842e986330c44dd4c53936e2fcc2e98c2e98a3203455a4837904620dc4df85031899313e4dc89c707fe0432626c4eb14920da24aec17f12b9312633187aa8b8f171c4db4c47835a19fc54686791481306e60d89b4988b19fc615c94112312f0633f89f895972f043e64901937a1edc4a68900821b26dc4e3859b06a6043404646ed959635c2223c9c70636113c22346e98dd21bb45218d18953f30ac5b581d113d22a7c4dd89971366080c61889c2987f18fc590436f80a212ec1b742b1929a0ac2291c2d50a4530f641189be981f056c6074c2b937630ac1428a9f05aa265a619c9bf01060efc1e983b89857270c5f082d513d226c454f88491855296652c89c291bb26dc0ad88dc951b250433f8a8c986319fc34d47a3938a1e8c4738604905b20b454d4c2f97fa2aca615c2030cfe1a6c5b68b5b05e130a639e89c0984f))) (q (ReplayFast.packedGroup 6 0xfd409880371589103624b817f112600fc1ec84bb067e24ec26e88f703be16ec15082230eb6181447f890308962ebc25141b5938211744df81b5099a26ca0dac9b9130218dc3798893136200fc2df8b37036a085400281110956125c206873c86070c0c4d984cd137d0c0e4e084fb02b626fc22e85e300a620cc1818ca3086a31a417084a303161a1c39e44fb937e117444989b90c6e27044dc8b370efe1bcc4d8803f13021eec18b800511a6044460b818b0e7913ae1ff84928917061c27d82a688bb27044df89c712f2264c2818ada881b062c3884111936a178c4d883d90de61dfc3a682c50c8e1cdc04189f7018e04445ec41e1974a1cf207bc9c3138203dc54089c711261f644908ba5198903de59881e1136a2a044e389c3135e27044de81e1136a1d9449886310d5a03dc4e189bf1362014c22e8a81138e07844da8765126218c430a80f7091611fc4df893112ee1032245ca81138e07844da87650c62288402989bd138612ec418848a88bb26cc0398b530bae117420585431062258405f89d7008220d45f7445d96a620cc22e81990f0d11764da863112621d945a980730bae19cc30780411066133c3c3440d93861f6422e41e193822a044e384eb03c10f164e3866b0c861cf20f0c9c31502271c0bf80f7137e26c402989bd09760f140f0840b081a20c466189b30b0e122a0f0c3c5136205fc07b89bd0976270c54089c7106626fc02984691062145c28d81e1138e014c2c3848b9386178c41a8cd0878b26c407b89bd09762a044df8053091610241fa840b081a330c1e289b2891726f44e18a81138e20cc07b89bf1362014c23485170a36078407b89c31502271c4df8bbf124225dc22e43c5938621e42f189c710621f645e087d513d220d4437886704d231ac2518baf0eee08143bd89d50cea25b441e87c304831d1c36f41e1936601cc5e089b305b612ec0bf84dd0baa25740f083c50482122c1f080f888bb270c43c85e3106220cc44987d5132627a422e8835059e21bc433826919821f0c2518c6b0eee27543bd866e81ef03dc54089c1138e13ae4e18893127e26942f240f7938226e44e18a81138e1cc45fc8cd31502270c418840d081626f44df89b10a9a334c206840b07ea10244e18a81138e26e44c089bd0de626fc4d883170d7613ac42080f716c913ae49084ea8a9b26cc5938961043a01f44e189c713721f6431b826901f627a44cd83db0a991cc64da87650c62298c510873c8d2726e437985c30e621a4a669c49313790c4e3bb831289d726e42df86f30efe13aa668c66304d208443a78baa999f1cf44e14a8195022702666c9c30f9e19cc6418cb89877189439e4b298bce1dba34fc7650ce61a7a540c29d1386264456d8503187526964e1818b0d0e1cf24bacb5b05aa26c4424856f12ea31b23d1c05309861b14634475f95922ca20e6c9c5136a19cc4918631039a269235dc05302ba1aec4ae44eb938a1d7c3d18a8109d5332e2d58d4e99932ff43a54cc780a6057435d87a4837706bc0dd4cc5998a168a0c0c181094533160c5873c998701cc5934cc182e605ec3af4c9d988632744dc4c4d97c6097c53b881117be15bc6264c718c4231c2337c7470cdd236e33984a28d5b26d435688da94ef2aa46264205840a29da65fcd4715ad32f655788ae997702dc32e4cb99242156c4874a1789060d52203c407142d1a660fd869881370c4427e809a996f26fc1ec807d1959329e5728ca6879335c41e48d72948733fc5214c9d9552327255bcaa9156d30d661a8c3c8c2b065c0c986148bf32db42fc8b6a996b056c2608c689967257c2684a439872290a658cc6d18a50c1e6a38306923b24dc48e89109417287c50543fd87fa286a154c2a90b050eee4df831109fa0eea657c89913a110660bf8418995b26fc18884fd076532ae33f8648926726e400c8932951f26e462184bf151d2cf627f8b3c99531c2440684031859329e1c18ad6994b12fc4b84b618ba62aa42e98c6d16c2100c4ba8c43193b312c629c4bf143d2d866168c9c904f209c2464a47936a174c6368bdf148e2d842654c378a3214544e9436386220d8a5a2c47706b1015e4da893100ae20bc5a282148bbf1a8c4138d7f05f20b5c2ef4b0f9362040c58749a19376178c4d047c9810e1f225fcc99113852d2649f8b488f7f008400f801905821d944f589b0813b02743df4ba58d0e243a034c1e3009201a258dc9410cf129fe67f8c36948f26c44d9884916b62db463689b50ba62f7c26585050806310a49dc3f517f12136039820a852f0a5c4da429b8cca0a6a14bc765052d003e0078751024d0abe67b8c43137226d45f088110a0a24ec15785759a0215d2413c84d104d110e4e3843f148e110a4b7c15706462e944e04841936621e42f1877f10811a060608b1a8c0724c44b7886f0c05093e4dc8a7f049d066e0cd8681136d1d5e4da817f092e1d5a5e8cde711f237a2278c4f1070626f25cfc2d518a62f8212bc257173d29c65f98bd094872b5c5388a431a291a5652589c48bfb2714318896f125e17f2349c6950d721a4a121c13d0c62271427e824294db00ec10944c984060b8416842d585aa2acc53684c90a45328e4dd867f134131a663489b681fb27f407e843e89d7144c4b184ea91af1bcc46b4ca18a3e147433b4c9f8a2e146c4444791862a00ec3c84c9d956e) (q (ReplayFast.packedGroup 6 0x18f44da817f033a26f43f186fb0856284c4de868716921d3c41443338ace1cf214fc9c1138620cc4e483ff092e26f443a883f006e0cca0cec675137e18f44da817f138226f43db89c310ea20cc4e4829f0c862b7c4c086770a9206744de89c30fca1cf20cec19d136a188401f817f137a1edc16d80730252055410b84b7002e049c0f3872f09021a7c3e9419d927e224c23d8b490caa1eb40ce80530d2608522a4c9c3137a18f414f86430cee18842a489b48d3f0e4c5da4677938221d44d986090b221cf2321c29f0cea26fc31e89b51382270c41989c91372190c310812902aa152439e89b905b626d40bf89c1137a270c43a890108f6294c5a44643853e27044e189b30ace1cf22a4c9c1137a1edc4e188751066272401b8643127e152214fc675137e18f44da89c1137a270c41989c90442226433b862102520a7c4dc46778c7a26d437d89c11366270c4de85e302fe19dc343847b16921d3c0298baa8cef27044e189bd006e2d2233ac31f138119ae4de89b9162e014c5a446519af2356c6b246438f3e2efa31ec9c3135e26f230ac4b5060a0c2c05f808c88fb11f45654613937e0f641918bac8c1326cc2f183708be317042f8459d937a241c48585490f6209a21fec3fd138903f64dc8c410b6a30f2033c9b90a3a056c3a88b07021a02343a0806701f9060626080490a1632d41708180865326f41948657052220ea03cc15102ae25bc109807904150e9633e859c860f0f6c1d2429591ea2f4414a83068c072aac3ca820a8bf326cc4248b6d12ae19422f2c6f30efe25422efc0530b2a0d5224ac819102e2b4442e400f93920ffc00b800f042e04f45cd8b40847f125411f45d5897605fc6618155130516fe54e8748858b1bcc3bf82c4825301cc1ec832f0f82082a093c20b0a8604a4093459796320c52088c6e70dd604422c5c67f134116264e1887310ce193a293c89d0a4d161e47a8bd113a91536449856a89f719fc4a48a96883b19fc20e44f18eca28bc49486130ad513be68589bd15ca114a034c31500d2084a0fccd011a2a07e2274caed0b2d122e62c873918ad008e0118021144511f60b8817309e111e600c801b1445114e56b8aed14850aae03e832e806f00dc4e082a993921bfc3004111941e07da045c9bf041a0c8c3fd4037806e11e415489b501162cdc4e1408b93860aa44da89230ce61d94318819f13f6061c35682ab08a625640888611006e1f6404589c1106a156c61d889b136a1d9410186990f0217fa088c2a9136a044459b89c288f308044dc445d806e08044de89b90116270a138c5ed0dc61bb2045c2a9136a2cdc088867313f6061c01b8203136211744e08c830ab6022c3fe8937128a11e410189b517da19cc4fd81871906022c4a289370ffa1d9449186310c2209c223cc9b50c06248c33987650c62067c2ff87730e7a286431187170e2a28c41f981cd042a25b42744271937e20cc4d789c707fe180c33987650bfe0b843b98bf90e7a2a4c13884ef14321464663871503e607bc518885b17220eea22ec2a9136a19cc08889fb030e33344e04435937e27d427c873701060f1c1db440d90de24b21e2c30b11050aa615489c2860f379c6f488f5111e23e43044303895208fa154c037060e00dc15489bf0606080c25e818b0d0e1cf44e04307840226e2181c4cd13650bce5fd89b08553208c4e0419781f6128a0cac17d005d00de01b89c2832718f441c4111936a1d9431889230ce6067c0884037945200da088c6ad0916183a07bc6630c520bca01bc9c3006e065c0c989bf055226d407b858b099a26ca07bc9c1006e064c0cb82a9136a26fc206845d1066388c6a3803702e205cc27880f719ee34345ad86cf0326065c1548be105aa2bfc6048303155216a44d88307136a26f46368ab5144a2b5c41286ef093626fc0da8dc3032a2e0c29480530b0e16242f18bf5022237dc1e28cb505c2128c34388a6878b37542668d0d02e205cc2788cf716d621045b18c43104214146a787710789103626689b2878b35ac38585de822326c44da89bd137e00fc1ec817f092e124c19f8435047e2a245588bb50106044464f809d12d50c1e01b8193032e0aa44da89c1137e26e4266884086070b9c291858917e90aa6491869e806f270c07b803708ba26d43b28631136a248c4d786730d5a183c0c382a9054d00de01b89c285f317b445e4037806e26cc26689be855f188460840379382117401b82af127e16443f1897f0e790abe2f18ca317ea117401b82af17c237dc4088c6d1066388c18180f705f211743798637097a062c39e42f99a8e26f41c18cf71a1a1b3c5fe8ab304be2ad45128ad7136226fc0da8dc3104a1bbc24d8dd50a52148c64e88211b0a0c1a157c923178506d601f83d906221cb451d8a44806f1b3c40885e3136206d46518bf517fa2acc57f8c6d08ba20cc7118303112603dc4df83d91a8e209467b8053081a26f42b3893f135e1edc5f08523155216a455a8803093600dc49f83c4806f3274521803708f223a42f686f91ab6295c41882af0cc609a42fc82d0855f351c5ad86cf10222fd45fe8ab315fe2f842918aa90b522ad467b8c9d148635a46e1852911ce23a42f68add055e35f46a782d71aca35e417c8cb31b0a123223cc44b0cee25dc23e847911ee2ebc15084a31206181221ac17f08fa11e42d78c8e806f) (ReplayFast.packedGroup 6 0xdc39b85bb05ea088429c8533077a0aac1dc41cd887a178c4e389a109460b843bf808d157218ac0418071018d064e4da815f137227040c9831f137d064e04c89c7096a0ffc1a98291136a057c4e189b3013b271c2f1842f0e021ffc63288db090602720afc9b30bc902761708c4e813327040c9815f013208dc4e089c31066272404e8193013213ac299853902be07340f589be846f26e431b8237138605fc24b803f067e2704131818713361a2439e4237863e26fa0c3c5e90e7902660c9815f013a224c4e089c3136a02644dc86250ce6061c2f4873c830f1d944cd4099938220cc4e489b5166226fc19e8073017e1e2c201809882bf27044e18833139202740c9833f097626cc2f1815f02fe00fc275819d09462684170877f1372285c0278237104626fa0afc9c31366178c4e08833139202740c9833f097626d43b28631166226fc1ec815f136617920afc9b90b16236c0ce89230e020b840af8186846f26e41ec833d17d61d44046418798f22fac046415f938220cc4e483ff136a2cc44df851d02b60cf41ec86310eca178c449833f097606640c885ef017e1d44191894b196e2d0429c853308e615442798ab105c21ddc3c48ac9116e165c1ad85990076010463c82a104261564497892b03da09740608455047208da04ec193067e27044e1815f02fe00fc24b809d030e098c41189be830f27040c389b90c6e0a7c4e186890e790a7e4e089c30326057c0c389b9013a0a7c3798cbb007e05fc19f83d917d617fc5b482e10efa299a14fc823137d098e3b282c107b22d4404187a6830f27044e188331392064c0af809d030e14e429981cd137e270441189c283d7270441189c2839b0b6c0288621007e0cfc25d83d911ee2fac5da8129060a0dfc1be81550baa2cac4fa8083078e194a0c3c15f013a27044e188331392064c1578073104626fa04ec9c3138226cc0ce829f1382270c41989c90326057c4d9819d0bc6224c24b803f02fe027429c85331492162c25182e10efe171c0e682c10eca2354544818703ca125c01f833f07b206d447b8bb50a760a841be8c9f1112020c27c8263078e031c0f580710c0a057447f844a830f208c4df409d9382270c41989c90326057c4d9819d0bc621e424b803f02fe00dc49d86090b16128c0c382e11512171c16782c114f20ccc249840b067e224c24b803f13860f645da83030a76327c04180c700e202740ae875113a2086c6144333904626fa167c9c1136606742c089bf1382270c41989c90326057c181817f092e00fc01b893b030e2a2419f8bb5193e264c219429f93721bcc25e41cd938626cc4e088331392064c2c5819d0bc6125c01f817f067e12ec2c08a83137e0f640da8beb176a0df44c9843509ba014c0c38a89193e22242798368833b270c34386890e79061e4e089c3032626cc3ea85e310f20cfc4498765166219cc49188db145e26fc3bb86fb0dfa23dc60f89dd14be229c15089350af206720afc193067e12ec4e089c3136a1d943188b31137e0f640af8051030e02644c089230ce631e43088beb11a20a7c111869305b6073423a84030d2e14ea0e6c621166226fc4e08833139231c40e6429f936a1d9449186310ce6067c4498a6313822604379805109761d6c3398a2f0bfe03ec35c87b4813318844da8b31137e0f643188765067e270441989c9137231c444989230ce631e43088beb11a2073404c842b0d5231145568550839b26d43b28631124619cc3088893138220cc4e481cd085625043548c4514be2ab437e87aa839b26d43b28631124619cc30882db00a22cc44df84bb16a602a426e832303e20b3c10982230399026619f89bf07b22fac4dc807305b6014431084bb16a602a426e8323041607c41828098830f26d44e189c1030e1bcc53189290e79073e31089bf00e6184a0c3c15f032626d459889bf1382270c41989c90aae0f643188765067e26e403980bf060a248c63c8b44813326e44df83d904260804047809882bf26d44d985e5138626cc2f189b502be10ac3c189410ede1bf452f415f9372057c4e189b30bc6270443c8193136a2cc44df83d90c621d9419f8893124619cc2c287d518f218440cf88d1039e11d42a88a2f07ca1ddc37d86fd0542307c63e88a703f6061c0ce41cf832626d459889bf067e18c43b289230ce631e446883d91382270c41989c9006e0cfc4da8b31137e2fac3b289230c6219cc0cf861113661f5444985e310f212ec46d8a2f05c21ddc37d86fd183e31f445381fb132605a40ce82a106b22314238837d059e22845e98b11044607bc58e419d936618c42fe84550c0a073c2f8875a82bf270c4d985e31382064c4da8b31137e0f643b288330aae17bc0ce865d0df61cf42418b31137206644df89c903220c8c2ab8631006e1f740af892308fe11dc1678b5707c906764da89b31386155c2f18765033a270c4d985e30eca1bec517419d8cba1bf44ee41939382270c41989c9137a21d431e89b5007e19d44df819d11260a7c3f1833308f612dc4c081930de61b2c39e41938d3a24fc24087d3176a0e4c4748192896f18844de87e307b200fc0bf87b710ea26e40398129042e053425b89010e7912de4dc851d02b60b6c5648b170c2a014c46285630cad11ee19989c1138618f44da819d02fe10ac31b866a866727044e189b3066627044e189b30bc6))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c39b81db021a082c50e8895060224540a789e4815b270c03c8861138601e44da87eb0fda2c1203ccbf50132310c4dc89c3002627046fb8cf707e2361454b80790026270c04c89c1015a026400989c30182270418f84cd137d02b64d988790bc625e44f4899301860f6c06f4079938e37542948833112624fc7118a4b137a34344da8be1050a265c1c188110dde045c4e180131126292c4da8a97127e26f45a78ba90956130c04c89b913820aa416d8281032a27940aa814f015a178c05b80ff062a16941098b0306ce208c03c40ad937a065416d8ba9138627a41ed8a1d021a26fc06181ab10f203e407080ac822f26cc5b588790bc62b640618a77155226fc6a38a25189606d424d8ad71b862e746a78821196102b604780ac821b01cc2e640df952e037c4df89b913820aa428e815b09460b843d182010a6a021c281896b048a045c29840df937e26e44e082a9136a298410084090a062d02060c9b905b62704154851d02b62a5c26189b50eca248c5308851169e102444e889f0292166c21e80fb130e09245648a4c8133270404c89c30d0e1a2439e40ad865601a2052cb511975026604c89c30de612f44e08823136613344df40998de6270c00989b50eca19cc491885101321bd43d486af1581026600989c3136a19cc3b286f30cba02642f3898b14a102664da8765124618c4339819f10a2161437984f1125219742ff82a70bce1e042c1855b07a21a6448a401393820aa40af86210132271c25a83ff002605fc05280510182270c4e086f3015a1b2c37a873c815b270405689c30d0e1a2439e40c19372056c28e82db174217743a8875e815b02644e3801302fe125c052815f0d3a0cfc01f84b51382030405640a58132271c00983ff02be188425a89c101be270c4e080a50d0e1a2439e40df9372056c28e843d0122005c094831f137d02464dc82db0a3a056c0bf84b5192a1d4404780910ebe049c40440d98cfa1acc35a8394814b1bcc05280130132271c0bf8497007e057c25a89c1090203042ff877d0d3a02b2060c9c11386098c41189be815b270c3798cbb0bfe0b8413a80ad104626fa056c3d9078a23da052c099138e270c009817f092e26f44e083ff190621d40af8621096a20fc1a1845d0b3a03644e180130132271c0bf89c10de620cc0af8497190600fc25a8037015a2a2406080df0442055c48981e503c604343b480a5023a0b0424b803f07fe0f641818b5108d2020c61b8b7105ea0e441ab411d863e26fa086c99b0bd21cf206fc099138e0ffc0098497107e0d0c0af89610c42082c05689c302fe270425a869d01be0b0460d882300f1037e4e186f30bfe0b8413a882300f103664dc835305b61d441488847021903064de88750dea1b2c1ea8846815b270c04c89c7002605fc24b815f0c420ffc41f83430de6270425a876511ae24a465d85ff0d3a0b8413a80ad04421cf2056c9c30416208c03cc03f137e0f64519832300fa220c5bf8357023a0ee2009c9c31382004c03c8823068626d44df83050ce626fc1ec89fb08ea037a03cc0791382208c4e14079815a26e44e189c100f2088437989b512521cf203cc9b50ce6057c310820b137e0c8c03e8961002602b44dc89b507b2270c2018765018202644e384b5162a266c17085eb13f6120423a80411192022c29b888700f2036414340df80820d62009c9c10026208c4e14013937e004c1ec839d1805004e4e18099138e02b44dc815f137e037c4da867300260f643798765197627ec3108603010e089c14c40df937e270441983ff0c422cba060c483138626d43b285570c622704060892318f2208c1a189bf07b20c1423b8358818303040af8621155503060c8815f0132271c1ff8621138203044e08823138503064df87871066270a056c9b50eca02644e383ff02be188425a815b05b602b40288b310bba217c4df8073017e082c3c5898309ca1b6c31940ad8132271c25a83ff0a3a056c21e859b02be26d405689c1138626f443a8099136a1d940af819101821bcc0e78bfe818302640af8483136a155c4e383ff096a0d4c3b281930182080c5ff8923038503064da855701be2e2c49181c2815b030420180ad04020b6c4e3851d02b609444d140c184020302056c8df015a084a060c9c7096a0ffc28e815b087a166c16d89b50492043456480c10cca084c02281dd0db6248c42841cf8e3a1c6c4e383ff096a0d4c14889f3039d070e35488508327271c1ff84b50a3a056c21e859b040226d42ab82db0a3a056c25a82491592030449182130292214206fc15b03860cb406f415f93820aa40c989c31366178c04c89c7096a27041ff815f02fe06744d084a305c21dfc08689b90432085c2ee839a82bf02644e383ff0326270c4d989c1096a26d40af89b90b362e840f589b90a3a056c59889bf067a0f643b2833f0bc606642ab8191017e1d445678323129629d429c853308e6154427982e1159222dc2cb80c111e507ae0ce89b9136a1d944e383ff0bc612d42a8820111da0b8408641cd9372303c046804f0ea1064e4e082a9137a270c4d985e3138221e404c89c7096a064c0bf803f092e1f8c4c989e917660f6c4df81eb1382270c4d985e3137a02644e383ff03261f8c0bf8bb3137e27a41ed803f096a056c28e819d039907ae4dc860917b2057c162870d0b22306c32382f30e7a) (q (ReplayFast.packedGroup 6 0xdc4e18831106a011457d802680cf2484134890f197210242c880df0651009e4e089bd138626cc2f1802705c2067425140279366259c4e489c707fe147425a815b02fe270c4a989bf0bc60c1c43c85df06aa2ae4304808300e2019c01388b08097011401b80131386270402589c31382038401b817f008a0b6c00989c31382023c41989c900e603e45ac85c7009a2d4c53385d7164e150c19182ff04260cac0418091138620c46418afa812303043ec89c313d212ec0bf886907b6024424385390a66027421a40f99382270c0478013106226f46418afa81c3208c4df404b92421f64154804b0c9a271c2d188930d120782025c9c30fb20b6c4de887511f6320c43589bf0c3e271c03984c302b631a43d1804b0e820ca406f86870d121cf206fc9c30fb224844878cb9113e17a423687f1183d03062f180b701fd02761f08c3301ba0dba048c1b9036e031a047c03702fe011416d89c3002610344e089c702b619345f384b5068a2c5c4de81e700a621d447d87cf19060aa42ce851d07fe0d4c58f843d15720ca41488223011e0cd424a838b106226443178905128a0ce432580910c461c640cb40918122091c06e89690a2613f4345406793861f3c4e384b502b605fc14e89e9139226441ed851d07fe0d4c0338ab901ba020c5de83b8808b27044dc86f3008a02742668036808b26cc4e18835008a270a04ec9c31382208c4df40998bc61dfc336406b80662c3a02cc19d097901164188269097900de00989c3136a1d943188a210fb219cc32c80370d5e1aa444d86fd165100de4da87650c62004c4e08a21008a26d433987650b0a270c00987d90c622884498840d138201ac4498831140231ac331893d0132270c4da8765006e004c3188a21138201ac41886630eb219cc32c8059166226fc2c28041055201cc5a980c10a86175c105832305fe038439e4099936621e42f1858913d220d43fb831300f3224c3bd89d512da230a035c9b500261d943188a210ce6196401b8059166226fc4e082a900f226cc66780de80b319cc4e189c105521f644988765137a23ec4d78c830e7a26fc4e3889b0df6286426283ff128a20ec14885ff035e26f44d787190396187404e83e7066100de4da87650c62004c4e18a21138226e40228037112630ea01bc9b513721d9433986f30bfe00dc4e384c1136a270c4dc8b37136601444e087650ce61bcc0098631144201644da87650ce6270c4dc8b37136600dc02882e113820aa44e38585008203041ff8b31137e18e42418b37136620cc1ec809880b31ae450c873c808b270c33987d9106a32e201bc9b513721d9433986f30bfe26d433989b90de627044e180130eca18c451089bd0fb2320c39e8a1902ba188c11082a9199a26bc4e383ff096a226c47d89bf10ea2cdc4d98931033e19641708059137226d433986f31382270c00987650c6228844de87d919061cf450c87150e2e1dcc170815d0c46088447d8d4717be23045ad82d515fe0c842b886d7166e2db44d988490ade03f416c85a71a161bbc24d82a91262067c666897509de103444d89450cb207ec13886f9135e271c1ff84b51bae26fc43a88331c4631046c2819909061214191803706ca356c11183f31ad228c46be829113b220ac22182a30a32145402281ed03e607bc0f8821310b62ee418c807d017d01164d98bf5180e1e9403580451a021a3454585471a9e370c2df4059850e076402c8a65009607cc0f783650646088c64b843d0a32145442d8b85177103860288697197612ec657815d02922be457e821281bf1bec57c40c180a206641a484ce814b26cc43c8a0680f3271c5f38b5300e601e204cc0870b3e087c3c3406b936621245b68abb18d9004e4e189c100260aa404c806b191226f405280c10bc617a42f389b3032a317c05640c19386004c03580991382030441189be815b01444dc82db138e02b44dc815b03e902b65d180ac8183162c1ec80a5007e32244de867f1372270415489b305b601440ca8073068202b44498b4d08562c6c54687331246287448683050dfa2b343cc82630f4e32ec07f40ad9372271c03c815b0a3a13040bc82170ebd029633f89b51246214435786a9122a2a5c44e889f0fda2ab4624406b9386270403586870d121cf2035c9c31382208c0354079938e1d042ee820a80d702944d989c3002601e43f587ed0cc602b45e6803f0132178c3a78b6b0fc626f43f789c1055236144df8d4707b22fac06089b902b614742608cb5067a07340278179159a01ac19340c1938e375429488331c4626f40da8dc31a1a33dc1f883830dde126c4088be317ea2ff43a58aff0e1226e46218df70cba1d945f08ad9155229dc6258a2515ae2e746a78821196102b605289b31386178c03c87eb0fda26d458240a58026270c03c87e3137a1fac3f686630fde02644dc8df71b0a270405688331c4603042f180a516b626fc6a285b301bd030600980991372270c03c87e3137a02b43f587ed0cc61fbc4e087990182208c4df40c1807e270415483d90182040c0418b511976034a06fcd0d19ee0fc44de83830dde126c4dc8d5b0dee20445fa8b6d17c62ff4559864d1baa271c4248957189a289456b8d691afa27641518723091a35e46b28d4f1042327463640a585b6270415480c101fe020c05240c1807e0f645f580730c9a271c449819500a2) (ReplayFast.packedGroup 6 0x270a031c2a900c508e611c89b8840b0ffc1024099813226ea094c16902510cc616c81e4865b140c1008b4119160812190c3210421048621f812107610ca62c7837480e301c41264327936e2fd4193426184c2287a12ec1431179087e12e821e864f204464243218c7e128212ac14f04a90c660478c4a862f20444da4313917a2e3c178430d89e6145453a4307913e2e92181c4f30a2e2e52180c25d1b850bfe4dd89a702bd019e449806685e31a8c56a42ef8a02070a12ac13504a90bb650483b714ba0eca159c89705650b8e17182ac859f30b45ef8c410ae626e44da88dd117d046e4e2849d084e10b408d846704250b364dc8211134e18fc23242c596e626f2159c73b02210abe23c847c855719cc4cd42a9891e0cfc186837b06c10a9e1f68bc6807b0e0401e42a38b8210e2022c20304020c5a011cc2d0ee2008c23c8a230b9e0a8a01ec03d00890a8e44882ac853f19fc48d893915d50a6e3e884fa8533342c4de8ab5144a114c56b8a1f09162292143caf719360aca0fcc1f91a9d0a064db89490cd21a420edcdcb03b509d6547877084e330dc5bb4265924619a448a42639a1626f427482ac84bf073c39085291bad097620b839884a322f45c081430b721a82126c6cf173d069e01f81a68497306438440c193662db442480c0848f0a8418889c50c62258c22c41ab83560b22120c923165907ce0f982d4847f37dc276423d985e25c211ccc4304be099461142379062270211ac83313222e22113c3851a19087e6e1880e8433118408a8568840b10241f6869483f72114585400f93862704411800e83eb0b842ff41f38f9630ba0f8c193059107be01d838106ad003e4e18991001e199c4e2407183a21f2c03841ed89c2196a0f5c3a9074e286a0f3c721039e105c6ea41cd9b9207320f2cd0b137a1bbc576880283c31ac46f641dd85de1c7a0edc2ef1bc1073e4af871e839b257c6f041c39ad635fa0dccd690e0d06de2b886d68017002c36b41af9c421b320d5ce2108ad065e71186cc832b388c20841939c46115a0c4c98f136d060626081cc82d72b1c4dd415f874a26ea0a4cb2f139101be037809705d904c64c289ba8137026c4df412b8f9226fa094c1650af9049e36e89ba823b20cc41b411782ca059c0c4410d82d61f9a07ec533047d03e62c589ba81ef0a6c4db40e1849626e206fc54b13710366106812a8183023c17840ad9062270204ec5e909e9024665384ee811f0b542b7408182222d8a03ec2bb0276020403cc20109fe08d2038c2cd1565019e4a0867f1229012e24d86f8808b12941b14037875e2d02013cb491379004e2e4879c801f270c009800f004e30743ec867f113a227c54b80fb0d86128a013c9c30026009c5e0800e804f003c4e189c1004e178c418883515a5009e4e18037004e01144e3815b001e26cc026805105b6012c1ff8ba1015a283406088b88097270c4e08833139101164e180450bd2003c4dc89c10dea1cf2022c9b91172003a013c00f0026270c4e089bd0f9e009c2f485e701b21922013c013138626f43e789c110ea003c641829d01b2272401389c707fe12d41a984a305221b04361838a804f004c4e089bd13861f3c0078c8301b226e4508400f806e004c4e189c1008a012c4d985e312ce27244188835004e019c02589c11366270c2f1800f05c20674251406792421f64134861f121e168c65c84c30812271c10d859b174217740ad851d03021d4403382e10945019e4d988790f4618245648a4d0499003e00989c30fb2003c03889c1006e004c02589b3004e270c41a88310bc621e42068589033a224c3ea8c6b09461ddc102877b13aa02740298027097600dc0bf89c10026012c4d9800f033a01c44498c6b1386178c2c4804512ce27242518777081a081443c87d50ef6275406f815d03b220c441a809d009e24844f48953137e26440338be100fa023c4ea896d0ef6224c49089bf1392088431480790c320a841fa84fd158a250c29c85330779023e108846d0fee01e4302813d07ea124427e830f086204844a1407d8026270402589b312a6351c01b804512ce27246368b6b17c620445fa8bfd1566270c2f1819d09461dfc5d8808f04be2ad443d849b004e2d640bf84bb15c21f346868ad9193a329c37c840d00e2224c63585890faa1ddc4ea823d10f21dec621820513d20f6c5ad800f0a5226fc41a89911062388c6c287f30426141411180831036353c6b58b9913b20a8c03e804f012205740ec8651091a0bbc26883f502622b1421285390a662fa206fca99012220f4120409d92da12ec0bf89c119a201f42bd817b0cdd02464e188310bc62a643d7883d0dbe1d0c10a857b01ee229a03ec893097605fc4e0841919a22ebc0f3857b0f5e300410a406789ea2852007c0131382012c4d989c30bc601f44e089c3009600dc022801312ce27240ad80711126009c4a989bf106a264441883db001e019c1a383ef0c1624842f982a11196181203ec7d913d1003e4e483ff097626fc18d844911d6113c4fe811b001e01f4305839a811f27040388013138620d44188afa80e3270401b8045009626cc4b389c9004e270c2f189c702b614741ff84011742019c170819d0945019e25d817f136621e463481cd00a61822013c9c11386004c02589b3106a20c44b389c910f201144de87cf00ce004c4e0804b137a))) (q (ReplayFast.packedGroup 6 0x1cc33f83d91912248c3188d0d10a2067c40f86db0716011c54580fd1b86026c0ac40fd9a8e0e0c55182ef137626d43b28a7d0cfe18c4491819f0bda0b5c38981970592064c1ac8a3d15ce356c6b240e1938a026c5be8b89062a085c3a883671145020e4dd800f136e26fc04180f9099a26ca041c9bb001e2fcc4db800701f22d6c4ab86ff16da0d8c53883f30706351c4128cf718da26d452388f1195224a45b0823f0aea0c642f38ab5148629fc177827b100627043c9838b103a0f1417d8083136a26fc12383d90255020e30081ab1389001e4e18007138100de4dd842b0299001e4dd800f136e001c07c89b2800f26fc1f9833f000e26d447b8305007e2ed41ec8833139203f451f8073009a06343a88303006e14e40d382b905ea020c4fb4037860a27244da804d0ea20c0c0398543031a0dfc1be80fd007e0cfc5a189db09720bdc1d683af0815001e4dd89bf07b20fcc19f80371066272400789b70cca1d9407085390a6623b44d9811f036a00fc47b804d138a2ed4182842b06fe1d4418181a7020e0b2c15c800701fe32ec37e8c14823f26ec0078765136e23b44df83d907e60cfc41989c9136601cc33281530622123c04d83e513f6047a0a9c0371376003c4db89c508560532003c4970a76165c003414d982a05940b685e7160903864dd800f136e00dc4df88330fba03844dd89c508561bf460a40e193761d944e2842b0bb2179c60a40379382270c1f989c7137e2edc19f83d91376003c4db8833139214741ff82c70a7214cc01b89bf07b20fcc41989c901c2271c1ff851d09660cfc4df831104ee026c17c40e1938a0b1c4dd800f136e19943b28403048623b407089b2806f26d401f849711ee19fc5da89a106fa0dfc4d98073009a2c9c3a8814d172a00dc29d83ad0ca503864e485330a72271c1ff851d176e0cfc23a8483124600bc63c875106ba0c0c0a9888901c20c52163c9c713920ffc28e82c687e7270c1f989bf07b210044e480871959102e32982b905e90fce4e083f3138a26ec00789b70856073c39e4401938620cc4e043f38cce0fcc4de89bb001e26dc4e28c8913850fce4e383f31392322c4df43f3853a27021f6caa707062a8a181c30313910ef6020887e869b26cc2f1834c874f271c28e83ed08a21e4417c41ab9b8a271c6eb841703550d0e02088d11b850c662f485e713160d0a01bc3a7006d047e4e284fd023e1e841fd41ef912a0ef40f74055936e1e344de85c500a905664e3851d07da151c5be82f902b20c54261836704160ddc451423d988626e411e8c52856336143778091068e1f8418c4055936e26f4158887d00a90fbe6c2804b14d60c621a9c28d044d011e0828046844f36143748b35139a1c4c0cb82c903260d6451e89d90fc2290c1138090869336141a98ad70096273438981970592064c1ac8a3d13b229ac551823f154e089e1138cf6863327341a4404780760e0402342f988a22cfa087c10f136909361268bf3136e15b418c41c39b8627344e282ef038635940f3817b02e20be218cc31910ca2a52057c083077e02ba1f3c9b310fa2ba2087c57f164502be08780ae847b29c45f989b7136a2f7c2e98ad9152904465ef88c1136a1f841cc8d711ae6050c40f8859022208f212ac2550425098655a82608533287c45d83a484c313bc130829886030c046e2400b9832002a1b1c36318310f5642489b087a302145a58bbb15550e9655b8c5307490f1e6368cb1074b314454d4055937a19ec02a87b2872b0e541d243c59ab60f121ccc7e105de16cc1cc43c5866a0bbc6b28bc483cf27640f3400990ee00221a1ca851219079e17d81e6839f26f443a8900839b073c0e6834286530ca44d943bd8fde1f5a1a4c71313b20d2210fc9bd1a160cc42d3821e86eb27146e18529039e0d2651e8343832e0d640c982c884bb32f40dc8365139a351c38985b304b907c617789d9037235944e6831303e1079e1ba81e7138908fe2ba8cca83cf37140f341f9868622d41a441ab947a073c0d541e7839a079c0cb823f059106be68581f8835706bc1ac81aa84a3342c12889bc8773343440f43a9922a24443f684d2874b35cc45e423f83260d6411f84171baa203a0f8c1cf039a07c20c2c18510a90e6e55385751a1a0a6c67b4365997a2a8c1c582ef06c90e666a38aa2872b22f41788d710286207414487348727156c16943919bd60bf21c5cd5b06910c86367807115fe023c55a8a430fc20bbc6b88d7302862a8c42c8111117e15d2169c9a70641087e59a835315ae1f844ec82fb154e2a8c6b288bd157a1c840cb821f05a50206367807115fe06dc04786e5156a200c59a83471ae235cc0a18a4310b202021b2c9cd13b20d921bdc9d905e20dd655e8721032e0b2410fc19306b2087c11f425d8fc2065c4ec825d05910d9651e81cf03e30d841ac81f084bb28f41ac8192838735940e189d9147a097c0cb82d303260d6411f875304ba203a0f9c6cf03e609321b1ca7117c633220cacdf1032908fe6f8823e85fb37c417e43619bde06521accdef047d0d5e6e58dda86ab372435e43539a0230e20cbcdf7032d06be6fb81ae83732bbc0dc43498de206e21a3c49b03710d1657786f686871bc437c408f811e16a21a0caa90b510ce62d588ae866b2abc6a84293979626c2131c29304c506060c089b685530aa422f43338e7a) (q (ReplayFast.packedGroup 6 0x4a20bfc2bb02fe154c571418b9336197c0c589a6842f10246334215937e0c8c53741ef95ea201a08cc9bf0a06021c09583b7023226a40fb412d937e1424117812d076d07ae08c812a8377061409541b590662722041ca9b143e020c2b94085937e02141e583b6835322743aa41879046270a0c2c3b700b626a445640d3985a034a0acc9b902de30fa0a6c9b31372172c2ae8b20826f1d6c41782150c76318a094c665124630aa03ecab700f9049e4dc851d13dd02ee4dc84bf188630b45f18283190e02ea07cc2c1057603e2053c0ab014e08a2007c00f136104361758544813b02d404e410999ee0e0c1f886ee81f326544da40d380fa0c5c14340cb850620346118b87185d02ee0e88c34813b02f4114408f82120f4c06940838916168203ecc2d15ee0acc143406d85aa1f1c54a8c2d00da148a03cc039180901b60078bf2809729ec4dd400d89fe003201ec9b506b60c5409a88cf035208ca01bc0bb140900c604382bf0a1a08ba007c00f1375002e51e8082801327040048823137d00264dd80091372003c4db8403136a03e426689b28013270441189c11376003c4db8009000e1f6433f800b0ba22d3c4c587f913d1002e4dd800f136e2fcc003800901f22db45388d47053a2d6c4ab812700f2032c01b8d85137e0d8c4d988490fb219fc14f8c6d138e375c28e8417006237141b5800b17c2023c03e8ab50dd2012c4dd800f136e002407c800716b6049c4d98bf316da271c5388d47053a255c03c80cb006e26fc6c2803106d602dc01e404b9172128c4f482e10eea1e14437806d0dda012c3fc841c8097343404883ed0095002e6a3829d1b0a002400389bb16b601e4065800f136e2fcc07c8b6d14e2255c0188dc5138e105c6eb800b06c62f8c3ec867f053e31b4201892704722d841bb8ab5128e02744dd800f17e626dc00480f916da29c40038b5b12ae26cc0658079138e351c14e8127006e26fc6c2803106d602dc01e409d894627a43ba886f0dda356c1a94031938e14746eb89bb001e26dc0038009006203e40938bf316da29c44d988490fb219fc14f8c6d172e0a6c54b840d0a4e227c68684c3128e03ec22388b90946310c12582e10eea1afc1268ab50dda356c416887b166a02443f081e7117a35941f6806d17c202745824037937603e45b6836317c619fc63689b5052e291c5f2840304722d844e38dd716fa2ad437484170a822f541a48dc50a4e04a43318036819726ec00789b7000e002403c8031137e1f644de838509f613dc4da40799376003c4db800901f2001c5ad812717e60a746a38b6d14e226cc42487d90cfe0a7c63689c51b86168c5cb829b152e10342938dd7113e26f4686894701f622e425189e91886092c3ba86a710ce093455a86ed1ab630242c3882d10f6089c04883ef17c214141f6406d988621244dd800f17e631b428281f7040224ca01ec2bb0276021c03680788063102415340099376003c4db800901f226ca004c9c10012208c4df40099376003c4db867f137600f425180090df6061a004c009007a128c01889bb001e26dc0a680730bd205644e284fd019608841fb813d11560432065c5e90e7900c6004814d009a06144e340099376003c4db80070062073c0a6803d02b227141fa8491001226ec00789b70062073c0ac89c50196080c11a40cb9376003c4db8007006226f43e78875029a073c0ac836b138a0fd4446803d094602dc2ff82c100da084c39e82230aca0cda004c0090df61cf2004c9bb094602dc4de87cf136e21d43db83f9102625340e780090bfe1d841608767074601b44b9873d0c821a3c34181bb026e088c19b4031829a06d424884fd007a271c28e8007137a26ec6418833094617a405b83ff001e26dc1ec86490a0e1cac06585ff040611a45c48481090607ac01841b5807a001c4de89bb1906003c4db84a30bd219244e2415988561cf20a6c03d1376003c4db89b50cca1d942ff86fb106203ec2a8403d938200f441189be807b27044118159036a053402689c5092213f41fa83d9067e0c442208a37007a0ff4191841e829b05344dd800f136e001c4dd89b50eca29cc3ec89270756262c4548415160906d64dd800f136e001c5e0814c835714e425c82b482b305644e041a78bd215da0cbc7cf10ce21c20acc9bb001e26dc003814d137a25343e788750f6e0fe40e78a731906134c3fa8918829b05344e04153906203ea0a6c991029900c60188322829b23ec4df8c8b138d020e1b0880f0105001e4e18991000d047e1b080838722020a003c0071385041e6868aa4800f270441180071376003c4dc89b708061bcc33f877d136a31bc29589be81fb208c4e140e186262702025c04b14d627344ec8713147a065c1ac808383260b2203ec9bb001e2fcc4d9884916da31b45b18bcf00fa07da003c9c1063e270c4dd800f136e001c07c89bf099a26ca01bc9bb0eca19fc3928929145e179c610855b155a099435b878e800f020c4e480071376003c4db867f07e626fc1ec89b50eca03844a0803706320d2c4e28a2f062213f41dd809b0dfa07bc1d489dd09562bd43dc40e19376003c4db80f9136626fc04189c900e60fcc1ec89c7067a038404189c9138e0fcc4df833d1376003c4db800701f226cc4e08dd719ee20946368b6d14e22fcc1b189b519522ad44018403047a29fc6a38a430eca) (ReplayFast.packedGroup 6 0x8be2048009040214bc4df8503010e18d4160855105c22d544da82bd051614444c6853504260f64111809507620816150841b138a248c4be41ff8012080429789bf0a06144421183d9132604aa0f7c2e10efe22da061c155013621f43f181ef0186264c33341ef82aa026c0df80090a5e08044e2820502aa1f8c0df800903fe07bc4df4205938e26bc4da82bb0c6a2fc44df41ff8a5e0804281863513262d54153818d040a26d20f7c15517e2026a0e9c8c1185e31b43f587ed143e0e943e38ad9188631cc5b641cb943e31b20aac155137e208c4e041558266208c4e0414f900a243c4da892118a904ce0df83d9010e140c4c881ea81ff07bc48840e9837e21d418f8a59132626fc1ed8503010e07aa05ac09b037e02d441189c0816b26fc281808707b2264c0f5409b837e002410089c1029e06fc074809b01fe04cc4e28275138e224c4db89b300a20b6c4918863016a2bf40e5815512c22cc400b41cb9366026c07f89b700a20b6c0df8275138e04cc4e2800901d2224c4918863016a007c4e0852f0402093c15e8635104626fa0a7c9b505762b0c18f89be816b00244e089b70a5e084c0a781d3016a2f74281831f137d04e6004852f040221a44378867137e140c31a828b16aa0b0432c89b50aa2183c0e587f703fd04ce04d80ff136e26cc0df80090a5e080427f81390266084c57e829512c103fe04d80e9037e002429789b3040203fc13a89c7128203a404d8bc10cf206fc004852f1366080411781bf0012080415d8ac3166226fa117c9b50482248c0d583df050a140c1ec8635045e0a2c16082b70a2e327c63c870f06b623141f083e908e211d41d08296850b2cc44df40ff938a13fc142813902660b04109855105c203fc4b08295837e2cec00b409b937a03a413a89c7037e0024100809b04ea271c4de893f01d206fc00482bb050a271455f82f91381026e4da89af138a13fc09c821313820c7c04d40e9837e002429782010d0e1a240c6863501d226fa13ac9b304ea0a5433f867319250a560df80090a3a26cc11789bf10462702117c52f0402140c31a822e850b080459e422f857a08ba13ac1bf0a3a002429789b3040209d40ad82491382320c18f89bf106218d413482bc84eb26f40df89b712922704029c51d0402320c0298831023a2bcc4e2426582ca2d743de41bf836a2702090c9bf138e0c2c18d8120825f26d415d812f037d015602a829c84c31fa4063405580aa26e418c89b1007626f43f1831f190627a44df883107b6021c2cf826910ea26cc1b8859118e5034e00489bf010e140c1ed801d003623f413282f717b101560048c2d063226c423c8bcf003a006c4de87e31a1608046c2831f190627a44c989bf1a8e20c41ed86670a06021c13489c51b86015415c89c71bae26d45f08c8b054e23f413288c115e6309410b89b316d60a0c4a289b717ea0b5c1428921123e2b644068cf7156e0f1c0698c6d144a207c130833115460e2c18982ef139a0a541658bd904e90c664d882c1031a266c4dc82bb136a0a7415cc9bd0fc60c7c4c989bf0cce0b1c15c42f9863e264c4df866719160ae64e28055138d063633982bb1369015618f802680a7264c15c4027936226f449f87e314022a5c17689b91382002400b89bf07b226d447e803f010e140c013899300a607ac02a8203041e2aac25e818d065e133c4d9425591d6095202ac9bf07b226d401f82bb010e02e417c8213048e1d5c02a89b285db002400b89bf07b226d447e803f0576021c28182010a9e27044c981eb05da091c3ab834c813726fc4de87e3063226f44d789c5013626c218cc9c713220b1a04dc9bf07b2264c04d43178bc61542180c2c1095d0bf601f82bb137e005c04383d911fa22ca12ec9a7013107864df850313322dba03ac20f00ea02c403f850303d62dd20c9c357023e064c18081e105f9085604985c30b822c4c4d942098f8e0a62103c007072a27020c2c185076506561d389b080970824103804a802f004400b8214832706540c9424b84960972088c11113810c4e1258364807b001c01e430587a226fa181c38f07250b4e33282d282ff05fc4da418b831626ea17ccb4b137d086610c89b083531e5c4d841678fd606a20acc16702b108c611889b085ef01e44d842dd9046270a021c899008501ee03d89c8832f065c4e141ab85ba06aa17ac3991381034e00780d285d70fb40d7407d985a01f2164c6d310f5064e0c982c8809f013c39442d797ea26dc0078c7e85a32fd44db800f185a0a3a003c0071361064e12581928017092c005411f8496047a0e1c24b03850ac612582b083cf092c0f3419584960652165c24b06f5087e125821e858f092c19641cd849607320f8c24b03e10afe12583748293092c0a442b9849631da15ac24b17290ace1258ada854f092c5a042a384961e1a14fc96713910a7614e89c8852f092c273427b84960da213bca4f08510996364803f048d093605c8af084970a744e041bb801202dc0dd424792c232020ddc9bf010e06ea121cb7908c6082a0f5c1eb076d08f64e3800f02a200dc4aa41858172061211cc9b716a61884426422787b20aec113422f840208bc5c689b513761efc4d642358efa0b42004c009136108462ed8a07042107f64d98879054504ce0fe813284630414492422f8a5e0aec63089ea844f095c11841299126)))) (q (q (ReplayFast.packedGroup 6 0x27447e820b022a19fc3428269136e27c4170810d0056270c00489b1057626fc2818087014e027409a868102ee09bc05c820104061d742e489c0821b271c260810c822b140c3ec80ff098604344a08b4f0b4626dc2558be5038a26c2086c9c7063a110a06dc77d059901ee4e180090a0626c404382bb0d021f6404e813501aa029c0bb8267003e2f9440289c70812167c03d83db07a60f744e08c3713d2046c44f80fa811f26c400480870a060aec05c8203026a1a0404e88fd0fb20004555803301aa149c25e89c513660b0c4b0808f01b626c415d80a7013a04d4340817704da099c255849d14aa2d3c4e9807b0a32271a06dc1bd19220e3206ac6850ce6071a03cc0d500f205bc66789c081ab270c01589bf0012140c4d882bb010e23f400387d9043617a419180d309ae27044f4894f049a1c9a069c9b1005626fc4e1800911fa086c19186890a06001c3ec80d3136200ac10d808a81a709ec204814e80f3270c03c83db000e1f6406980b713d22702069c9c300f20f6c01589bf0012140c4d882bb010e23f400387d9138227a42f18a030bce26cc65c89c5001a202c09d84df09ae138c114807b00d6032e13b83b480d70aec184830f041601ac109407b8d02029c4038b4f02c101e601589b1137e01e41ce812b138626fc00387d9061227144908307199e270203cc9a7138601e44e189b1005600244df88fd12c206a403a4079936612f43438ccf138101d64df88fd064601d4105406985e2079a01ec2a7138d00ae14f89c0800f001c4e181b51381001e01589b1000e0aec4df8087007e140c01e89b700d204d40ef81c9012a02e44ff897b138a26ec10189b90ce601e44d8802f13662f5c4e14079937a15ac287889d099a01e2034c9b1000e26fc47e802b0576021c1ec803f00d20804107808b137626e403d802f06ce2fac03889c080f701a410089b9137626c415d89bf010e0f6401f89bd099a270c4e080c70c0e2f6407487e880f3222c4d94071938626c41308bd880d326ec00389bf0a0626c44f1813d1016271401e89b711fa005c01582bb010e0f6401f807102560edc0f5812d00de0a841098003181601e414b82b30812103c4e3861b082623a413c83c3019601a408a83cc80f326c44df8007010e0aec00b88fd007e0f64281807103d6091c037803d025a00ac0658213136e1cdc00389b11016271415d8635007e01a43f4811501b601e425489c30382290433986790986142c64689c080f301e44db804913a60624258850b00f5032e00389b1137e140c15d807100de021c1ec81eb0426270c3038055138101ee172810d0a7d01e64db84c702c61082038c991138500f600389bf0a0626c415d8087019602e44d88007137e140c15d8635007a01ec4df403d807a267c5b7403d9326270c4d88cf707e203545118007137e23f400b85030576021c1ec803f03d61fcc1238213136606ec4dd867f0d3601e401e81a5087221e44e0403d936226fc1ec8087057601e44df89b1000e26f44dd8c6d1a1a202c4e2803d16b633dc0038c2d16d62f8c1418071101a2ad451289bf136226ec6c289c31016370c4e28d4713822f640fe89b918861d4c25f87c7143e207c1898dd71282311a065c9bb0a56133433f86e1136501ee00389b1101627144e18c89137500f62ad85f7138100ae4dd89b1000e26fc03d88fd002e140c616803d17e60a3c4db86850576021c67b83f107b200fc6a380cb0fde00ac04a83230116082c1828a230cce07ac08c89e300ea27146e1821303662dac27d8a9700062f845388d0d01aa250456c880d1bae2adc14389c31b0a28946368607074a207c18989c101a6223a065c9b1000e26fc03d88fd0a0600f44db82bb07b200fc39689c5138632244de852b00520254191808b060a032a069c26103f9032e4f1831503620d7201ec03d138502564df80870a06022c05c403d937605f40bc86851362001c15d89bf010e0f6430381bf0a06005c191808b03d6278c05c806f0416199c0d881b3042608744e2803d0812224c44f827b138e27744e0851d13d2034c4dc403d936233dc1f88c6d000e30b45f088c1050626fc04382bb1376181c0df801707b2140c0f5803f0172091c5b581d1101a2ad440189b30cce370c4e2806f0426288c4088d471382356c43c805500d200f43f4867917b236144dc8c43097e1f1c50f8a7f148602bc28e815b012a1e8c40086c505c234345fa85fb103e2b6410a8aa3151e1d4c40e81f0815f271c6ea85290b5a0ee41254095848a233459c4031818634344de8155013606fc004852f097e080461689bf1a8e140c31a803116aa144414582c1031a0af415b8745136a2f7c6368551188626dc5fa82d711820b840658ab51382356c16c8095045e146c28b84d9072e02bc20489b5137e088c1ec8205025502be0fb8213185e31ec5fb80370f8e27146e1847f1bce287c491819f15960ac204ac1bf040226fc2818241037e055406189bd0012080429789bf0c6a0634281808705821544170809b0e8a270443c824f03fe2d5414589b51246183c020819f11261e2415b85110062146c28b8991052e025428f89231126270443c89bf010e140c3f787d9193e0f644ad835b06be11d415083cf0c362c3446381ed0eb5025652584830902193c5fb83db0272084c1db870f012a02ba127c9c51326199a120c99904f5) (q (ReplayFast.packedGroup 6 0x136c0ec812b004a2c02015c05b07b627a44e0400d937e140c00389b5137619cc4918201001a001c5ef8bf5137e26d44dd89b7001e0074339800313862d6c29182d5005626f4019838313620f6467b8c6d1a1a30b46a387ed0fd631cc4d389b316da03044248231053227046ad80810642207c5518d651b0a02d410380fb03ce010c6eb400d801a243a019c9bf000e26d44dd86731246270c008c2010a061f64487800d93260042001cc6d05ae26dc00782d1190e2ad414689bf000e26d44dd89b9005621ec68689bd097e310c2818c2d17ea19cc4918bdf1362351c4e18d85007a36144e18c6d05ae26dc00782d1190e2ad414689bf000e26d44dd89b9005621ec68689bd097e08046218503185a2fd433989231362351c260800d0a522f945ed8cf70fde27046ad83d90706289456b8111068e276417d88610072012444a8381062209f46e18437039a000c153400d936e26fc00389b5137626e401589bd0982056c28e89c30402140c4d880870ce600344dc89c3137e080428189910021003653083d9024200cc6a389bf000e26d44dd89b7001e26e401589bd13861f641c182d1190e31b455a8d0d19ee289456b89b107b21fbc6eb8d8505ae0a3443d84bf188630b45fa867317be006400d8bcf032a074c4e08d5b1b86207c08883471546003418940338a5e00cc12488d8807b271c6ea8be517b633dc4e08d5b0706289456b8111068e27640f382fb057e199c63d80030f9a00c445e85e31aca2d6c0608a0a807326c40aa8033801e08044d8852f013618d40f782c1062d000e4e187d9070626fc4d883d919ee1fbc6c289b7001e30b45fa800717be351c0018bcf0076074c4f38aa4805715342b589c7081200aa00ec9c3003a26f44dd8007136a19cc49189bf135e1f8c4e38217005626e44e08007136a26ec33980b7136e003c15e801d137e02dc4c985031362021c00389b50ce60f6400b805512b607ac126820d0dc228d2015c5030402264c153401d937602dc4d88007136a248c636801d138e224c4e18be5145633dc68683831b0a04240148ab5144a00ac4c886668057370c4e38007136a26ec33989231126245449e89b7001e356c4e08be519ee16f45ed8dd5185a2fd45ef8d47015e2b5c1a389cd057e27643f08d711ae6050c42b884f051207dc3b181d3133612fc4dc4029936e003c61682d117be0b54406401d803a00a44e1401d936226fc1ec801d1322270a014c2011372083410189b1000e26d45eb89b3002e258200ec9b7098226ec05b89bf0a0626c40438007136a19cc0f5801d05820af42a889b905c20a9c28e815b011a1014203401d936e003c4d8812b137e021c28183b703d60acc4dd80b7000e02e41158635049a108c00e89b7009213044d889bf010e001c4da8673002e00ec01482e102c603142a8876d0b3e018426e81d705ca055c0a282e880530604256876d133500760518029028204040d0400d902a359464c81e6800f26ec4df8007005626c44e180090576003401c808711c201ec281801d0cfe00f44e28c1d0a4e00cc33f89c30fb226ac4e08117164a27a2019c9b90402004200ec9b100f6012c4d889c3057626fc043800d00722384003801d00662a444e0404b8cce271201ec80b0fb6080c11a89b88067270c3ec8b250c9d00764df80070056003401989b913861f644d882bb0072021c470801d003627044e189e907b601c2019c921136e078c4d889c3057600e4043807b0a061f641008011121e245c34284c309ba0f645af40118812224c01e400d805626fc4e180090a0626c415d8087001a26e4100854f02aa27b2006c9bb138626444d8800d0cce2712006c00d137a270c01589bf0012140c4d882bb010e001c3ec8921060e004401989c10e7a17a44f480e90e4e093426b80d2806700ac4df800d137a001c43589c70022140c15989c3000e00344de829b05a200ac0048c2d17ea2d6c0f9880d1ab626dc40882d710d6375c3ec8921060e36144d88d47040608046138c6d188200cc04c867307d624744ab85f90a4e25141d280fb0096065c517876b13821bb42d88a39043d00ce4e18007137a0a6c168802b001230b45fa81f3101a0b5c61382d903ca08046208c6d137e356c4db881110d6375c68585031362021c6c28d4717c22a7c19384ef15ca00cc4e180091472132c2e785e314b626744a74033835e2a9c1c5873f03862702008c991138500364e1802b137e002428189b1010e23f400387d900f2004419189c10066001c4e1802b001226c405b85e31366003449085e90fb20c1c39e400d937e23f419185030576021c4e2800d02760fec03580cb045100ce4f483db129e0c141094011936200cc10d8079138600ac4df85030576021c00387d9011e004405b85e30bce03444d98cb9020603541954011936200cc0088079138600ac4df80090a060aec04388fd000e1f6403d89c113d20f6c4a78261048e2f6206ac9c516ce04ec18784a7138e2f944a084a50f35023e10d868713821cf44e1407b9322270a03cc079138600ac00389b1137e023c086821b0066270c00489b10576140c04380a7013a04d4340817704de02e4107820104061f6406a84bd01fe26cc261807b038e06f42558a55169e14f44e3831d13822b344db861701b504364df80070056270c04780091362021c28182bb0172083c09a80a70d02) (ReplayFast.packedGroup 6 0x47202ac9bb1386002461689c118da004400180571362296c06183db00aa28fc5ef82d4814f021c15d81ad0499028e0018057067e270c0048503044d000e4e189c11046000a040c17b0101015e4dd89c300ae271c5e0808c80af028c02b80c5137e270426680d1015e277a051c0c5137e015c2668201137202bc4e04057818a26fc4e089c3136a2e140658057040226c400b808b0192086c4d981590e79015e06289bf00b6140c02b89990569015e04689c3136a270402b81a7190632aa02bc9c30a3a26e406289bf0a06034c4da8b850cca270402b84d513620f641d983510b3e03e415e870302a5015e06289bf137a0cf41c189c300b6034c3388d0d0a3a31040048c2d17be028c5b681d10f8e2304141880d011a140c02b83ff1ab606dc4da8b85126219942e98d4713823614159839f13f21f644d88dd707aa2d6c17383d90ae601f4060805905b2173c43d8a2d15ca024401285ed15161f844ec82fb0e2603541758d65117a029c00586a51b861a8462d8c6d016903564e18009185a15cc6368a3880af05c402b40a3814626d2069c9b5138226cc068851d014503464e1811d00b5032e4e1805b1382147c06880cb0a3e270c06289bf136a2e1402d89c1137a0cf4064811c81a304744e1805f1365032e4e189b5034e27040468c83195502e64da858d01721562064c6650406080455589b90efa17fc1608b78818b270c41189c0818326d433282250daa2e9c19580410225015e4da89310cca05d40878057017304f436840b597e6098a059c25b0c6902c633e89aa815f270c4d988790bc60ca4418883505fd029e0ed80a71bae01ea053c08d1782270a051c9b90efa270c02d89c10bc617846678b47023a147c0ac409f98da2f7c5b681d1136a174c4e18009185a0b9c1d2409d85ea0abc3f0409982ca05b42f389aa812f26d439b817e8073023401c89c2811b02344e088231385023e61685b705c502364e2808d0cce26c2046c9911385004e11b89a6801f26ec00982bc800f2f7c16a89b50a46001c00785b5136e287c2e98a94800f30b40034081830618b409b407b8e42064a03cc1db138a370c294825f06aa047a038c2011372022c01a89bf010e0f6410180c905820aec09889b480d7140c63a4069857a26e2033c229144e08ca012c9c11ab6009202fc2031861016e4e08187000500ee05b8886805f1f8c4de87ef00761f641c0835b137e000c238847508ee06fc017808b0a06264414b405980b226f40828673104626fc04385eb0eda06fc599811d133626e400b82390a3a04a44e3405980b226bc4e38673020a021c2f5876d037e264c4cd8c8b1371016641189be8097055404d4049938601644dd404381fa270201ecdc3138a002c4d78dd6807325240b3402d8402208c08e823b137d00ae10889b2805332f417a4025868a06e42d98cbe803b351c6ad8346802326e46218ca4801b1f1c0e5400797be26d416a85230411000e4e18003138a26c44c886668007000c0df89c2800b26f41c083728007000c4dd8007136a270c008877d004a2a1c4df8007136a26ec4e18009001a26c40028011003a140c0438673057a02e433081330655009649185e90bce273c3f58302800b000c4dd80110efa00744df89c30012140c4d88087000e26d4339892313661d142f18a87001a02e4330805b0526025c10986d5138200143068bd8802300744df89c30012140c4d880870006001c4da89bb0ce626e4100800d005226fc00389b51376270c4dc8201001a00744d880870006248c03389c70ce6049c01289bb0006270c6448d0d000e26d42e98bdf1362310c03688c105aa2bfc0048c2d101a26e425f8af71a8e31b450f809115ca06dc16c887b1b0a248c0338dd70ce626fc1738a8f07360bac1c582ef03ce0bc4008881c805326cc3a280b900b605544f5402593621d143308155065500764df85031376000c00389b51246019c4e389b1016e00744d980b101661d0401289911385009601289b904020a9a012c9c30012140c4d88087136a19cc49186170efa22144cd82bd139e2a1c54b830711de05a4006813d0b3e099402086ab0b1900764e18991137e001c4da89bb138619cc006800313621d144918067016e021c4e3801d136226fc4e18009010e001c4da89bb0ce6000c3a286e1001a140c0f583b7049a017c23c822b0256108c6e189a91246019c4e382b30c6a32241c38bdf11820b5457f8c2d101a31b455a82c9016e34346c28dd70ba6351c3f788850fb226e46218cf7097e094c036876d0076289450f802d06ba207c1b681470626052c10c401d8ac20c1c163889d137209744e081170b1e0992006c3d91361000e4e18c6d001a310400189b7001e30b416b8bf5000e26d44dd867317be26c46a3802916b62ad416a852305b21f1c14c86e9004a1f8c3ec87ed0fd626f46868cf718e6269c57280910706207c4d98b6d07162a8c42482cf05de1dc400e82bd01f6010c6c28dd700d100764db800f137e26c41ec801d0462005c28180870d8e2de42308aab030a0e7c6c289c11ab6090c6e181f0804b001c4da8003137619cc00e8923169e2a5c48783070812227407d89c1000e26d433989b1057a130c4df8087005627a41ed844d019200944c88033937e140c04383b703d6027a012c9bf136e003c2818087013a1a0405380b908861114107820d0992))) (q (q (ReplayFast.packedGroup 6 0x53428e811c8053270c00889b300be00444d989c31376270443c802913720ca4017851f02b21cf2017c9c1138604740014029937e000c4e38999191500864df89c1002226cc00187ef067e26f444087c5138e26e44c98c8a802326c402a89b1008600444dd8b31137e0f6401480190042040c01789c3137e140c4dd867f0f06178c4c9816a805f00bc04689b51246270c33f82c100a617a42f3803b0ab6010463c85590c4e1abc63e402f937e270c00480030022188404581e10c6900a64d88003002226ec59889bf00720f644e18009010e0cfc33f862100521d1404a831508b603cc0264029800e015c67b89b1000600444dd8043136a2cc44df80391a1a207c1ec89c30012005c1c18c2d17be230414185d30cfe18841f88d5b1b0a2db417381d116b60d0403e8a7f007a00a44ec82fb00921fac48487ed005e01b44dc804b00e6278407d4049800600444dd8043136a2cc44df803900ae0f644e180171a8e12ec19f808d12462f7c33f86211092270402c8129138e01d4162881d12ca036402480d480ab26f40448039137d014e4e182bd013626e2026c0e70cc100e61ec89c3010e023402189b5124626ec33f89c112921f8c4d78c83007211bc44d89c7113e17a42c9805300d20992021c00300221884021802c807b200c53f8024803b356c04e4011936226ec00e803d002e01544de804d136a01c407880ed01d6035c079896100f2270c0048017137e021c4de804d136a03243328003067e0f6428185e300c60b043b6859f002219c41b6824d069e0ec203cc665137e0f644e180870bc61e0c4dc80df138e375418b876d006101c601e8055003a26f44e18009002e26fc043804d136a032433283d90a06018c16089910309004600889c680c7270c3c18316809b000c026802c80ab015c01e89bf07b2270c00480870a06005c00e85e300060154031807100f2018c01e89c3003a178c2ca89bf07b200240438783138221e42e5810b05fa03344da86650aa101e64dc807304160cbc01a807913861e0c332852d062d01e64da82bb0b5e31745aa407180c600f44e1801d0bc616544df83d9010e1e0c4e08879000604bc33280710b96042c066855080e326e403889491386014c4e040719386000c097808d135e271a031c03d1386007400b8003011a03c40758961025e018c4e18003007a005c4b0812f0cca08844e0801d0bc626fc1ec80870f0625443a289cb0b3e0ef4199406381be26bc4e34055802e08344b08070807b270441189c28047270410182010abd00766368b6d17e6270c004805500f226d45ef85d30996020c4dd89c317e6351c4df8087002e2f7c4da89c116b6212400180c91ab60074003805719ee08fc6b285d3109227044e180091b0a22f40708d711ae630341e488530512216412880231386002404385031092000c02b83df19ee27040468c2d097e06ac15682591886122456f83a11915008e4dc8c41011d007600e80990a3a047200ecd8500ae33dc0038575138600246168bf3051e29c44068ab514fe0ce411f82ef13b20fc4401801d05f601ec1ec89c11372310407b809f0ba6000c02b8cf7011a270c0048c2d055a1cec44b89650ea6008c0ee803d00c6342a04fc6a10d4a0a042f64099811a270c4d789c680f702344e181db00f626bc6eb4089863e2702041c86d138501e626689bf05ba270202acbf300ae33dc00389c3001230b41478b6d14e2203455a8a7f07e2200c4e089bd1a1a0e0c40f8cbd003a01542668823137d0156003805719ee343440f89bd07062d6c04689c3001236144da8bdf0ba6132c40e833505de276417d89230cd201544e18823138101564df8d47002e209c03a89bb011a224c4a08057137e0f644e18009002e351c33485d3000626f419f83831a1a2db44248cf7138230b46c2812902ce1fb40178d5b00aa12fc039804b00da2ab462182210112082c03c848f0f4101d66c2800700ae33dc686881f137a0e0c19a882707b2021c28189b500060cfc4e0808d138e375c3388abd0e4226ec6ad807b0192030435086a51ae235cc0a185ed10b21b643a980b90686002a036c08d13860264169405593720f5c169404990aa310200ec1f9003900b64e18009137e005c1ec8074801b30b44dc8c43097e0032003c007013e001c4d989c1099a0c7c4df4011937602344e188850251001e00389c30bc626ea003c0551382270c02489c30012001c63689bb136201544e08003185a199400889c1138614ac41189be802326240088745005901264da852b104626fa003c9bb18da000c4e1800900ae26c41ef8055138230b44dc8c41014e26d45ef85d316b6001c0368bf3143e020c62b8c59112e25940ea8b6b015e02b402440af84d626f419f8b31062a26fc22d808707b20f8c07383e1019e09cc2aa40ad8f0627042e589c310f2165408586650e0a1c0c4e5849f138626fc04380ad019e07ec55040a79386270402a852b104626fa02ac0a700aa26c2053c9bd1362270c00489911382208c4df8503010e015c1ec81eb12b6005c41a883118da000c02f813f014e02bc06b89610442212c0208745018d02be5b589c3138220d4418813f001230b45ef81d10022045c639405580aa26ec4e089b90f8a16544e18823106220d44df867d02be02c404383d90e8a1c0c4e5826480ab27044e18003011a080402a8adf0a3a) (ReplayFast.packedGroup 6 0x3c53189c110621cf407d821b155601bc160801c800726444e14001938602344dd800d001e26bc04689bb001a001c0078a631382270c0008005000617a439e40039386000c4dd805b136e004c4df819103320c8c4de808d001a001c0078a63138200445848aab06de03744d8812b07b6307a008c05b08fe000c02d89b7002626fc0c8819909060a8a002c001000626dc4de805b0016004406c8213067e000c02d89bd136e12ec00240118002000c4db805b137a004400089bd001e004c4df850300b6000c4db8015041e0e7c03f82b500320cfc02d401986de10ec00c40118bae116c00883148033002c00989bf0a06016c00189b706de039415282db05be0c942928521024a256a000c9bd001600641098011138626ec02d8003136e00644de8051011a0034003800f14c6004c4df819b003e03bc07180f50a6e02fc00080fb002626fc4d880870036001a00fc9c30012000c00589bb00b626dc00989bf042603640cc819b011a0034003800f14c627044c0850316f6008402d80030016084c5bd8013136e03640cc80bd003e005c4d840218f4a0574055801f000203ec4d880870a222e4c02280528023270c02d8003136e002402884bb002202a45348013137e140c010800d0ce626ea010c9b1010e14440338203058207d200fc9c30012004c4df85031556082c03f822c8033000c4db89bd138626ec02d84bb011a0034003800f14c6270400989bf0a0600640cc81910646007c02e806508fe120c2428477136205241bc835d010e03740a988e3183d007e4de80471361006600189b7137a014402d84bb0032270c0098061001a26fc4dd89b1010e17ac1ec876d0039006619d80ef01c6006200dc2bd0899006600989bf1362021c067400f802626fc4e180091362021c4dd805b000626dc4e384b507fe002c28183df002e003c00c85e30bd626cc109862101b2054404582a30646082c01b823d0a72256c186801b0886147c1488a3109060f040f48912803326ec00689b1001e006433980131386002402d8003136e188404589bf07b2021c0058007057a167c03588e48033003c4d88013138600244df83d9010e00344e0800b000e26ec4d98bd90efe2d1c00c89bb0ce6003200cc2bd00d6084c3f4876d1335003e4d88013138600244df83d91376003400385030032007c00789911385003e5b78033004a270c4dd805b001e26f44d880130012005c4df83d9010e000c4db8503011a02dc2f1803b009e03344d980410042004c01a808a8043008c28886730041009601289c31376016c4d880130012000c4db8007137e188404586350ce60af2012c9b30efe2d1c0b5818d0c6900864918c12801f270c4c889c71362004c4e18009002e008400189bb00b626dc25a8621004606440ab89130442022c1ef89bf07b2021c4e080070a06256c0378085056a0efc15b851f04e2048c2218291146220c407d800e8047004c4df832300ed00864d989c1138626ec00388750c1216443bf85e30cda1c0c199400d9362270c4dd8003136e26d402d84971382002c0038013137e0aec1ec800d007e025c1798bd8803b001c15589ba8037083c4e08007002626fc04985cb04fe26ca005c00b13610036009805b000626dc310802c8017270c4c88013137e021c28183d903d5001e00989bf138626c40998c6d004e375404689c70a52001c6e18d85005611e400989c300b600244dc800305ae0b4464384bf188630b45fa802903ee00844de8b5917be230461787c715ee0b6443d8d0d001626e401089bd004626c2005cb6b15b200345728025139a1c4c6a380911362006c3f989c1151e2a9c175801d13b2002c4138b5b04c500ae01489b1004e37544e38021137a270c00489b90402004c4df85031376016c00189b7011a00c45aa852f0426178c4da863517ba26cc33982c10c660b6c0288696805326c40138dd5138e00844de89b9002626ec00189b71386006401880b70bc62bf2013c9b9002626fc4e1805b1322322a010c013137e270c02d89b90042271c4c88c8a804326c44dc80210026270c4dd805b011a26bc1764021937200844d980231361008601089b88047004c4df805b0006005c11c4021938626ec2f18013137e016c00489c10f6e08042818003136e023452d87e3033a26bc49f889307b6009c5e489b5123204740d682570932328419f8ab104a9004e4e188231381001e00389c3136226443334011817a02ac0eb400781fa2702001c9c31382208c00889b31386000c2f189ba8007270c4e08011136621e4046802913761e0c0158011136600a401180211362270c00489bf0a06270443c800300ae004c00889b30052008c4d889bf1382270c43c8009000e172c19482370c8a26044d3814d07120c040594007805e375402b8383002226cc0148023011a14a44df89b107b233dc1f88d471ab62dac00380031382270c0048d851372028c5ef80bb148600f401c89b10cca00444d987830052008c04689bf138600240b980810c6a0b0418b4039807219944e1801113661e0c1608316807318d403582a917aa370c3f089cd13b21c4c00589af020d004e4da82271372157c1948012805726f444081cf0b2a25343db846b07ce1f7c052802b03461d6c3bc8641108620e2017c9bf000600a401789b91332322a017c0111366008c4e089c310f2000c11b86451302)) (q (ReplayFast.packedGroup 2 0x270c4c88013137e000404389b08003270c4dd800d000226cc4e0800717b208dc2f188790b961dfc2fa800713761dfc4e180090bc62d1c4e0800b002626fc281825d031626c40c782c113d201ac31a83db076e09840508a6c8003004c0008017136100060008003002626fc4e180090a0602344dd800d000e) (ReplayFast.packedGroup 0 0x4e189c1036a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000080000000000001000000000000000044020000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000080000000000001000000000000000044020000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000080000000000001000000000000000044020000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 86, 90, 156, 211, 235, 250] 0x400080000080000000000001000000000000000044020000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
