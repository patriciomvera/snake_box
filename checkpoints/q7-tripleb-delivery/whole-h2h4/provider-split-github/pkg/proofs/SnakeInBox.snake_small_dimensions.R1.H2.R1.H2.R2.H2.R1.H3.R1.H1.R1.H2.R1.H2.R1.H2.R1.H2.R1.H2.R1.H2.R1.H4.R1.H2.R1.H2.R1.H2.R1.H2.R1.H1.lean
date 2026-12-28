import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf25dd256)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11b806)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13b846)) (leaf 0x1d239c71867)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xda19426845)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10ce12266)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x124898)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x143856)) (leaf 0x1de3ac738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22e44c889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1005f93f0)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc758730c)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13666527e)) (leaf 0x1de3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba354668c5)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x117e2826c)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xe45c1380)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x153ea028e)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 3 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfadee25c)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc05792f0)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12f65727a)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023fc4087f)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xce19431823) (leaf 0x111e1c436)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdedb624c)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x14c69128a)) (leaf 0x1f63dc798b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f899) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x105e04406)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xcf597242)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b66f4dc)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11fe38270)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xeadce252)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x15d6b3294)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [123, 125, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12d82a)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xbc5712e0)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13c8c8)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0xea1cc2a853)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1348b8)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0xdbdb024a)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1448d8)) (leaf 0x2023c4778e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1035ff260)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1386694d0)) (leaf 0x1f63ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11be3026e)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xe75c7250)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x149862)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 38 7 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x6a054)) (.fork (leaf 0x1422644b889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12f82e)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xc3d802fe)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x13365f4bc)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x17a2d4568a5)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x114e22442)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x12789e)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x14f69728c)) (leaf 0x1e638c698b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x123816)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13f677282)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb355f2bc)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13a844)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xee5d53a8)) (leaf 0x1ba3344684d)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x14b8e6)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 37 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf45e1258)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb956b236)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12964b276)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xbe16c2784b)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10de14266)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd95ab248)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x108175) (leaf 0x145e84506)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x12620c09803)) (.fork (leaf 0x17627c4d88b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1025fd260)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x120890)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1376674cc)) (leaf 0x1f63ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c678c7)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1378be)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe65c5250)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x1566a5290)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 38 5 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x4e01c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xfbdf03de)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x11e88c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x13165b27a)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de33c5788f)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x113e2043e)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xe05b924c)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14d69328a)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xde19c17827)) (.fork (leaf 0x1c629c51883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x132834)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x10b139) (leaf 0xd159b244)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1418d2)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb155b2b4)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x121e3c272)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xecdd2254)) (leaf 0x1ba3446688d)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x15e6b5568)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 5 (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023fc60881)) (.fork (leaf 0x16625c49883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf85e925a)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x11d80a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12d653278)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xee1cc33863)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x110e1a268)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdcdb224a)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x149e8c288)) (leaf 0x1ee3d4798e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x131832)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xcd593242)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13a66d4d8)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xda19422825) (leaf 0x11de34270)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1298a2)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x19224444809) (leaf 0x15aeae292)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 35 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [122, 123, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 39 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x79072)) (.fork (leaf 0x1722644a889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba15429845) (leaf 0xff5f725e)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11f88e)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1346614c0)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3ac568ab)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1368bc)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe35bf24e)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x14785e)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10ae0e264)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd55a3246)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x141e7c284)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb5563234)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x125643484)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf05d9256)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x161ebc576)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 41 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 33 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(prev h 50 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63cc758db)) (.fork (leaf 0x12223c46889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x10914b) (leaf 0x12c8a8)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xb8569236)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x128649276)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xde19c27847)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10d613266)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd85a9248)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x145683286)) (leaf 0x1fe3bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17627c4d893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1308b0)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xc8589310)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x136e664ca)) (leaf 0x1f63bc7586b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x118e2a26c)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1288a0)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x148860)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 38 4 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x7)) (.fork (leaf 0x13e2644b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfb5ef3dc)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13065927a)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2bc4f88f)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11361f26a)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdf5b736c)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x14ce9228a)) (leaf 0x1ee3cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xda19416825)) (.fork (leaf 0x14227c48821) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x106e06262)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x122894)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13be704de)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f63cc758e3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1398c2)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x12a824)) (leaf 0x19a32c4684d)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15deb4566)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [123, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x12e25449883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xf75e725a)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xbd5732e4)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12c651278)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x20238440861)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x110619268)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdc5b124a)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x148e8a288)) (leaf 0x2023c4748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x121812)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1408d0)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x138840)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xe7dc838e)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x13224444809) (leaf 0x159eac292)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 43 5 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x72064)) (.fork (leaf 0x1b22644b889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xfedf625e)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc4d82302)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x133e604be)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de39c578a7)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x115623444)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xe2dbe24e)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x15069928c)) (leaf 0x1e638c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10a60d264)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd45a1246)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1428d4)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb4561234)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124e42274)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x12b826)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x1616bb296)) (leaf 0x1fa3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 50 5 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x16224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf55e3258)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xba56d236)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12a64d276)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a233c2884f)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10e615428)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12581a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x146685508)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x102dfe260)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xca58d240)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x137e684ce)) (leaf 0x1d638c5586b)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x11ae2e26e)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0xe6dc6250)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1576a7290)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 38 6 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x5a034)) (.fork (leaf 0x1ae27c4b817) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfcdf225c)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xc357f23c)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x132e5e27c)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c4f897)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x114621440)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xe0dba24c)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x14685c)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x10960b264)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xd259d338)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13e675282)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb255d2b8)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x122e3e272)) (leaf 0x1d239471865))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xeddd4254)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x15eeb656a)) (leaf 0x2023e4748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 49 7 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023c460881)) (.fork (leaf 0x16a2644a893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf95eb25a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xbf57723a)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x13d84a)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2023e440879)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11161b268)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xdd5b324a)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1458da)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xba1540e815)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x105603262)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xce595242)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13ae6e4da)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3ac728e3)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11ee36270)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xe9dcc252)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14a864)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 39 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x610a212422843084)) (.fork (leaf 0x1722844c889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xffdf825e)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc6d8623e)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x134e624c2)) (leaf 0x1da3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63ac5d8ab)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x10a163) (leaf 0x11762726c)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xe3dc037e)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x152e9e28e)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2ec1f83b)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1338b6)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd65a5348)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x142e7e284)) (leaf 0x1e23bc678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb6565234)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x126645274)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x1626bd578)) (leaf 0x1fe3ec798eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 46 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 50 7 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x19e2bc4780f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x12c828)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb7d68236)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13b8c6)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xea1942a845)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10ce12422)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd7da8248)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x144e82286)) (leaf 0x1de3ac738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xea15429815) (leaf 0x130830)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xc7d8830e)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x136e6627e)) (leaf 0x1f63bc758ab)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da394668c5)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11862926c)) (leaf 0x2023846c8d1))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x128820)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1546a128e)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 11 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 42 4 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 38 4 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x85)) (.fork (leaf 0x1aa2d44a815) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfb5ef25c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc0d7a2f2)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12fe5827a)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3345688d)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1358ba)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xdf5b724c)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x14c691520)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4c821) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x106605262)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x122814)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x13be70280)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3cc738e3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x139842)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xeb5cf252)) (leaf 0x1da374668cb)) (.fork (.fork (leaf 0x19623445883) (leaf 0x15deb4294)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 39 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1a22c448889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12d8aa)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xbcd722e2)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12be50278)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf61cc2d853)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10fe18268)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdbdb035e)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x148689288)) (leaf 0x2023c4778b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15222414809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1035ff3fc)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xcbd9031e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x140850)) (leaf 0x1f63ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f63ac6d8cb)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xd219422825) (leaf 0x11c63126e)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xe75c738c)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1498e2)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 43 4 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x6b056)) (.fork (leaf 0x1722644b889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xfe5f525e)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc4581300)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x133e6027c)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3945a8a5)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11562326a)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xe25bd24e)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x14fe9828c)) (leaf 0x1e638c69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x109e0c416)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x123896)) (leaf 0x2023045e8b9)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x142854)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x11a804)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13a8c4)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x160eba296)) (leaf 0x1fa3ec798eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 50 4 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf4de2258)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb9d6c236)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x129e4c276)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xf61ac2d84b)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10de14426)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd9dac248)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x10c175) (leaf 0x146685286)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14620c11803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1025fd3f8)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xc9d8c240)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x137e6827e)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee39c6b8c7)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x11a62d26e)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xe65c5388)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x156ea6290)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 38 6 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xfc5f13e0)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x13e84c)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3545a895)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11462126a)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe05b9370)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x14d693524)) (leaf 0x1f63cc698b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xee19c1b827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b3))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x108e0a264)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13de74282)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb1d5c2b6)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12263d272)) (leaf 0x1d2394718c5))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xed5d3254)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x15eeb6294)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [125, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023e460881)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf8dea25a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x11d88a)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x12de54278)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c440871)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x110e1a432)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xdcdb2362)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x106a0b) (leaf 0x149e8c516)) (leaf 0x1f63d4798d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1318b2)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xcdd94242)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13ae6e280)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c728e3)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11e635270)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xe95cb252)) (leaf 0x1d633c6584b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x15b6af292)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [122, 125, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644a889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xff5f73ec)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc658523e)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x134e6227c)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3ac578ab)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x116e2626c)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x1478de)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xf61cc1d833)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd5da4246)) (leaf 0x19631461883)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x14267d284)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb5d64234)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x125e44274)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf0dda256)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x1626bd296)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 37 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 33 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14224447889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xf3de0258)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb8d6a236)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x128e4a276)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xba16c2684b)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10d613424)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd8daa248)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x145e84286)) (leaf 0x1fe3bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4d893) (leaf 0x154878))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x101dfc260)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x120810)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13766727e)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be35c678c7)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x13783e)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xe5dc4250)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1488e0)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x87)) (.fork (leaf 0x1ae2644b893) (leaf 0x150870))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfbdf025c)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x130e5a27a)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be33c4f88f)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x113e2026a)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xdfdb824c)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x14ce92522)) (leaf 0x1ee3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x15a29416825)) (.fork (leaf 0x14e29451883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x107607262)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xd0d9a244)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x141852)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12163b272)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12a8a4)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x15e6b5294)) (leaf 0x1ee3cc6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a625449883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf7de825a)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xbdd742e6)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12ce52278)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xea1cc32863)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x110619430)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdc5b1360)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x14968b288)) (leaf 0x2023c4748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x185703604))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x103e003fe)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x121892)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13a66d280)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1388c0)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x129822)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x15224444809) (leaf 0x15a6ad292)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 43 6 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 39 4 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x73066)) (.fork (leaf 0x1422644a889) (leaf 0x152874))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfedf63ea)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11f80e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13466127c)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1622bc568ab)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13683c)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xe2dbe37a)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x150e9a28c)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10a60d418)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd4da2246)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14167b284)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb4d62234)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x125643274)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x161ebc296)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 45 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 10 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 50 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1a224446889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xf5de4258)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xbbd702de)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13c848)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xba16c2a853)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x134838)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xdb5af24a)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x144858)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15587a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x102dfe3fa)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xcad8e240)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13866927e)) (leaf 0x1f63ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3ac668cb)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x11b62f26e)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xe6dc638a)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x157ea8290)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 38 7 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x5b036)) (.fork (leaf 0x13225c4a889) (leaf 0x151872))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfcdf23e2)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc357f2fc)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13365f27c)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e2ec4f89b)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x114e2226a)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x12781e)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1468dc)) (leaf 0x1f63cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10960b414)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd2d9e33a)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ee76282)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12363f272)) (leaf 0x1ca38c62865))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee5d5254)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x14b866)) (leaf 0x2023e4748b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x20238460881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12e82c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x13d8ca)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023f44087d)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11161b434)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12689c)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x14be9028a)) (leaf 0x1ea3cc718d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f899) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x105e04262)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xced96242)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13b66f280)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc728e3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11f637270)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xea5cd252)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14a8e4)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [122, 113, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 39 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22844c889) (leaf 0x153876))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xffdf83ee)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc758723e)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13f84e)) (leaf 0x1f63b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x11762744c)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xe45c124e)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x15369f28e)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x20230440841)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10c611266)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x124818)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x142e7e4fa)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb6d66234)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x126e46274)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xf1ddc256)) (leaf 0x1a233c4784f)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x14c868)) (leaf 0x1fe3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 41 7 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11bc255846a9c8f05ec43d81769c8b19bc465866c9c871fd43e48777102139062968e389c7f15742af88449c7b181446486089c771b843718d829c7318543078d869c6f0ed409f810d02e538d62ed87810c0138ce1f686150bf138c61558e2f87260daa716c6a90d662112715c395105d389633a8e249c5309f41348e27846208cc6c04d5b9ab61944712c6791b0d388e0f68d809c4320bc1c9807502a9387e24386e308d5387627488b509c5386e05580ad1b0938663ee87cf06e5385e3f288329c2b188c3138d829c2701d44174d5b906219346ad86509c2308a41128d809c1f20a41418e0d80ce024a705c393106d3826117822d1b01381e6348c789b97372c5774e059b962bb2701cdcb15d538066e58ae89bff372c5734dc59b8a283a6fecdc5141937ee6e28a0a9bf337145044df79b8a281a6d6cdad140137d66d689fe9be736b44fe4df19b5a27ea6f7cdad13f136c66d889e29bdb36c44f04deb9b62277a6f4cdb113b9379e6d889da9b6736cc4c44de59b66261a6f1cdb3130937866d989829b7f36fc4b54db99b72256a6efcdb912b136ee6dd894c9b5f36ec4a54dab927a36ac6d7892e9bbb36ac4954ddb906e1f946ecc5a50e29375e22688090aa1375624284e69ba713ac23a84cc9ba320d42c687250ded32e665c8d809b9f362c20f862d08353736050882a9b972b8c6c78ae49b93279423e89e69b8f019c0304da58dca1b9c6c14da7900a1d526dac42d106536c64eb8d8d13b136b64fa89f71b53122441780e5106d36de4f2886713cd36f650884a7142537165018d951409370e4c68dc31b8236cc4df8dc512f626244cc8dc31382267c4d44dc5936226bc4b8886112e5370e6e18dc51b66262c6e0897d1b7a25bc6dc89611b6e36a46d68db11b6a369c6d28c7718ea23c26d2cda511fd369e6d3890c9b6b36d448b4db19b6224926d6cdad126936a66d489449b6f36dc4a94dc5931a26726e1c99f135936ae6d589191b12246a6d5cdab123936ce4bf8d93130137066df8dbd12d936fe6df8dc11b6636bc6d5893f128224e4496892f1252247467f891a9b8336ec4a74dbf9b7225726decdbd1b7636dc4a84dbd9b72257a6ddc9471b2225226dcc9551b16255a6dbcda91b66250a6d4cdad1b5224ca6d6cdb11b5a248a6d8cdb51b6224526dacdb51b6e31d463988ee9b6f369447e4db59b4e242a6d9cda91b5e24c26d4cdad1b5224826d6cdb11b5a244a6d8cdb11b6631cc63888ec9b67369447d4db19b4e24226d7cda91b56247a6d4cdad1b5224426d6cdad1b5e31c463788ea9b5f369447c4dad9b4e241a6d5cda9121e36ac6d68c6d18d6239a6d6cda511e936ae6d389029b5336a46d58c6f18da23a26d5cda511ed36a64828da7904a24026d2c82111e5368e00488a100153686004889f0015367e004889d00153676004889b0015366e004889500153666004887f0015365e0028855000d36560028853000d364e0028851000d3646002884f000d363e000884d00053636000884b0005362e00088490005362600088470005361e4138823108136164128821107d360e4118827107936064108825107535fe005881f001135f6005881d001135ee005881b001135e60058819001135de40a800a9aeb204c0054d73901e002a6b8c7ef001535be3f6800a9adb1e5c0054d6b8f2a002a6b4c7930015359e3c8800a9acb1b0c0054d638b72001a6b0c5b7000d357e2da80069abb16cc0034d5b8b62001a6acc5af000d355e2d680069aab16ac0034d538b52001a6a8c5810005353e2bf80029a9b15f40014d4b8af6000a6a4c5790005351e2ba800a9a8b15cc0054d43893a001a6a0c49b000d34fe24c80069a7b125c0034d3b892a001a69cc493000d34de24880069a6b123c0034d33891a001a698c48b000d34be23480029a5b119c0014d2b8882001a694c43f000d349e21e80069a4b10ec0034d238872001a690c437000d347e21a80069a3b10cc0034d1b8862001a68cc42f000d345e20c80029a2b105c0014d13882a000a688c413000d343e20880069a1b103c0034d0b881a001a684c40b000d341e20480069a0b101c0034d03880a001a680c3e3000533fe1f0800299fb001c1ef800499f7001c1ee800499f3001c1ed800499ef001c1ec800499eb001c1eb800499e7001c1ea800499e3000c1e9800099df000c1e8800099db000c1e7800099d7000c1e6800099d3000c1e5800099cf000c1e4800099cb0f140044ce387820022670c3a10011337e1cf800899bb0e740044cdb83c2001266cc1df0009335e0ee800499ab076c0024cd383b20012668c1b70001333e0da8000999b06cc0004ccb83620002664c1af0001331e0d68000998b06a40044cc381da0012660c0eb000932fe0748004997b039c0024cbb8192000265cc0c7000132de0628000996b020c0024cb381020012658c07f000932be03e8004995b01ec0024cab80f20012654c05f0001329e02e8000994b016c0004ca380ae0012650c0550009327e0298004993b01440024c9b809e001264cc04d0009325e0258004992b01240024c93808e0012648c0230001323e0028021000d3236002801f000d322e002801d000d3226002801b000d321e0028019000d321600080170005320e0008015000532060008013000531fe0008011000531f6000800f000531ee000800d0005) (q (ReplayFast.packedGroup 6 0x3e5a6dccdb9133e268c4c68f969fbf06640be4f0d971e3c345c84fdd83ee07f46c04fdb85021a741354fd9948613cc5224e6b9cd620d2737cda3075e0f1a651cca3193239ba7ebc0a310553f566c485c307fe0f926eac4eb1ba93f4e70e8f5309de361a7e8c7831f9f1d7446787549f273e4c49d4ea19d4230f27e6cea1187536e66dc89ba9f133e244b34f7d9efa25d27e5c8310b221a9c3264fc986b20d2c4214fc790620a042c886549f8b2d4c1108b549f872e3c33d8b909f8315a41fa84e89f7f365c6c24fbd95923e6c5634fbb953e29f45424fb996a6185c5aa4fb790721d043a287b89f6b1e341a988369f67038c1794fb1905e05747c282f3195a3cba7d7c7691ee13eb63048e3d05e2169c4194f779c723ddc6c34fab876e05f27d4c7c90f8e21127d3c26d110e099a7d2c6770ce621127d1c6250c5238be71788389f430d5c07b832e9f3f173c1f585f49f3b12ac2588d829f3706744174f99830605d26d5c141027e36026e1c7831c95379612d867b106136ce25f84c11b0536c617788369b5b36241f24dc5897612d46c14db78b821d9c2fe4cbb9976333c6c04f959f2a36dc6e28dad1bda27cc6d88db3131a37944ca899f134d36ce4cf8db3135226f46e189d49b6f36f450e4f95945e28b47ca8db7143d3e566f689ef1bea37f46ddcdbd143537b66f68dbb1b7226f47ca8db3135536ee4e98db9137226bc4d889d1138a218c4e14db99f2a267c4d34f979bc626427cacde31bca265a6f1cde31f2a3e5c6dc8dbb1f2636aa7cbcf8912d13e567be89769f2724dc20189389f232b546cc8ad69f1f2c3c6cb8b109f1b2c742e28b1e9d873b0c4158bb9052a2eea761cbb91d862eea6dfcc190ee2306a750cea118723cf461b4ea1906a3a8461c8f49186d3a8675088389f1731646d08c5a9b8331846d18c629b6737944cd8db31efa37044bd4de59bca3e2c7c48dbe9f173df44bc4f8992c620b44b28e5910513e1e4198b010b4e2c0a7c2c155105d3e0e41a829b19813e0641687cd1eff11ec2904f7d92e239744b94f7b9b2636127bcc48509c93dde2c585fc9eeb1a9435188449ee735846c34f718eba23443ab4f6f8a4e20b27b6c47b0a4d3dae5ff831118013da63678f678ed21d6a7b2cda91cba05527b1c5c10ece1d6a7b0ce4b1b053d7e2718f531a22361a7aec8350dee231437c4f5b9056347c69484549eb33d442978e7c9eaf192c4184f558a3e20b27a9c4df1a66138a7a8c5310a6a38e27a7c8390f6e235c3df4f4d82be20ba7a5c75711761d7a7a4c37f1e7a20d27a3c37110713d16415844d1e8715a42294f4190721f9436c87b69e7f1b443698d829e7b1f6c4164f3b852209aa79cc3bb04d53cde2d286709e6b04cc08683bb033205ca799c0e102a93cc62e985d91b053cbe17e82ff1b093cb615c82b71b013cae199833b10853ca6761882a9a3720ac22b8d1b08a53c9e0ba817d10fa1542792c64d10613c8e1be82a306ed3c8637988349e3f2ffc3948c009e3b1a243458d869e37035c73a4f19906a0bfc06b82e29e2f067c0798e469e2b0bd443482ee9e27140427f88449cd319047344f118b8e360a750cc3718723a843e888309e1f139c45284e49e1b1a1c3408d869e17172437287569e13009c4144f078cd620ca782c6dd0db6360a781ca4914bd3c0633888ad0cd53bfe052882a9dfb19544184efb8b4a1e2c7364ef98626210a77bce7d0bed3bd6415819f014d3bce24387149de3309c6ce8c289ddf3464690845c9ddb21dc0ba4eeb905606640534e719a3e39c2774c1971d0d3b9e5ff8c010e5e1cc46c34ee5905606840534ee3814e20aa770cd870b16195276fc8330d6a391276ec29d10693b6e415885f01413b66135888f04cd36d6252875a9cbb39746da882a9daf2dc45be4ed5894a1e242e08ea89b372f146cd8bc69da71e243b04ec598863b12768c82b033e0282767ce250cd53b3635d88329d970aac1b54ec991220dca763c2a306d93a5e74b8c4c9d8b3a5c6254eb19d6220c2761c6c110653b0624f84871ca93afe2b485711d0e20ba75ec71b106d3aee22c88a508b53ae60e48595106934e62648d39098d3a763f28e9c9d6f11dc6c34eb58b2e19ba759c50308d53ac6129888304a93abe3c487589d5b12842b18eab89da139a754c75b11ca1d62753c4ed09e22112751cd9d1d453a965ff830118013a8e19882f9068e0d82750cc37070a30e274fc60b1152182274ec5a50ccd3a6e2fa88cd0be53a6634188449d2f311c6cf8c489d2b1dbc2e084af0eb13a4e2f185e70c093a46288850f1b053a0e31d8e829d1f1ff440b4e8d8b3a360a745c8370db2376a744c8330d6219ba743c13702e53a1625287609d0718e46c14e819a4e34ec6c34e7f89be22dc2704e7d8c22184c4224e7b898e22dc2624e798fbe1f8c4224e778b3a180273ac2e111060b8a739c8330cde23643344e719ac6361a737c0e306a2047a736c603119a1802735c5910f961bca6adcd5b106139a631f8d829ccf0eec1df8e658ede12943c48e638b821d62730c80d0b961d6272fc3b7077e20e436c875c9cbb01dc4174e5b9b0e38e42cb86089cb301ac2118830998320d416e82e519820bf46c24e2383e6388a72bc3ed09de133a72acd8d0a1611bc2354e5381c60baa728c8390a16393e3e787b89c9b13ec27f8e249c97121c26f4e499b1a) (ReplayFast.packedGroup 6 0x3cf41c288349f5f12bc7d750fb90721f2c3678ff4a1f300ac0859032a1ef11147f650f5850e1a9c41850f383fe08046c050f18daa1b5c6c150ef8daa43b62ce90689c8720c434e8f249b431a846d0855f1c8543ae414903b10ba40da874c0e120e5439e0349056a1cb2f845f94f8997aa2ec47c450e397262e7a870cb771705437e5ab8b6a9f1b3e345a150dd965e2d0a7c7cb2f16913e467c88f8ea1472a5455350a5952a2ab2853ca6d150142ae5368a869bcf379c52f4dbd9b7a28ea6ffca23147537ee6de8a349c03288c51a4fbd9f0e3ef45ac4f879f1a3e1c5a24f8d9f1a38046fd8dff15f13e367c68b309c0342a470090ab157d42a67c990a915513e4e7c990a7152d3e4e7c990a515053e4e7c990a314dd3e4e6f38f9314c1379e6f78de7149537be6de8def146d371e6c58c811c12371a6decdf71b7a289286dcd8b00ce04d40304eb389661b2c6c6848708e63aca86cc55f1b421a943bb87d710213a860d381689f170a641024dbf86be07327bec39b00dd37b66f689b51efa36fc4e54df79bda37dc7c589b69de33bc475050ada15a3a8286bcbfd181943565fd8c0ca1a72ff460550d197f6302a867cbdb17d943365ed8beaa1972ea46d750c9971a2e6a863cb8b173543165c68b98a1872e2c5cc50c196e22dfa85fcb4f16c542f65a88b62a1772d445b250b99bd22cea6e5cab31b9542de55a8dcaa16b2a3455050b394ce29e27cacf9514ad378e7ca8a549bdb37b46f189929bdb263c4d24e0798a2381a6f5cc4f1c0d37d66288c549bfb313c62a50b1a16228fa6ddd0b114793e568588f95148137e66fc8a26a16342c46dd8dfd1bea37ac6f689f0a16337e451550af9bf228a2703cc531c0d3a5e6228e969d4330d47504fcd98663f32778cc171de142b660a8ef09bbb304c6ee4ec3982237726d7cbb71b5d377e5da8dde9b372ecc6cd8ec3177d366e6cd8bca9f7b2d047c3cf8d165937a657f8de89be32bf46f84df395f637ca7c7caf71bf53e366ff8f8d1f1e2bd47c38b049f1f3e3c5894f8d9f1a2c826e5cac51b9538165618e049c072b047014f91957a38026ffd0ab1bfe3e4455d8fbd15953e467c88ad8a1572a94854ca93214f29fc852ca6b214729747c9ca471bcf28cc6f7cdbd144137de4e48f7c9b7b36fc6de8df71bde27a44e38de69b7b36f450a4dbf93663e2e4c789a09bc324a46f04dc1924e3782703ce071b823e2c62f4dc19b82319a703ce071b7e3e2c62e4dbf9b823192778cef1184a36fc60f4ef19de230b26eecddd184636fc60e4ddd9de230aa6d7cdaf1d862f0a6d7cd9b179d377e6ef8ec31781377e6cd8bcc9f133e247618bbc9f13366c5e44de99bd23e247c38b0c9f133e3c58d4de99f1a2ca26f8cdf11bd23e1c5854de99f1e2c626f8cf8d164d37ce6f98df11f0e2c226f8cf8f162d37ce7c68b249bf737ec6f98f87160d37ce7c78b149bf73e345914dcb9b9637ec7de8ad29bf73e445704e059c0a37ec7de8ad09bf73e4456f4e039c0637ec7de8ace9bf73e4456e4e019c0237ec7de8acc9bf73e4456d4df99bf237ec6f589ed1be537e66de8a189efb3df46fc8df11bd227aa7becdbd142d37866f08f7d1f12377c6d78ddd1f25428623f882ca13f0abc41b82a50d9a20d284ec6d708e6142c80e509b8d7a20ca84cc393072a3cdc41b50979b1a040c06f80ca9f8f09ec7e34f7989d63de284acda10fe62042794c76f1cc5424e84982951e51424e346826ca123363415080d10195423e6c5807500c142360998199077604340be4f1b906a0bfc78d4e8f8d621af41374da39b463a3a845c7e5106e1f9c729882e9cbf0eec72f508990721f3436a87b89c3f363470f4e319c6220e26e7c44f0a0a373a843c3551b460a3c1d683c6a10b20ac64f8c97014d420e0ba886f02f1420641685291156149a83fcd9505fe036c09080d701dd41f641c837311260dba76dcedb1dfd39d673a88349d831b8c760507b9b26021283cc373107141de1b58838a0eb0dd441c507385d620da838c525105941be291882ca0db14a44164d999b3215da835c24f106141a66c78582a0cf1bd441a50658e2e20da831c71f106d418638c88369b3f367c3f8505f9b2e16ea82ec715106d416e38e8836a0b336841e15057812e20a282acd930885414e3298830a0a319bc419504f8cd220ca826c6711065412e3278830a093363c0dc50478ca220c2822c2dd1069410e6c680caa0830944418503f84ae20c281ecd8b00c140ee04d8828a073024c4145037812a20a281ac099105140ce6c48024a063365c0f1502f85ca20d2816c2e1106940ae16f8834a0530bb441b502785ea20da812c2f3106d408e1788836a04336540774d9d9b3a0d8280fcd9100b140766c6846aa0370564417501982b620ba80bc157105d40566cc81aaa027057441750118dee20d2807c6f91069403637d8834a017368440850098cda20ca803c667106540163dd8838a0071efc41c50019b46205a7ffc7b710713ff6290882c9ff71bc441a4ff98f8220e27fbc7bd10713fd63dc88389fe7027c4154ff186da20e27f7c4591055391672288329fdb362c20d4feb88a620aa7f4c45b10553f9e22a882a9fcb115c4154fe39b460f1a7f0c303060e210a7cbc4a50ede132a6dcc8350eea3cf47904deb9bd636e44e689cf138a270c4cf8829016626bc4da89a3131a))) (q (ReplayFast.packedGroup 6 0xfc41f38daca52f141c4178139032e05ea94acfc5168e2cac59952879d2e3f3476292869adb16f42e18d829ad335a46b6905aa52717043ad52918e520c3c41b528f8ece1d7a7cac55710594a162c48f20a51b426c3588ed89bc737246f1928d14624a2c9428f94a51b36ec7ca528ba40a287a944cbd122522f4a6e4cdc9105947363c48c20a38f471c8e68830a3934724414528798ae381a942cdf92161453e8a78830a30f12948c3528381f649726acc3eb1f3e35642fb528181fa49fe1a7832ea4fb112c1fd912ca4f720a40c18029207149e61a79072a4ef06246f08ffca4eb03ec92a5273848e08f481c5271806e3c24819526f8e721cdc6c3526d86ba0d443ac526b820e04243ab5139a27220d2934c9c50166270a91cd23920b5499e13d8270a4cb161c7905263888e112c6c1526189de497e2528f96a3b71a748ed525d8082495292dc7890c014966124824d20ad495e6c18f9d08de463292ac0292065494e6838d0f1fcd494623784c6a24320d46c391210b1a35842fe524f8c3e1d8c2fe524d9abe3564825524b8f1210046e28d52a4933c2401a9032a48f0d4419752458ede3a12921c77508f639ea84ac76b212949060e0923aa47f1e242008600a47b129491551a79b06371424091a69a773ff469d9070a477075482452399aae417291bc37906ed48d6230845f108946de71c91b6a4670ce441a52318d8e40128dad1b50bf93ed67da8604a45f0e4c1bb522d80ea436a915c4eb08ea374c45184cea34301c48d052298662210a8cec1972339489e14591baa44b34746938fe6a3cf1f8c8f3522389d6361a8cbd007232e413468f8d86a44313b4271521f97f2435c8bf921d980e30247528bef17e9486e0f881eb23a948666908d191fcd485e5fa8c02a42b0e0c82c52138fe64362908c82d20de22c48384ded933e37b2907c2d7204948361f790389bc311ec4164dc19b820fbc6f0520b96662d1a904cbff0e723002903d057193640e2902ca43024a2912901c61522d548064198e251e0239142cd84291b0d469e6d291a6a3ff121482d8d4109cd3c067808832a3fb472c1c991b8a3f720dc6d88885204945661f6915922dd47e64168189235a11d469f84cca3ef19e42149008a3eb2f8c5fa51f3a312132a8c3c1890306461a8f8cdfd1bd547be3d387a30ea947b630a916ea3d702b441551e98dca477278ecb8f1e3a2e428f3c7851b4547963b78756a3c720b423a855d1edd478677e8d251e49477e2c8876722bd47762c29068a3b7164c8a851d98312060c3b78dd2a3af07ec0fa8d80a3ab04cc09a8d80a0f701cc83d51d38c0a231c30351d187ee181276ac76f1da9473e41b8bf11d4a43445fb8c0722fd47365788eb915e5472e3f28399106d47265d690f5175d471e578859315e545f617d917ca38b413468f9006a3870bec8dd51c18b221bf28dfca8f0a662a428dec8350d9e1d9c23c8e6aa377061c0c08842a3733fdc4729004a36f361c7bb858b236b228c2fd51b3880220aa7b6c1891eda20b28d8c41f1b0546be72c9038a35b20b40c484751edd46ae4e289c3017202fc6c251a9a03a360a69ecd3d1edd46968d2882aa34f360c236901ca34b067c7f951a3970e2e5a8d0c0632079467e5cb8ba4a33b041c0b9519b808644328ccc1d72091465e4198597209a357c305519583323a1a8c9ce391b0e165c3055191a1e6463e13d8268a31b131c68584cca3173e743ab4f979f2e462645884c8a30f0fb43b784ef099146165fb8c06a3070a4413351818b4a1e043054de59bca36128bfd0ad1d863a5c7e68dfd1d8a37aa8bec2f910853c5e0c18f16a2f736a48395179833220aa8bbc1fb03ea36aa8bac76f094a1e0c3ac517384da2224134517194e22a128b5d16b118e45c28b7c3ed22dd45c61fc87890c0d45be3b7916d8bee23042fc516b87f21e243025169883e3fb28b3c4011df536de71c8d870b1a36da8b2c4210cad34c66989080a2c720cc7128d870b2e41328b0c27b04d9457e7908d3d201945760b9886d02f1456e1f685f722b33444264515787d236b28aac475210234fc41784cd094e3ba28a9c7670b2245462fa8d0d0bf93b864188d5b1c4a1084770514f9c4a361c2c59052a28320d43b386c52281453619c8fa0a29710ac7f6514986920cba6dcc8350b2211ec6dc51478302064c0bc51459062361c712842120a5450e41581991fe53cf63ee8f3d1061348e7fe8d231edd450641a911722413f2e41887d91f9544fe2ab912f0aa144f66c18f5f1b5944ee09e813b21e544e623c87391ff544de3728da51b6636b289ac13721f944ce2ab84a10aa1444e1be9112a263030c06088429ebf12dc2598d829aa718043028d531ebd44be25684a91b0544b61f58daca2570a8414f8d80a2531ba441c82b50dbe20da893c4b90f121d52892c831083e1f647214fef9a3a349c7f74e439062164472151239b0e38e42cc860aa24320d4806900f0b1a11e46c34d5da01e3574790511f8d921b2c6c1511d8b0e41a288dc557095e154288ccf3d06fa3fda88bc7250e4e361a84fd09f05360aac41a91158f9a3fd2889cf3d1fe9444625787690ec1443e0f790f8a21b00a407a9032a21704dc4175109827a04ec6c0510783824122882c0df2085440e15982b11b01440609081231b0943fe1be8376a1fb065c0c180f302f93c5678a88369e7b) (q (ReplayFast.packedGroup 6 0x4e7641a87cd1e4137a641687cd1a4537ce09b92a0a5b311142248da4a4a349546c490331b060fbc9285155a2aa20b29b3d36710713ec67d888369b5f36bc96c50cd9b5e4332701ce031be536ee6dd8a50a19f42c452952d9a5b2433a8e3d2d917d1366e6cd8b93174537c66f891c71bd22cf29cdcdf116714b6e6f88b369b37366c96d4ddf974e377a965c399105d43be2b0882c9a933524877523b990648ea9a6ccef26994cee676933aa0f7323c83d51f9830647e28ffd1ff106d4ba6310841f25d149060fa8225248137666ec88369b471e1c6d1517f877e45fa973c39325cd472e41787e523964b2a93ec4a324f94e660c181891bc2133295dc5bd25754e5e0c181891bc2131a8f4c5c923d144d61db9134a72b18e487750f78a0a107c87b50f983e643e27d9c83707263eca6e3cc7b1b8d4e4e79e8386a6bb00fc9ae533385624cca7eac3eb1fa94c0e18b9302a08f411c41851e78d72479a9c8c50308de12a480e4f4987723d243ce8f46a71f3ae441081caa71b3964410806c9bff37246ff50e7a1ce20a29c5c82b00e63f5a7a6cda91e9a4e260cc882ea70f177c2ee8d82a70b1f947fc5383a1361ac4136538186860cfc421537f906a1f2c6ae537d8f9e3fda9bdc5071fe94de62378ffca46320e431287e524614dde5d28dde9ca320e43738e50a6eb100426f5373a2521b647f853718f063d4a9b7c8330c4e10ac722536d808640ca91dd10324754dae78286e7106e0e4c41c5239a472361a925d24b247d46e68dc8838a4971674925536989de1392805c7d720154d9e7f8903d26c948be09b922ea6cb0a9c1548d80a67b20d499e92df09623cfa9b1d33d10694d861488270a6bf0fbc2634eff90563f5c42c8efea3934724866535d81ea49529a8d35110663f0c418535b90563f5c42d8ee2a6b32e549abd2db1742366a9aac82b008a3b42911c4ef24454d4e6a08d86a6a32e3c12f8b90a33f2e1c8cf8ddea69f3a947738836a69b3cfc2c49068a5132d4c4468b54a1c7438c9444f118b9a3c429a5c6b726931004302534790561adc7f55345897e1b743aa4e358b4a38d279ecf3d10594d0e41b82ff01ba47ea9a0c82b03323f5a6ecc7811bb14cfe07c80fb1b014af695e8828a67b11ec3b48f20a67738548b45339a2fa02dc05e8f2e9bef20a44cf8df69b4715bc6d1507b9c3641ea66ad07319aa409299bc77b0f0e3e9299ac6330c6e360a999c22d037e079491d5331821e31ec0f9932f80564cb27f0c0af01623f8470d5229866a48a275dcebb10554cb68198d809fab128c7ea4ef997fe30047b58ef8a6572a3c9608a90a65304bc0988842a6070c0418a88371b0a1cbc9815327a5b22f9a992c5590ee6402a991d26f222e20dc990c0e123f54c7e41b835120e54c7641b835120494c6e1868729106d4c66228844f1b054c5e41881c520814c5672e9006a627389441950a1906a42847fd53118d62401a820c831207e21748205061906e418c45a9060a61f00ec76d4e599cb220a2986d26f1b223612985c5070f9e1f0a984c0d5105a155c28393078f9e3ff2982c0391b094c0e6c88d86a6031684834501b905e404c42f901aa5ff348c93752fd8f064bee2e59244a5f31dbc3b04ddb8f16376a79bc6b11e6d4bde2d085a3204d499641a8d8321e2499297acd831c7616842e390689f033e0441652f389421332978c6c70fca1f0a8f5c44d23d620a2977c82d01a603447fe87cd10693e062838f80995737346558ff2a5db3ee45ad52eb84f608ac8b94d5f8bfa45446af8d86a5d3111c8a552e790724b3441986351fed4b9609c882ea5c740e46589036a443159c9105149866245227f2c4011fc94b8605780b11085336e66d8d84a5bf11ec3b484c69f2715a48994ec790720df47634df79bda37dc93489aea15f38448c74f89889212b41fe912ca2ff0edc87d521f9d7235b483451cd8efa184c8e952a7a54e473490f52a7906a47345fc90d7254e45fa8e7d1cd239d432e8e6917ea39347248655289a51247247c44d9ba392366a6e4cdc9215d3e468e38f909be7471c6f94dc19b9237047c98aac9be3471c6f850b9a38e42e26ddcdc91b7537e66e48df89b7b37046e48dbca16337248584f879b92471c6e08f869f1b37046e491c71f193ef66e08dc9238e3ef45b54dfb9b8237246fd50a99b92370485452dd9b8237247c98aa69bcf37246e08de69bdf37246e08dee9bef37246e08df69bdb37246e08deca167378c85950ada39a42b2778d1cd1de137768e68ddc9d87473476150cfa512433a866d2892199377e8e48dde9b5f47245d58daea5b74a245eb52d9a5122f6275cc5931d7220c296bc397069a0a4c0d283ad1fc54b560709042a5a70c7c3b88ea8a5a320d46c28f2f038a40aa967c101020a3602966d1cb10654b2e41b92c981c6404a963c8311b064ae42c28f24a58b04340878d80a5873eec5348a70a58314dc2998d86a57f0cb460752bda06a215c82b52bb8b3e4772823d04b1182411a95cc62f0c62360a918c7cb24614ade200878b0c014ad63c188369cb3396441652b3877e201c84152b183d607c46c052af81f23e62956c807224d4aae418827b1d614aa62b484e8a54f301c6048f1f17e22fd2952c58f1b0d4a8e5ff926f18014a860cc8178a53f37046e48def1fb23c0a94ec21d043e210a94dc6b10d3147de8fb8832a533) (ReplayFast.packedGroup 6 0x2fd47e654c7833205caa62d3fb098d4be62e092f8a7ef20cc35d93f6a92b39748274fd39baa361c1fa8fd29f9b30247e6502da05e40b479e9494a987166c78054c18b223d5aa5fc7e1108937ee5188dfaa96f0a2c13a826a9bf737eca5b54bd832605f2876c58921d94e868689327274152eea378d84a9731d9c2e08760a96f3f6478150018d7e40029d0cbf717c6301c5fa93a1250d517641a858f28b94e562c49394a9673cc4a594d0f9a0a343c27154b58e961d447fa54b388021aec68d924aa9370e3491b4f099e12526aa58cf8d28e552be30388a70c1547c630c8d869d8b06540bb4fcd9bba3bc47e68e971d8a47c2872c83717de2fd487250df9f9a3b1294fc83906f20e3483c52a786f20dec4215475a8ea4a9aa35d46b131a4a7a8e7d475239d432ea3a90caa8e751cc86f4dc1931a51ac6e050c1a8e6430276bd4731dad36f64c68dbc9f1b2634a358f8c9bf726346fd50a9931a51ac85452dd931a51ac96e4de7931a51ac6f34def931a37ba6f6c98d1bd93c0ea358f02a16751ac8594de3a8d6378c5338a7a9d2f51d474b4ec5a8ea3b12a56d47316d952aea358a64a95351ac53154a7a8e62dba769c4b90ece201c36785c11da552966d98760a9471aec1fb9192a94338e48e9549f8d760ff4300549d9b1a389a720c5a520c53d667ac8e411cf9526e0199032a0eb20e483a88791fe152663f5904ea92f0a441334ebd906e12143938ebca08703448215495a7f63ff2a49c6bb247d524606c90429f7b43bc7764f87a8d651cc4c68f8721be4a247de5287a8ea3bc4943548fa3aa43f2a46d31b1b2649ba833d3fb20ce2374850548b88e64e72a44c4011a36354a6d3c78f06a2369aa43c6d91fa15216200878909c5520e1f89156a14b429485854819b52137aa3fc0cf1b0951f641c87cd26f551ee3b49430a8f31d9c3678756a8ef0fb46c354199a365062944d289167d51d64199475106e30fc3f58c40a8eb30fc9658c40a8e72d9ca398b67106618a45b45473906208ac5b44fbb95163eeaa38cda925961c4c8fd4d3d9a8634f2a37c165105d3a067fe8e8120e151b60689104a8d729649728a5aa58729f454492c2a8d320e41be82271fe1519e13e82689d8f20e41d982271d8d511e67483ff288d50d641c943520ed512e13e944a9ff30efc1db8ff8a8cb4c9c5fb54638ba2175c6c14db58ede36d2a30c80b28bf12e47e8545d906a1c94806545b894a50c2851d0a31f2151662cc8606a8af2a3c0b18a90a8ab06648ae4d63833203f40c183b502f935566aa8d6320c1514e137888b04d951461dd919ca89f50e43ad544d852209aaa25c29104dd51264c6882b136249a46f754479e62474aa22c23504cd37de4c68df6a80729cc5429402a887100435d860ca8834b6c5a5543f86fa0a8c763887920e950f613d826ca877152c55154398b92173c6c15437906a1d9c8065435912e3d1aa19c5030a0a360a93ec5cd24f950c63ae88d30eb5416e3c186c50eb5407625f901c9d7b3af4465905aa85f040c0858e26a85b0a2413b826aa85720d46c281c51981380e41480ad282940fe8588a99155550a6a148ffe996741ac659903ea123038484850b1a162380a7c8d0b11f2138168588e04a16f42c485b4dcba162372a7c3d0b11f0d3e368588f8c9f7b42c47de5429917e3fe2a13c8351b020344a12c83522563cbc73a5423897215a42714fb5869e3ed2a10c82b01663f5a78fc337065d4a9e5f78837238e2fdc95390d717c6432c5ef8f1f180d507e0cb8172a83b00fc819541b906638ac6ec54198d6e354aa0bc3b523395056414802d21d5504e07182f6a82320e43e786252009393e41c862b1c9d503e41580452349503641c8809252318d47ff4f779c723ddc1f6916c9a4b349432486471abd4c6e98d92911b094da61fc9368a8174b044165409890a13d427351bfa37e20b2a03c4010ad23d4aa02cb530c362d52a01ca9b14d2429a986d29126194d4e8c69353099950062eb83ff0c014ffe41b905d11b64192872cc03180a3c7c5ef90e4a7fb133c45184cca7f711f441653f9905a107c2868ffca7ef47dc8b153f58aaa156c42253f387f213bc27153f1901232f62838f92a61b4c6c9865019905e066480c8cbd1f094fbe2158feaa4f349e441b53ed89d6132a9f5c83701c64c7a9f4c1091dd14f9e039935aa7cb0d3c7b853e38ec61dec3b053e18a1614346c153df906e0d6c72953dd90724e947ff53db9e7a0df480153d990560a44020903301163732858cab921de2ada867d0cf21624f5c51c50b1a16229429ebca43148a21d451853d58f0220da9e9c82d0f9a3ff29e8c3b3279f089c8c753cd906a11ec2c893cb9ff6236c79053c988c611946c353c787763b629e2c27104fe09dc4214e0d905238346c053c383a24122765c5070a1220bc41c8393044e0ecc76553c18aae4b7a729c8370726394a9dfc5cb0d8a1e0c3b38760a4bb03fc92e53bd906a419c461900ea77711142248d82a09f20cc80388d5209d4ee63af88b90ea94ede1dd810702f94ed66d5936520854ece5c38bf7172e4ddc99353b183063bb28d9cf9b033246cc2714eed9dda05da9d7c29123ae3b629d6cdc509bd4eae3c48e849d3319f474c53a98b4e20ca9d3c5a510654e9631e8832a747190c79053a1980637728c5c769231542d685a8a7d15114e7e1da8f2d20ed)))) (q (q (ReplayFast.packedGroup 6 0x1ecc3d68754a94f2d7ca5355cb8b2217d2a6bcb3f1f72535aae4c5c12b49571e13e8268ab8b09dc145826cab8709dc8be54efa86a53bc83b55c1a25241da703ce2509f23e928f0cfdb23c13a5e74b8e06ab7f172c4058758ab7b40244638f06ab77202c2269554aa0f430ca8355b9a5ca141c83b55a99c7256a2adbcf3d0f9e41d2adad0f91c51459e35d9166ab671f64a6652b78b4a1aec95b4dc194fa3702ad8c4011a35533621094cc9abf3d6c90c9046a3c347846af8efc9bbf2e546ef5419905615a435b9418aa8b15a4aa255af81fa4ec2ad6d39b169534a66948ebaab5704f484755a987f2181aad3ce7d1d3d459633c9164ab4b38e48c983f923a5568e201932ca3533acc6c14f5f9ebe46a2ad0cd891c4d567e09d8e30ab3b04f4718559b9a7e38926f5c8370fca39026fecdfd1bd5343e6878d86ab33062c8755597938a4f244e1559589ea13dc422559391323fc2ac8d12928d1563e36890ecaa67060c0799532ab1b37b4700558b969656265af94aaaa4f08c41199526ab0f389c717558580ea40f2ac1c03104fa40e27d5cdab1f5544c64e2913113854e562e99394aaf72cacabd503ba07640dc8758e591f95560697092bcaaff16748f4557da3a6340c8b6557b9f1e3ee4a894e21827a3882829c8ab20a543062018dcc9be319e48284e21905e06847104e0fa67e391a999d3331c1e36026a4cd871c4a41529ecc1fb27b14ed66428c812769353e6a786391a91538636e850329c14cc663f8c7d266142de85b8df09b97372c6f850b9a16e42e26facdcb21713a5e74b8df49bfb3a5c6fe54a7a94e4302a55d4a716f536ee6dd94aaa19f433ca554e0595623812a54ca4f2951550eaa18838a73f4e7c41c51a7a7c2469a9c4c507271153963c094e4a1db188c8764d63826e358aa23cce7288d50fea1f8838a8370e4ca0d53f1889a4fc29a6cceb26994cee673933aa47731fc91d51b3832e46ca83dcc8d20f5487e6778cf1243d55e614d80f70672491aabbc5c5040555d6877818eaae744a415d5531874654c2833d0671069490614f92409f13170c7c451e98c5e47a29b5cced19d24daaab8c02d015a048c01c901eaa9b3c14aa6556f90561aec2009443280e346c71c555ba6ca556aa1ec227287954ee09b953aaadb1a7494d556b90564b847eb530f905602b49875569830654eaab3c5310e5a367a8abc3f322ad54a64e289c32a5246aa698c22704f645ca69acd351a6155960e79048aac7474c8c0840321363fca7c8c13b027a4ac2a3acc3128e94b7696e8f90a897079c13e944b11265132a84d50917fd42c640585d50ea9404e7c28cad202545a62139168a14b2a64852540394fa500a745c4871d1551d65c48b9726ee36bca3a9357172a2e045c24dc19b8242c2ab0c13703323eaaaafc52f1b0d557641a87670b223c82a83cb872a0d556e1be8e0920e954165cb9504aab31ac48c0549f8b4a527aaabc27b1c2245caaaac6b527dd554e30a83f90c195546362883506fa38249b9554f9a8241928bbc3b7027e45dc7138266a30b43448c2554da87253546c1554ba6ca41d2781cf03215554065c28b972a0155263589400a9a333e4a685547833204dc8ae554587f6137aaa1d3e12821550679885a5292552b65ae94acaa7f20e46d2952ea39f4c9c8e7553da2520a74a97553ba67e3f7aa9ccd2b0cad54de6c091d525a954d641a902f10ca40aaa98c34506f654c2a99c19f02f954c613f818d20b151b6078946caa5f20e4403937aaa5b1d9ca95c6c528613dee5ff8c011dce0c5c18a8f7aa0b71d9c82d55299b2e4f22a93d33f02e952ee0b194baaa4b06847f95523907204dc1db94349f7f2a3c548932b02ca058c7df55218baa545a8e3d1c717ed47c60bf817ca80b2d4c5aa940523e14bb697694acaa3f2d1ca89551d81764ce2941c1fb2505546e5578e04aa332934a5455178eb223743aa551581f24242a89cb5b2959544641c87cf0a1a3fd2a87cb79170954363ad88bd0ebd4a3e3b386c5251e22f43ad54f18b8253c2a85cd8b28715426a798c00aa034ddc5ca9500aa0f2e5c8e49505a6ee432aa81cf0314e554069ab9474a9ff15a49ba54fd9e06429a7b0cdc51ec153ee5ad94ad16f153e65c29358a9ef2aac85854f59e0629cc542528f8d8a4a3a854d0a91f2148e68ff9238a19743449939185a30a432aa79c315062e3612a78c6c529e21e0445e928ea9e31e047b154efa2523d8c41a54ed9c4a464c6c38e39118e162c82f54eb89d611dc2655111900e1b3c88854e9a93646ea87cc03f21f1539e9dd8d8307fa36b2a72c6d9100e538e25792f8a9b316443b394d8a283450441a54e188da120c80e4f5988ea155c69c84cd07d634fca1990809ea33d447ac51418fb24502a6fc55710594fbe34e85cb0d313f163eb87d31089349613e87670fb23f2c7e3841f28723492a39cd8321ef10ac87b4f87906a16443b387d91e413e367c68f8728e63f1459554b3905652cc20086bb27dd537670c9046a9b71b6440387e52615536623c86fca9af4374a3954d58b0a4c02a69cd8307d6131aa68ccf3106638942148edea99f426c7ed54cd8cf2411a9bdc8390f9e4deaa65c5cb0ec1532670d8edaa93f3cc4a4f4fcd9072089ca1f4f7f905a1f647bf546f951e51bc5484e49890e39229c4d2e5271205ca65ec807197943965f78be521ca) (q (ReplayFast.packedGroup 6 0x20dc91d882e9c27384c7c2559f83aa422a927ced7218556e613e8e2726c13dce0e99028a53303dc880d101023d3fbe20f8f7ea0bb155c23d84cca97f44bc8c64e9b89de132a9afd35f100e20e269ac7cf1dc14d7e405935e9e2719dc7894f599eb220b29afd35f10560a440fc95db1a6a0a8c15c88352bc609aca178e270ed2507474d88289a6b20a469a81f92bb60d5ca17873f095e4d7c4158291008a513441781a11db60234a0e8e2701be04ec08f9097022e13cc9fd84cd0aae20b274dc3ef105620d4a2582810b223a6a843c391210d34d60fc935f1056576c1488266a6bf201c9af54c390663894a618d86a6bf4d7c1518835055620dc41696038fb24f329afc829105a155c0fc95db26be4534419876f2c0612bc3a88749105e34d4a178cc92bf636241f58e27098e04ec7fe4d35abb64d7c417907506f207e4133828f051207e40839149026e065c69a4ffda7f6425a664c585199241a269ad1bb02f9495e4168475099a34fc840535f906a16443b7882d0fb211ec3a48f20a21b36342388e27008644349af9032ac0720a4aed823503f2519c3a495db046a07e4b01914d0ede460c41986270c4620b42ab84af271e20bcadb923b24ae20dcaed88330c4620b42ab8547277645cc9c8846f050234d42669081231a348c7fe8d471b0e190ca5f52578ea21d1492b86650cc610a482e90631a6e3fbca1983eb25323dcc8b64fefabb6099c84d8fef0d4e09a292bc8372bb620b411a95b703f212bc419826721361dbc92b95b91c5616948275257abb607e4133909b23061d443a28fef0d4e09a27f7c8010ff220cc41685571fde20dc3138623105a155c674846f29c2495c26690811a463ff46a38d870c86493a7f7ce1507d635647cf92991a72361c32192110a863fba91dc1f92476567cace8d812bc233e2a2ec835222e403ca2e8eb6ac0720d4416847b0fb21da42c887491e4158069a9900ea71f07e49c74e4f9072141c4048e4ea79b20d43ba93ccabaf20e428387cf2bad3fa67f488af1fcd57fe41b80e32639443e08383bb065d57f641a8cd78ed21b3c7904f138ce638941f68f12a71f0eec9c7537d9072141c9be4cd999b2334c66b538fa71e57f441c88330c4a443c894937b1059443e9c78839221e141c416510fa21e0d5cafe882f271e20e441986251e8220dc07195ff259a47ec1638107065d57fe419938f107218947fb87cf1059443e419938f107220d431286cf2a5e20b2afed38f100e20e2af6c3970346421a66bc83701c6408a9c7c1f9271d45963109164a71f20b475c938f22520a8c41a87d926c54e3e1d9938e99934c049d493deab374204266918d2b354e3e1ab938f19922204083832ea42f20dc5f88ea5242d476e6cf8844999312bc419938f19921dbc8a685cb23b620a431095bb105a0d5c3b7869d0aae3ae466b82411ba6414a66bc82b008a1a74310882b105a3ae4148926720a6365466b882e99934e3c1ab8cc91102041c1974cc9895e1dbc414938f10663324415938f106620b41ab95ed27f611bcafe8235285e43dc19782c7221e20baafed38f105e099c147828929d14de628193789993453441685571d720d5c8c1944d052250f411a942f05020cbc16c8cc908ea414c1f684c91a2217ca664d42f105a155c26383ef283a389c664882ea0a73b847129052a21f08d47d9954d1b12389c664c13b212d338e1669026abdb4e3c8a68833105a155c1ab84c707d657b411a942f065e0b1cafd85c919c61b6c7d9882e99c753547d9882eabdb4e3c1338289051e53a441755fb846a43dca398d8d1c4e33e60219250a9d3041c0cb8137229253a49db54739c2a51caa5fc7450ea21fe4400924f8b3646d49278d610c3a52fc831538f906620b42ab8eb906ae20d43b487d908f63fec79088db095e4e3c7d08cf9231a3894afd86211b7e4b943da95ed105e412c6718fb2abf720cc75c883506ae1da4416847b0fb23fec79084af0aae4e3c7d08cf9231a389441495fb1992519aafdd5fb1052443c6d555fb91b620dc3ec8eb90d9e57b44178fb31f46331c9374ce3884249ba6dfd18d105a1f64691926f1f6620ba663c42120954e3e9c7882d0aae20cc31088351d721da4416847b0fb23c84663869d105a20d43ec876908f63c849728f7f083e57c2663c69d1d721b3caf895ed22494e3e414938f106a3ae43b4882d08f61f647fd8f2111b6331c9ef882ea71f442c41688350fb21da475c847b1e424e3c6c5823322e60a04af8538f906a3ae41ab8769105a11ec3ec8ffb1e42236c41b95e1248e1b3caf6938f1b7e20bc1c483931f6641f41858ce32725578608595e0abf313f47d255f7905e0684af555f581b64c72789cf130991460e0fc9182a70f202c9c38698abe70a3c13555f19f3e3cfaaf7c42b200d57b612582411fe157ae41783932bd3038c7c254138726504a964c82f07264b227d0c33d1f41335e4158cd72991579e9d4900699af334c66b821aa7cf20ac05593e6abcb20dc06d82ff23f5578e148826699f320d467c8cfd08ee4d4c7fd55e182063602887c043221d577e2249298abbb189441954a58ece1b14a52536ba6d6506aaedc3b9100e20e2aecc6e12575575e7fb88e31fe94e2e41580ab2715575654c8e04aba74d9441a507fa0fe3612ae8d1290ea9562e96d958aab9f15342a78754a89320a44cf9448ab9b) (ReplayFast.packedGroup 6 0x40b641a8e5900d23cbc8164cb3a3aa3f7a820c2d301ae0b3c8208cb319b54ce699c951d016a3cba95fcc0f06564afc8c75631981e0c7418d918eac5f02ac873528185360eec0fc9280a9431e24a50562d906209ec033906aac5706ec9e1531d82464c72b14c19923aa05cab13c3ff0f1239b2a4fc781293d56ee31095baac4b1e0436293b8ac371b64b0d4f7f9efe1d629ead12905460a749ea929299ff474c67f916c9efb20d423d87cd1ab955d6aba8f7d0321588e28387cd2009588603395aa9f0339647c0561f88f61f34807561d9b024b3c021811ea3cb12bc8f24fef9fde20b2b0dc8050f0217549dc56199e7a1f3483a4f4b8ece3d2a779c6dd0f063bcab0bc67f0d0a2112990c83707264c827d0c6c51f4158562c39300ac271e2ca2156118f061b6497d5087906e421c6c2560f906e1e2c9ff4e1f8a1e387a81bc829005e02b481b560d9b4a1dbc9d5560b905a155c98355f5906e361479795f4a62b4c547714e778d6239dab04c1a127cd3cde79b8832ac0f3964983d3071059581675c81c11e421dd441a4eb78806180267cc06925794bd631a92f4ab3b019c95e5599905200a442192e12b3148ee41a833919814bc63e692f09ebf141c6c190f108e63d7a978c63525e157c66918d3d1b0d4fe641687d927f243c2730c3b91cc23dfe47087569f431e0ca184e0fa2ba05047074dbfa59e4db2707c1831c1d4c3635885d50b4a1802a3dc4a728f532b66c1926322594e3e2e285cb1db1577e41491bb21d557ee84d86b504d9539e79894e699931714a3c54e9970a4ddc5ca932726ae2fdc5f18c07242e377494354039bee372451c951928053c9e250922aa21709ec9b055ed8a0a3fb268fc7690ead503e4158291281d402672e90089a33346468f9046a36311cc8d854d39ada43b26a4c42120e1549641580752a49576e6c090f32839535e59594d6a50f3bc494390df2bb637f2aaed129053a5572892c8310c5a4492928c2231b394f3614088289ffb4b942838f98a29b17043c095d6a81b20e43f2940c9f274b94a0f882ea63b04b42644caba3aa507aa4cc8330b4a5262aebc5a50d76180290ac345242944360cc91d522b9476e7d491daa5030ce4940534da8724d346c1535f83f24d7ab01d60310694e8e3ba95caa6bf4d7c9d18839105a4434894937b0c4a20ca886d3a3107220b49af910d2bba575a886c837274620e4416910d26be0d5c4148cab274620b49af8839263a141c7c94cab905601140cf82912bba4df496595e5105620dc6558dcd015a386c843cf2f03a6409a98ec829106e20b42ab93a3107244349af8357105e038c419862526fa4b3484595e519aa4c749d49087274620e4416935f1066189496c937aa10f20ac02281a11c364f9c76d8ee51e5e4a6484d8e5d1b2239cc712876f0942374a8adcda529c555b62df956ca74720a49d192e5221a0d5c083915b105601144168507105e068441582a307660a448a4832f253e3b6c19a908725c1460e1d99182a2b7456c08393a325ca44341518357076612bc1198231106645341978771105a155c28385030a0a20bc6e7954d1b120fac6c08ffd098d373e41b8fb307260b1483c515ba74620b4417910d05461414281850725ca0ecc25788331c5e20dca1c954d08920fec896554d9c2a55329d1d3a310513eae9d48e52a7474e8c41580451f5644341518357076612bc148914d105a155c9aa80b3020e0cbc3b883370d3a172c8ad9257234a39746e793cd046a089c4198ee120a622ac2c2858b24a23524713851b1b1a534a9e6d10d05460ecc8a68357065e0cdc25787710d3a155c2e5915b10560a4493388330d3a188477095b7105d4e8e7d593a310653eae41483b3020e3eac4198357221a0a8c1d98107065e12bc9af93cd2bda20b42ab911b221620bc7cd942d1e4e0604a74823529b64a7c8e19228a9d30ecca1682a304ce0a3ca744fab905601148c1944d052208c49aa808d011e40cc0cf8faaa3870a3c1c88e6eabdb4f3488682a30766041c8a48357095e4d7c41b882d0aae442c4178f27285a3eccaf691c2a79b20cc886835705460ecc083832f0ee212bc2248445105a155c9e68cc9046a57ec678954c99930ecca16910d0546099c14794e9105d4f361d9910d095e20b42ab8445089220cc1ab82a3020e0cbc3b88837279a08d4afd85c9105e04dc7d9839319920b146d29078a79b443415183b3285a099c14794e9105d3bde2e08ef6a7471884add510d906a1da441a882d221a20e428385571f021f6423d935f0d9e4e8c7fa510d895e443441a882d0fb20aac9e68836abc7389caf1510d906a1da488695df271e20ac1d9882d105e068497288350fb211ec1ab8591279a3fec41b8fb310663b2c96495eb1f4656cc656930cabbf20d441687d908f6155c1ab8d232bbe36fc1da8fa09b7f463492b8d870b1e3fec46d8dbeabbf577c4168557106a3dfc20f85910d3a57c2aefc82d0aae20d47bf8829083e4e3c415944b07660a442c88fdb2be1443641a8769106a20b43ec847b0b223c829c7c82d106a4e3c3ec847b106a1b3caae538f90524e3c419882d21ee20e41d988350fb211ec2ab83570b221dd49e68ffb1e4220dc89484af221620bc7188fb3044e50bc88691390e6e56cca1c8d872bbe3cfa9c7c83310720ecc11a86230c4e44bc41a882d0fb2155c9c78775279a))) (q (q (ReplayFast.packedGroup 6 0x15242a792f1105932ce0c180fd1a624f3c0ff820122ce36ac4158fdf105d3ffe41987e50db220a40c188330a92153c07e940d27ba3ffc8c792eb03fe08048b3882b196620ba977d1d52ad149d62438e54992b071411c8cf8a84f20a493d92bd0156509a8f5c83323d620a40c1827b240e019c701882b03f243cc6c686bb08024eec2ce87891cd947ae414802d030650548f5827b105a481c72c83bb193e3254701882b0a9214f42a780fd19b64f3c93a822b1c2220e46c692ef2776046484492329e1308047844cd9a1e243ee3e69002ac8f591c417564984f633e2a8ecf1b2a394d76100935ca21f07bc8874e4f83de519a9dbcd311051591eb2388370a92153c07e8197276e05c409b8133026a20e44168e4f21e655e441a9649276e04dc41c81712c8e20dc09a81330a9e15248799579106a43ec3128832ac9320c4b2486cf28f9592609a813321e604dc41c8171274a463c4144e4f905a20e422784511c9e1134228844f105a20e4b248837105620a4651883906720a6c6d28833200618d479e87cd1e323362b24c83521e21f3480188329c9f20c46d28e4ea76f0eec9db4cd9905220ac41b835119b209ec67c53b7a1fa20a2651c123007202b40168ca3203d591eb2383b5105e04dc87e8828a8a70a2c13994529e9f0ae4713564790721b644199647105e20e42a4854f0fca3d3c9ee8831276e20a2b23c549089e20e42288e3b281a20ca8e8c61523a1591634e95caac87202c8935641844e0eccb0c563f906a11ec3b48d5c9a43412c72c90389a4f20a482b903507de4e5a929c83707260a749a1563d8ed24e627ccd33f1f314eb69678ee8a3bb35b48ee53858fca4e1445f8ffe9a7343bc0c18d389b870ffc77d4f47895a44b2ac7c5d32b1d564e41c95931e8d547641a8d851e5e5472a11d12f098d3a464038da523c948ee113910aa59b0684022811ea5cf20d419c8f1a99f320a470d8cf91b093366647883701c6336466a839325ce4b3479e923aa7b710742128fec9feb03dc9234f819faa5832a01c34d22f94b2e96588370fd620ca89ecd8307f644f2a73c403080245e47f94dbb9b76290c8678df9143e21cc5224d259a4a20c26e7cdcf10714b369668838995b3c44656560d8b825832adcc1e72b71456e403915aa0a7414c41853a78522426c9d38e6c9b6736cca734de79bce500a6dfcc7f1b7d576eaf095daab5333d4ad455279126549aaaac6212aa953663ec94d8ac671ac4b19549f99ce527a95ac2a322520a7495a8db49f2b3e547c0561fac3e20d2b04d6091055516e3c4945a999307e466456158d925852ab6c6212ad9560eac18828a99b533441855b3ab6620c28b4c62722d1535631194d4a9b71894a6d53b598fa4ed296ac2b302764b52764c8391d9241da801c839200623647fa5621845e588270fc4b31c3d3fa67f4882aa33707ec8cd55d98c5e576292ec1fd24b943de31390f6a1274f348495351a6a22e3a9c2d385107158c641b955d1f653ea66d4811d09c9476e2528f669997332c6679072a39f20d45ef91cea39b0fbc81c5627a1de481a8f3c82d106a11e49f090f11a7a4ef2b1bc1f503f647540fa91d7267e424265cc76f094a3aa2648cccf192232e2715d2e51c561ea483b54b99d4e3c3a8b0cd951e194afe3c7875ca59b4b3497388df1ffd3df6a3e8834a8bb1da4a2e4e179c2e4132b1dd63b105937163c492f8ac7758ec3b786390c76371441786350c4a20c49d28c0f1efa20bc31a8625106218ec9d28639181e0eec41492bf19b64bac8b085c521361e24a5c96370c4a20c431a8c0f077620a497591e70f124e9466d8201105e07fc8ea916121360c9419085c5257e18e431d8dc511b20ffcb139447239a3bec9d486630cb2184441b902306020bec17c91db1e86571414991bb1fbd476e3c491d5181e0eec0b994512c5246cc6a99225243213b48ed8fa90fe648443d892f8a9733a0c8d393e12c1a11bcad288070f363ef46914f7d906a1b3c3e6847b2c3e3df441492bf2972141c2ab8e8aa9730eec66d92eb1dda171490190ef0f1252e43d595f09d174634af85637ac7618e431d86350c4a20c49d2882f2c6e360c1f594391b8a20a460783bb1b123e6c95f83ff19b636b40ff854123aa05cab1bc76f1b8a303c373846f1caa20a426992bf099a43bc2ab83bb1dd958ee31c863b105e18d4312883111b24e9460787890b8258ec67486e72c6e3a2c416850b234e20a413d95af2c62514cb1988071da60a44ad288351b264f6c14d8f1b2856060c7014e8b8f123a2c41b56379056236435d8da3080258ec3738ce90b821e24b1b86390c7637144178c0f105256bc4038ed31d2215a4a03942327c620d46e193ad105a20dc696963d10561aec33185971fce494c6c38d271a42117c2308fa920dd58f69408e6cac7717043c496370c7218ec6e2882f0c6a189441893a5181e360cb1d8d89181e0eec07e882919b6060c0ff8cb2ac7720ac35d88292b5e15a49dd8f430cc655ba811c837204e21ac81153b7832e336c0c193b703fe08048ea55af877656bab1cd0f327a158de31a8625106220bc6078829274a336c4148c0f03fe0804194948eac6b15ac8f350179b66360ca1c93bb225932d665a8caf202d58ce84d9452aa3b0714a9a4de59d7241aa9a8cb9126a237927a1c82b07f611247a14cdb8776463a779cef3106d) (ReplayFast.packedGroup 6 0x2cfc7dc951eaabf20e409b8d409dbf1e249ba54a58b9652929cac553272934a66948edea70b4e1441c4d099a12182aaa2c4852a8957be31b95ee9a8320e41c98ec89fff20b42838f6eab0f561c41c4f119b063c447ff506f8b1a361a808c53b0a7e3f3ab21c5d52c85403680688b32021349e5348dc0a0031fa42b6877f200143ee87d8838ac2f585c5c850b18f0242c2a94d4572a514f263e387df237150662009418a0ab17a42f384c6a9d70cdc923503b8c76452aab2c1bd2ac9392628186dd1c914de69bc882cabf33934afc53958aca375a6a7c82f01c63ec2b22ce5128e552460679490a747177c6d651e38eea3fea6abc82d0aae3fba7f0cfe1060a0c249704d0fa80e343a6b5c47b284532560c3817ca81b503441b546fa8de325267cc837068e0be481152919072409441992cb25214c6e797931b286d547678d951d191e33e273bc5d11ced35de96587e52869572e2c8902d08f61f3436786fd2b964b94283850d0a1620bca1c88291aee20cc6b588330f9a11ec81685910d9e1bf4ae592e50a0e1434285882f1aee20a4a1c8d5723c64e8c41995cb0a1a142ca1c964507d6353c9f053a3a7460fac9ca93e0a7474e8c8b693970d4e3bb4950882b2076045496f91eb29d6145428994cd0cf210a482a93c91a4e091c837503b905e4b942838829272e4a8441581791f36420c35385910f9a11ec36786fd1aae40b481d91af272a4f841fd94851a8213bc9118e25279210a482a8fe70d7e557a6b5d34d1b120fac7cf916d2c8a4e5c35386a50d4635846b591e302ea4a84415949322e639e4ad792af022a1d6c70895b31a42488c99b855d09a139e626591eb09da19e473c8f00a0df09a41968ed4a3c70eec1df94789aef3e749ca8832ab971704ae54f6d844e43faae5c7cd1052572c353869d0d4a1a8c7b695cb0f9a40b46bb85910d9e38cc2c8847b0dfa35ac6b0955f23c611ec210906ea3c7361c39a91e31ee93db68b6916f1eda1f3481688291aee164423d86cf0dfa35c46a18d671a860fbc367902d08f635142978d471b0e355c88e93d31fde3e729e9d63d235e4f4a6b3c8450e66359c6c3882f084234ac823917f10520fbc93b920d24e63e54b03918f1dda130c1968ea89edb0fbc23d8f6d235e41baaafcd6b1ac235c46a1955f1ee9572e3e6902d1aee164423d86cf0dfa454cae591b51ac235bc6a18d87084254e26b7c5910f9a11ec36786fd205a35bc72c88291ae642546b28fc6a12b3db49064d738f9a35cc2c8847b0d9e1bf46b0902d1ade10846c387351ad621142c887cd08f61b3c37e8d6123c6361a6bbc6cf0ffa1f0c6bb8e849ae743646b990949adf35ac32b852b1ade359471f502d8c4a20ca64ad32b105e3644a2b8d84a84f339c7888f46a5cf0fd42778e1ca387066c1aa91c2a8ef51dc8f556138c4a4bac4184d6d8d7616948e290071c7210ac6b69612ab93108482a4f198db65352b23c839259641e409b882e9b7f00ac6df547d9f3a3c14a1855f383ce57ca66cc7811e621d6a82cc18720b1444e97285071c5d497607d93b0a1f71b3c87d55bdab7a20ca9f9c78927e547ae252922323e532ce41a847b0ed258fc7ce9600a08704fc8214e1f81fa387c6c4844908a220ac4148183105e42361dd8fdf211a04d487990ae9c3f20bc70f8839196620cc8f585490a9e4974226844f0c6a20ac414827b222633644165113906e20d419c829b1e3633e4647951d1b4a444a92ece1f196620dc41985490a9e20b492e882903060eec07e8d8b088a20ac84690f3278e51f4857525d99b220d419c829b105209ec92e8e1f107232cc41b883323d6591c2a4854d0a9e3c6470f88392b921b3c1128229105209ec659883723d6152429e883525ce509c70f92d91071509e4159427192a40b2ae4c82903060eec70f883901fa336c0ff820123aa3f7c96c882a9e33400c79e87cd1e3254746478d930f1233e441586bb280e5722a3ec02924aa02748754cd999b220e292ece1f107232cc41b854f10524974226844507764a04975883521e251f4416525d9052060c415925d077632cc41b8e1f107220cc2a780fd1fbe20b4099813523aa3f749d782ad24fe113c31a83391b4a3df270fc3b5105e387c224882b1ac620a270fce1f276e20a42268fac9c3f32cc41b82ab076a20bc09b83931d92387c41991eb0a9214f42a688291ac620ac226844508021aec9e782270b8a48bc7918f3d106a3ed441a882d044e20a415586391d06479c7af8d8d08e658e27dacfb5106a20b41138829055633c46c68473213a479cb1c4fb59f6a360a7d6cd6310553ed62ce911cac7336a4b1c8de9277a468471c931b1f6a3eb270fc829196620dc15583b5105e358c09b839310563b24224844521e220d41138f22996720cc4148cb310720ed470f844f08a23c142a792fc9c3f34c49e785c5256e20ac6b1882e9fff4cd4b0a4cb3877620a413d8833196620d436c8fff05460ce407e8e1f027e410c0688da91cea0ba46ed4e1f9052060c7ff8cb3106620d436c91eb0a9214f42a6854f01fa387c75c81c1105a36ac63d8d892c7249d422792f49b5738246c08dab1b8e05f47918151105d387e41a82a306fa0ce43f290452a6a20b49fd8e1f29e600a470490412616191498354f3906a0a8c81c92e300ce40b4a79963920c2168498c4cb39ffe20a44198cb31066)) (q (ReplayFast.packedGroup 6 0xedc8478837072607c471381ef1f2217143c484a52cce3da4ae091daaccf07bc3c485c51f220edc0f88e27211e20dc1c98835197250d2847d2b103e2389c0f38f9104fa423c0f79667106a1b149588d8b03e2389c0f385c504fa449cb2183bf04da426c41992b71c6a20ac1ff9621106220b4ac791a8a11f0edc84788329dd712947b35667acce0edc95881f11c4e079c7c8827d1066423e2e29383256e38d441584032542423c03a80871dd5599e0f881e704fa599caa4966703ce426c41983ff1c69552641987811c4e1694aa483b704d9599e0f784af256207c4713966703ce1e046c58f910b8a3c149dc90b1077e201c7208fa7286a426c41992cb2932506c2d291811a6e34246b091971b0e20b43118e151a3a50cc2ab846f210159a63589196accf20c40e3837d2c5939063c083bf100e50d441992cb07263902945d519251637b2b32c6ab0d361a62b31d4fd2516429ab30c2ad03aa49e2b2fc837069e408ab2ed0ef1bc23d526f8c833085237c28e0c7752381412e41887d92095596e41791092bed381e02284deab2b19dcaca8e069e6704ec7994d6b8eea35aa767c83310723b2483b8831046a3b3ab2cccfd2585595e70094fc9ad70fac6b55655906618dc98850498d624122948c83701c63ecc9485623a5960e4cb1154d3a9a6360a92dc5d524b55066415844d283137b66f6951929524f5cac65653a60e3592b28c3eb1e7d42568599094a177413c4184d4f9a9e20daa55cb6129554e6e9cd90baac9f4e6c5a652dba5b642eab26d2db1699381654d8e04a9ef2a6ca7b4dbb9b7629d2687cdbb14ed378e6dd8de2a19f433c53a4cfda19e29da855d0cf1bc551aea3590aaa14f51ac8534dffa8d629ca6fbcdf71bfd37266fb8dc89bdb37b46ff4d2799d233c467687831ec135b66b688329a4b09ec69251178eea445a725ce4b106d529640594a49bcf379c6935091a67e4242ac2cc7b2b093d7e1db8f5ea9971b9ca6554eb853653aa8eeccf123b944f69dd913c9b83379c6e053018db64c02a60d4c1106149fe0fc927eaa571e04a954d2b9a5620aa9edc44727b558beb178828a64b1f5499250438552410ab23c7e52c8d584e31a96129bb7376c41b4dbf83d236faa13cce9284d588eb118838ab5333ccad450578b8a415aa14d429107157be41986b52bdd400640090009e33172478c549f99d2527a67accf519f9346e68d8d0ea8335064415564b87da17c42f79052a22f11ec88b85910fb21bf2b0ac5c70c66585294dc5bf25355646ac88834a46712bc3b78f7ea0f7386477055b583de0eccada4e9d9d3a20ca6b5c5571ad532d665a907aa6971e249a55095a16a42526e5c5c1255938fe0c18e3e9fff4b6465e5041a0822a8c7ff8a771b964b0ca8d5095a12a372a844c76f100a172c3ab50618f123d8aa0ec02b020a07c4a0e53079bda37226ccc8070d9e3eba7ffcde314ee42d26dec82b136249a46de5309906e0a6c85e52399066169470b51cf8c4a20ca8cfcbdf218a47248cf91cea0af1e3c1908ea89d6b3ad44194d6f905606846b750f5905243d482b552590560a44a9253018ba64c02725ce4b090e139c68392389aff158c6bf54dfa9be4fec9848fff105a145c84053f584fa07bc1355315890a465e68491969b9b373484d9314a5770edc698521f905a155c23a90811a7e133aa6ac1ef1c51549641580452a4938ee6c58e3b0b4a360c74194d5243e58b29cec8350ece4e72772c0391dc935466a1817caa5301940388229026a40f27f1c3971fc546fe415819927cd53063ec94c09efb3df441c52dda1464b748df9528ab3b567441450ed8d9243b46a892ba9af320b43ec80d127f616443b393ca9a13342430050498b7e5692671cce3209155f630a957c994320043fc8f50993332646508eda9af720ac70d8eeaa1bb1b444168f3f2866355aa56d513295a4a2486e4d7d906e07549ef4f678d8a3d9a6bfcd7f1afa35ec6bc84ed27ea3662985c7e52c4538f671c8e3d0f160fe48915041a19e37dc6e454f383de0ecc19752f5906e037417f8db0a12347548488d80a4eb17140fc92b69b5733ac673877507d6508a73ad0ef0aae05e284ed2cb0fca3b22b1ccef11bba437c8f34f5f8522089c13851e79bfa0ef474b4cfd99fa502a79dc1f91e7539be0cc834f052e0e5c7375611900a58427dac78f06a2545aac2d1d52b093c8e41c862526f94ede11a86251fe13df61558d40a4ff17147a54f33905e0e4c7994e13a596384a7eec27d03ce513271fc0fd1dd935965188fd91a8d4256961951a9ae74b3ca0f5539a79a45ca744ce5d1d1135be4158d2b1d6e3fca8dac347069a210a9edc64127b537ee6fd90a6a6a312e43c18760a99712d440294caa917522c41a5161a2c24d42b03c5a50f165002b0bd617171d4c4641985a5262142f641b81d305fa408a85dd0bb217a4a245a5523ba3ae48ea7f2cfe5105538066fb8e00a4e71704ad2517f8b82464a695c04505223fca8bbc29122ed4f4e4058e78a23b43cc1334d4794725462806d00d106934868948269064a1e24a8655e3876a578a755c5671d553bf64188efd0d4e34826a2c29d245d359e40386d928bd350e0c9819b10854f2e9e58834ab8709fcae15375abfe408c6d88da926e935c66d08e7ca6eb1e3c9ba53379062188477e55218f125482ad7ca89153939e62e58f4aaa3f) (ReplayFast.packedGroup 6 0x348c92b959b260a49bcb37513b88f61f6441b83512c620e4c07187750b22171489d820103fe38cc7d193f9044e389cad98c7d24de483c85053f988f61f6441b83931c624fe47355691a2024d7c23d87d9106609f40f78e8f2d2220ccb3b85a50f0239b2b48c8372aba20cc880935f04fa07bc747877508f6155c417883706a212bc72984c72d024ea42f685e50c113a3e3588e8ea60b463469192571b0d44064198831220220dcb40954f283709ec113941b260a58cc2d287810c01440641991012a9d4e1e1c795fea203440489a882ea71b20cc9c6954ea20320cc880954eabcf4b2caf39022a20311ec2ab88311d9620bc13d8833044e0aaca0d96411a463dbcb1985c10eea12bc8804ca381ee0684651525b8cf21084ad994c10c5254e2982c5c50b7e09a284bce5d2ad544069fe918d1a7e5a0472d4e21905e038c710565b905e06841c980e301ee0d44b2d910900e601d4880909726094bce979925aa01b40348074d79827635e2b0cce092c31344668884c4a8db04cc150946c9bd707d40fd8dea9c5b38b49c3568f8f12474a928c34124a1576641c82272bb159ce3629600a91f0eecabc8201291d416619a8383050a4162887c337221d52fe7f794bf2ce559266f190b514d236ea643c5591089562e5958b3f1f72562aa7ccb9716664ddca8f8b7929f15236599951e9d43059c750838aaae3185c30a957129194c963fd9324a9f353e49d051dd895e1dbc8ee50979b023cb40669096991b37bcb314c8f991e3234643964910513abe25c8eaead1b12bc3b687f91efd516671c94591b0d5a2e9cd968b2d072cfcad696829d3b0edc74e520f8586483a976cb35168e4bb2b45ced7233d52c67dc94b0a72b141c9ca4cf5952233d45474e6b8eea39ac41b568990623894b354e6ba38239ac180829b2bfd4c2e41c86c726155a1e41b88391fee427c9658cd4ad0b20ac76d92d71fc15a0e7dc9588ad0359dc419954f9072141caa756738fb2155c23d8d571a4659cab3fc3651f2a41aa992c6a1264957b6213841d2bd959deb3b8137105d59f637e878f2cf70c047d95679951e3efc0a18c8aa19730c4865553384fa389c6ec9586a5bb267c700882929fa4b72b3bd67710521004a99882aacef155c3b4847b25e537661598dd8a71b0d44155938caceb14bcae45673a23e445ab38d2e11b9959be71c905eacdb44a43678ec8a1bb155c6d590dcacd7107c3139046a303202c98c956cac03155c23d8d232c01506e0fc910aa71b03dc9c64e41853a50bcaa450b183ce09aaaa4c351066e53ca880d013220137668478268ac0320d4257876908f658fcb004e9d853a3a72a08c8390fca504280ac161202934de41c86c71d064c2aa56d4ad16f154162a585451efd553e40390fa9a6734ccaa74ee797de20dc7868ee72a0933be53e8ceea0c720dc2d2878120c634dc6ec4d799af2425a902d3072cb2540c9028a1f1bfe3a228d4c5450a961d52a2ec8350d8a5172978c50710124bc2979c4d925e5326e36d9432aa07540c64d4e7190720aac1d995869bd754946c04ca590560a4465291d69d3b089c1be922e994b32947f951dd8f023c143b04d359062189469a4de5895e1dbc4038758a01b403479e8de4aa9720e41be954aa30b0e0481755e5abca421a64dca7d150a326c7025617ac2e3c32644c8310506019c6445295ab5a4a52a7bcfd929ed3b9653e8ee4a5132ccc9445513853a56dc838550197de2dcc5ef8835170220cca209589170e2e5ca8093772a264c9c5a3918516662ffc600903f062a1cbca374d03a11e38a2683cd071a061322677d50319dd3c0ea818f02ac2f13f4b0b543d9a0e340c2625315a1ee5532944d64f251152ae23a93fc9dcb29a48b88ee49d1329f45428e051fb2326e53494fc9dcb3f64a7b4e818ef21d943ac4d059a0a3a02644c831038e0df483555d38fb2574cadb5019826e4062771c82b00e602ac7714c8b991632244158e1b1dc9327e89484bd064e1d5264bcc97193e3b6a731c7711cc5324e6498c9b1db557a641781a12bd13f062778fc0aa0320c45b98fc316f25402989d3131d113f361d98fcca0db11bc8365295ab124a54a554cef950a53da930c3ed24c1385e3108ee09bb720dc1a79308a81b44a414d940cab5358844154d359a6a20c2986c78126195936599964cabb30df483a516d8e8e1cec8b64e078806381a8f1d1e3106943d672c90f4992b0e9464a55c1876e5702834c83320d220dc15583b3105e0e4c09b8f6d2afe20c2793c5571e4d4c06083924698fb31f488490969f1f2cd47c75069a0d20aac1d99301105e0e4c09b95d90b0e20c47b68834acd359a44195301906618e4980506999d633c483488291a9a352c2cf86e10f160eccad48ddb1c2e426c6775069a0d23a0c41950698b3e1b842e990689bb71e2c41987e51bb61ac498a4cef99de50f48ee88309c2f1e2c4198e171d3a376c6f584851ce1590e1d98268a22b445441c4fe582f621c40bc53c39b0238449e14d1b9056100468d8fe4a24f07bcae3538d867a53ca814c83705fe03748145289ab1252ac9448b46aaeb20ac148930e9a3f347c41a4cc59b7e3602658ccb1198a55d49c653d7a1de155c0ba54a99f3615a40b95519821e49c26fbcdf72a3252a49eb8e009d1f426c747889304d557060cf8172a9ef29a4a7b8a7d29f9599e3d795f0a11f))))) (q (q (q (ReplayFast.packedGroup 6 0x54045c3943b1dce153c8b48fd51e0953763b784af0aae17044198d9929d23c647ac94dd1056366441994e929b620bc6d588350ede3c642578f5907264f542e083b72bb2155c2d287812d1655f409b8fa31c3257a4a668e5d1d9e341aa6ed2332d1a53744008f12a9bb20bc6cc883329d2536c6d58835095e1dbc9ea85c1076e576478c8f590726155c3c092930e02341c21081371f465372767c70b1d9d53a6415882f034236ac41a8837053a0e4ca74957527ce5792a74c82f226a0edc415882f106e0e4c6d58835053a038c3b785c1095e53a49368cd51f660bfc70d8e532752155c50f81a1106636647e1919f29d236ac41a88372d1639928cfd19f0a0e18943e794f1299a373c3b7840324ae5a3a6e7cdcd0f4e37128cfcb3f1f7226c498390ab1bda33f485a882b24d2267c6ff8fbb165642e485f9449106e36ac41a829d1f662e041c98b9d186257645b98ed71d12562c8cf8c0f020e04dca9190791b9e08cc882c2cf248e4414879568b9c82449aa74c9b1143e37b46d58835105e20dc1c98807053a0efc5348a71260e33f496195d916e630c485590b50ede12bc2ab8fb90b822cfc4159269106636647e18b9d133e5124a358e89216e42fc76b94e9106a20dc14e83bf2bb22dcc6188fc3173a37645c08629046608c47208c0f2d1653dca1d8137283a4b3c92b9533298a4b52a74cb2b2b1653a4a7b943b026e495c7d18e19170253348cf8c0f0e8a57fc1808d06a9d320d441b8ea517e22f7c5ce95d916e63b5c86291c921a230c4599951f16f22e245cb8b8129d1579641b835b2bc945be71c916e9a0f38e4a768d0723a55316b2594c49feb0ce48798ff49dff20ac41880ab00d23bfc65792aa9b33366489088311b5620d44178781095e53947e68f289b3336ac41a8831105e53c674e8836a2431dbc40388bd077e36ac41a883127aa57644174dd984fa37641348f911c5d457e8af91209b5736ac419954f226a20bab47c5c11c725a3a6bec837056235f26d5cdab29e2366423d88332a9e20dc7d787d92ab93ebe4198dab2a9e20c41138d9922523ebc1df880b0ed209ec2e08d209b3336aca788833095e366482e93c12b1e0faca19505d8ed212bc82e847b1aae1b4c26b901c9aaf36ac4178d991aae11ec86e4d578fb220dc257876908f6155c419954f1aae4c14b008f310b1e59f43ad4d99906636acaa78837105e366441883b7026e3502b0bcf0d09f6585aa46cb2b291936ae4198dab0766553a6d5c8331b56453488082a3053620e441b850724614406880954f1065464e8e89192a20336ac15588372c064536419954f229a20c413d8dab220220ac41788332cee0adc1138d312bf6447c8cd8f2d2212371c72e8f44a23f4404415883104f6447c8a681f9044e34dc6d588332bf634c4b119677225220bc2ab847b264a58543ba94271ba250cc897810b008640cc1f79242a25f20ac796912f1b1615b4401913ea25f11ec2ab82b7106244a44158f2d2212362c0338dc7225e403472e93530e421c8c91a8fe8a23f36ac41982a32a9d4536419914d2cee553a8a6d1012c4620cc8a6882aac4736ac41988370556553a69bc44d04d136ae419954f105e44d46d54e6d8d7639b26d5d101105620bc419855708f636ac69b87d921ee4d7c35d9623223e16948e094d327225a043828e6cac4720cc87b855708f636acb11883706a220cc87b87d90aae11ec6d596311e420c0479f91c09e4320cc2c890f70fb2155c23d8dab0eea3cfc7905623907243c4b114d379066553c418882f1a6e57647ca88331ede4bc436387cd04f6155c23d8dab0eea4404415822706fa59dc8358eb92c0a0b6c37e8c7d2c8634c42e290f320d2575c6c58e3b0e0a44bc72a4d379ede20c413d855708f636ac3ba9101105620cc69b8f6f1062155c23d8dab0eea20bcb2093cb0b0e50ccb394d37907234dc98587cd0d8e4bc46768cf109523954a4593a5277a508cb4087050bc245ccaeb4f6f905e20cc41b83511ede553c41895d9106e09ec11383931f6643fc16a967e9edf20c441788332a9e20dc765877508f6155cb208f6f1a4612bc9fe918d1a7e41bc41b835108f659047d992ff23c55a462c787371ff54406419954f106620bc0d091012d224e349ae8f4f05565a0479680752b5620dc747935f0b4a1e04736538d906620bc9c696912cee506cb2d935d220243b46bc87811c4e4e9c133912529494e36b2d938d22025a442c887d9105e20cc41b835101c60e4c3b395791ca63ecc66a93a922725a04abc876701c60d442c881a10b824784ab88291008a1e24aa98fdb2532364c6db55719cda18243a09571286d478684d86b1251a51148f0565bad2220bc880935d034220cc0fc965b2cee35e48798e2700ea56ac71a8e8fa1361aecb198fd781123f5ab2dd691106e07fc9ae8351105e038c1c98cd52cb54e36b489101106609f40f7938d26be20dcb4085c10f0216947478600ad235a44aa78832ac4720dc419862508f61f64b118e6aad231dd4880859108f61f64b48912905463c82b48d10110665a4487694bead235a4423d85571b561dd488085910fb220bc419883706a258c489d84af231a131c1f7966f044e18a41198231285e56ccaed924724de31f41659066a97f11ec2ab8dab28661dd4a5f566f8eea155c23d918d106e0d4472993a90fb258c42c888332226) (q (ReplayFast.packedGroup 6 0x3e48214dbf98f636fa94ad2952d0537fe6fb8dfea8db51b414d83bb291e320c7fa4f899f12366441c8807095e371496c8cbcabcf579c8124f899b323e24a7288389f1320bc41581a11b5620d441b80e31f125964aba95252c120d6c695919b1e5e44ac81290bd028e41fab2ccd99107220dcb2c882b1f1220bc3c48ca30b823792b2cc82f106e038c41581a11b3220e440385071b5620d4419965905360d44b43882b1f1259649ae80f7261220bab43c8311e4618943e792cb21165a1ca5a8fb727523b8cafa530983064232b2ccd991daa20e27c4c82f106e038c4158dab106a3e2496b829b06a25964aba960905224d7c98481f92bca36149aa88311db20e3c1d3832b25c2049c96656599f1220bc6cc8c8b105620dc7c483511b5620d414d882f25ae038c0d088312cb200e40568edb05160eec0839059023e04ac0948c9d270e577ab2ccb7513624c1c50f8ded2cb242ac67e90b5289220ac934899f240a42dc53e8dff150a2cfc41b8f8906a236ac41a829b1d4a2fc44178d991072201c6178b9d17be20cc8878a6917022cacac59663170e3ee4a2092db294e43248e491351f7e458485294f8991720dc1a88dab106a0a6c257855701c620ac0d08839100e141c4198f230c4a1f3c9bd92cb211652d47db96870e7a57fc9d482ff1c363b8c7978d91191600e472e8edb213639cc6e98e249dc74e2c771909b1d6d4e1e8be9386a26b17049015491a922386a7c4cd991daa20e2916c229245936f61a8910ea3bb29a4a7e56759f8a48d4b3a54a38d7652626cccd990ede20cca5191dd26be12bc6de8f890dba32863c09292a95f14bc7e24f899f124c528acc76f22b147766cc8833294636f42ab8f1921ee527c3c085a50b824c548ee9433295e11bc6509080a9470edc3b784af0aae20bc6d58835106e0a74a5193df2752038c1c991fb06020d6c6be8d99106634c489a8137032e3e8c70c8d4f299a364401e8f9104664b3c6e9811f28ee3894770931d0b1617a482f4f9187260a74a9195392226495c69a54a3876e528c2e088331b7a1aec4178dab1b3243dc7c48f91220a45bca19859d247d441641b88350726548aa17c233106e0e4c14e95ff285e0b14882516f906e20bc6d588351b7a20cc6cc90f7053a3e4431495d9226a20cc41a8837053a1dbc25785570d76038c1c99257026e065c70c92c91f0a533472e916f19ee35227c8cf89100e58326a4ce251d6a361c9608d48a94720cc6de94a30b8236ac41a8837105e3e444198dbd1b3243dc7c48dd90c5244d4b4754a38b821aec7c494330b3a48fab47cf890ede12bc2ab85c110661aec41b829d24ae592c263846f28e616142ce8df12d1e38e41fb94a31b0e38943c7967b20bd376613e8dd904d207bc748528b8f12510a8b7c5c122de361a7b6c82b015a00e46e64f9187260a749e78f911ed936f64179135133e287ca2485c113624c1c8558dbd251633f485a882b218a512c5959269143e37fc7dd90b91b324d7c41781a11a5639746d593e72aea0a44a749233077e34c45b9968d0f0253a2b46c76f26be54349198801077e5a342578b2b1066536c6188f192a121b74257943b0a9e4cecaa683eb225a17fc8b65509aa364b6c76b935f181e155c50f88352a122e044198fc3173a2f7c5348f5928d63c4ca7b950722521c3c797835b2b7a504c1079444aa0f4a245f79506a18b20bc89a8dab106a20ac4178d99106653a4a6d876f0b820edc8628b8129ba2fbc4d89307143e37b467e9269133e37fc7dd9449215642d425793d52bb22dcc2ab87811f722cfc6188f1903423f0c5ce8bdf14d23d64a358e89216e42fc76b90c3239256d4abe958b1c4a2e1c5cb9377026e041cab08c95253e06048b4882f173a366441594e91066536c618876f0b820edc6d58835095e4f54aec8b73133e287ca2494dd218a29a493489b11bda37fca3585571e323d64ada87812afa2fbc5ef8fc317024c1c67e8fbb1d12562c5c38b9726ee4c9c5fb8b3f1f7242ac85a90b7217e3b5c86191c921ae439409b8e25165606843fc88010e9250ec2a78a7d191a33fc41581072ac2060409b81a1192a38945c083b71f862e7496583911fe618a4ae28ef9180e58e46018bf517c64d5c5ca8b8516f2547c59990a5151e3efc0a38c8a99ff548c70c8629299a59ac7f98e391a0e1c2467f93912a9945a63b086dd14fa32348b4957d16562e044158fc3173a0e4490e86291c2a571467f8ef90c1e4e84995950ea43b0e449658b81105606845ce90992b7a426c72e956b19163dac7df950f274145a6a918e190c525334b358e3919fe4772a87d0a526ae2ccc5ca951f2a1d3fce2d287810b82465cade909b1cba3fccab184031ea238e4896908122d211bcaa650e596562e045f78833105649a44d88fc31b562f7c41a94f71666547c5bc8b85172a4d5c5f190e5243a2fd4871928721c23774a6b8c0317fe300418a872f28de428c53e9662ab6b56d48938c8518fa18a4a6250c5a9d21dbc257878125261b742e09233181e53744d89307143e37b467e882b24d2267c6ff8fbb289242ac85a882f1b3220cca6d8dab106a4f541db95d916e63ee459f8c311e323f0c5ce8bdf14d23d64a358e89216e42fc76b90c51b5620d49ea83b72bb2155c4158833283a340c06f8101276a4fec263964b07d63852862cb2b2afa562c86291c91702) (ReplayFast.packedGroup 6 0x23c9b0517790564f648bb5041820a0404415819f22ee0a44713817904da023c9aa4e21906e20bc71081371afa35ca983c3b7260d570641986751d694c16ac78fef88f61f647f79304a60f3e24415819f260e041c743882ea60f3e24415819f260e5704afc904102121e042e0876f1d514106b0181050202389c82053079d0e20ba71ace35106541067c4810502020424ae08781181e57e44198fc3170226c44158f17143e37b48208aa3260e33f40cf92c32a3652ac59f85c11ece2f7cae28137105d57160bc8e75286a35dc0c381812b8a3e24415819f02f25704a1a8f172bf23fc47c4882b033e05e40c095c1106635dc78b85c102021e042d295f906fa0de4ae3930d2ab21884b348403262236546e68e5d1c3602c4043808b011e46940e18617207a3394967938103d608227f8c8331aee170408281010f021694ac98ff126e64d948318e35292957165958fb90ede3ca4a2094a70eb6430caa88b732b16468c86695c50c421fdc3ff8f131e6d57165ef8b9d2b8a4ddc417839307222fbc77c90ca9c6b1884b345495906616947d395c7213652546e355c7830e20cc2d28fa72b8e426c71a92b1209e100c72e903d19623bd2ae0d5c11f1220ac0cf81071d0e20baae0cf891056067cae08e87105d5706ae081090ede17043c48ea8aa270a744198679084214dcade8e2b2a2545563b7883322b245548db91630d4e4e0aafac8371e5e57d478a8cd320554c167ce87692609570641b95c1106a0a747c4882b105e388409b8ee91c5e08c496755c19f1220ac0cf95c11d0e20baae0c82b106e38847c4882b2b823e24082883722064b3c084882b1e2e1da4afc87d908f6067c8778187030205ac8c6882f2bee4b2407183932abe38bc0399079199a33846d882d119865a449c992c11d4157066f9882ea75b20ac14680b126a934466868d109b33301c601948f1b3157e6afc8f891056067c1da81071d0e20ba6cccd9923cd57e6afc93ad106a57044029520ab833e244178137105657049d688351d9257e408487692a553b267c4882b105e3b2409b95c09d9320bc41b882b1062588409b8101020a382488183b71c5d54862529520a75b4eb4afc961b1f123b2441783b71dd13b26415876f2bf2172c9d68831021204040828e611c1220bcb10954a99232e3c5c8825904ba46ea9d6c3b71daa20dc14e88312abe20baafcc5c12bf220d49d687810d8a476a9d6d5f9105620c47c483b7106a1da49e78837105e3ba409b962127d2038c1c993ad19223b2482b8ccaabf33e241db85c10ede57e43c095d91d524fa441755d99f121dbc41883b7105e57649f493d4abf320c41be8227076e20dc6a2882e9f133e24afc8dab2b7620ca6d5c8332bf236ac7c487811016460436e94e29b5757e46d588351f1220cc31088372a7a4a44889935f28da20ba9afc82b1f1220cc94895f926be1ac4310880b0baa12bc2ab883706a236ac41a953d033e20bc64580e30726394c7d9956d19aa4ea434892f31b5620d417f8e1b1c424a441d9882f0726038c2ab95f91f12552487c8e4104fa5784ae98d8f263211bc9bc90811cb240d40178f2f297632d2979d1590ede4bcc25785570b0a47a47e6921f20a54bce98c846f25e5444e41b92e50a0e20e441783b30726444ca179078a81b20e43ef8f22a3033c648c05089906e0e4c6c88f2f1f663c543c793a91a114a467c484af10161e2479455f9abf23e249f895f929ca20ac948908906ae3e246d58835106657e4283940d0c6a20c441b882f032e038c08390591cde4b349f3930f0252421484d828d1cba45f4af353e7a7ce42f441b882b008a57947978d8525960e3c8118127275259c2948d5f929ca3e2441781972522425c130938aa12f57e47c48833211218d43588dab106a141ca06882f032e20c482c9291106e20ac1dd826504c24c0419890972d0a3cba84bc82b106e4b5c07183512bfe579c1c79096a52320bc8448dab106a20c4afc85071f1220240cb88330d6218d413d940d106e038c4189059020e20ac1dd92d725220bfc17c82fd05f63f8477f83bb06a2041c41580391da2047c1318129248d3bfe6c28eff244e439a948c82b106e4b5c1a880e30b7e20c481195ff2522579c9d492cb071e397488c8f6d015e491c13187411add5a1601c9684a48f491c138828b24514226afc85071f122024257876f211256fc78586e72632137488d531787de1322758d46b1bf957e66d58835106257e47e6882e9edb20c482691c51b9a3db475893169b333774a3555f99f12202c7324eb1906201a412f8eb0a62f100c3048e391b2a361412d9316a15b43548564f139e2611d4afc93fca64f43549938ea517dd42d65f190b4a1a741cc1cb917ca9572cfc7dc90bea15b42b46038dfd1d86437ab0bcf0d2c2e52aa90fd2571146487a6cdcb951b354c9e99390d2a16b4c9c5fc50c7970e431a855d0ab2169378e6f190b4a16742cc85a50ad985e42b2778cc2f1de1437e61790de9feb30c4856548f98623bc2a35cc3121bd35ae72c8feca4b7496c41855958ce65652640cc81215d528ea518832ad235a4441a566bacd620c280cd019105d5036151940c9cc70ce47314dc5894a3712673cce71ad532c60438cb0ab971da4ae55059875241627e6cfcd107154660fe9518acc3598441b4f339e6620ba6ffcdff28d54f6e28693daa087))) (q (q (ReplayFast.packedGroup 6 0x404b018e271cea35dc7898f36a1133e240828101143e37e44178137282e1dbc7748c0f032e20cc7e1908917024c1c5518b9d257638841db8e2716e62cac8b99539210629a4048808f219e42cc4e1899f1bea37dc961951b25b63b5c8618a7d267a26bc6f790a71dca4a245998d391cba10a4af5903d239e51d45bc957b214633d42e08f76a07b20cc7748fc3170242247c492bb16e62a8c5348a1f1bf2433c4178137076e420c08281011c4e45cc4cf8df72586546c7108b2b0212023c4e18091267a26bc6f78ee52512468c8598df525b63b5c8618b9d26ee36bc0cb8d391cba57ac5f7827f228e42ecb018277207a475c133828f1df2434473a9539282e1dbc6078fcb17be51946038ec3291e1b646504d39905e04140808e27026e0edc77490bb2c064c1c69c91cf294650d269ccf89105e04dca0b90bb260e34e467492929a733e2408281011c4e20bc09b83b7211242ec4198ee92c0635dca9c8e2125761dbc9838d39190607d415395d304ce426c82791991d723e7c792841f2a9934e64198f892c0635dc0cb8e75210604243b78d731b1650e4aa6915907d634e49fb533d876e525cad591d69dd320c47c4882f026e065c7749089257642ec2e5876f1e2e0edc0b94f17820e04247bf4ee99f1242ec418882f026e505c1dc8ee9032e3c5c08284a52aa21dbc65050bb876e4c1c41990bb0d6a20dc8448f89267a4fa4310882f032e35f40b98e0f2bd64b249678e5d1b16329c8418e751bc24cf47c49089105e35f40cb9083106e57ac0b992cf194e3974964839301c64fa4983883321761ad41ad829d1f6250d47298e191b224ea48278e730f5219d471292c12359378641a87d91bc21da494293df1c5644a465984210a6e5972715c8350fb21da49428e2f1c561b3c9bf8feeaca320d43ec85912ca14f7e41a87d9209e47dc9d48cb322524f7a942c8350da24a12789c76f1e261fdc86c53e990624cf485d88371f12420c41794171dd20e4c9f48e9d106a59b4b1e84db28f53f1e1f5939699c7075467153c585124f1299ec137105d59469b1965126793f2e13e876f10621f6492d847b0b223f2c7e3918d1f3e107c33a91451e7e4d4ca6c50bb9f120edc85d8ee9105d42ee1db90bb21124aec4188837106604040828e27105e0e4c93596131f4636e4ac9526ba1763e2443788372bd639744178393076e420c0c1908902020414713917304fa4aec41890ef0b8204248ac953910664c1c35d926b1e9248f47704db9a86a44a46dc50bb826e20ba844d3071066459c84452938ede0edc3c088330b4a170435d8197026e3ba49f48eeb1e2e041494988351c4e3c14aa88d77085642ea935c8370726038c09b9417032e1dbc2e08ee927d23c5c082926b24da347c83993a9200e1e9cac35089a1123e241db882f026e505c9f487891e5147b62e091eca1130ee441b90890b8220cc7c490411b4e20d414e882f032e04dc1c993e921fa3a1c74e8fa31e2e420c70c81052b0e43bca668e270f461ebc8aa548fa91e3ac26d3d0411f120ee441b90890fb220bc0cb81371d0e3c5c0828de12b965574ac350419f120ee48208ee9105d410641883b9106e041c084882f026e0e4c74e88352cda4182844cf89105e065c09b9089208220cc7c493071b4e20bc71085d5026e505c3c0949f0212040408292e9105e38840cb8137282e589441a961b020a04041dc8e270baa20bc3c088330b4a527c6bb94351c6a57bc1c98e80a5d31d54ae88f0508564ba4b2a83b71c4e38aa844c3b702e53a0678290629b4f3e244178197026e369c8208833260e1aec7c4882f026e20dc0cb95eb1cba38842ea839301c6404ca0b92c9021203cc08081051d0242247c4882f1c4220141dc904110664c1c35d8137106e065caf58e5d0c42570496487691eb942267c4882f1c4220141dc8105020204dc41b8835053a561a740cd1f1d0220d484483b7106a20dc7c48137282e175468f8197210639d4a894da7876e05caa89c837072604dc70c8833260e1aec31095c12582389cac395131b0e46b43da87a91b4e3eac8274e818baa3a0441b8d1f1066188423d87691f6a545c7238e530f0a4ea472690509ebb1f647c480f308f604140808109072604dc0cb8e272b0e420c73a9435225246347ae92c126a61084b2e4e21832e0edc7108ee91e2e041471450419f1220bc09b9417032e41049aa961b2c4a20d41db8e08a6ab20bc41b883126aa3a7441a4e09826e065c41881731e2e04147048c892a9558963c085d50d8a5894a3d83b902e54d567c4882f026e065c820883126aa1da47c4882f026e20dc1c99417208220c41dc966d28b54d569aa8769106e0e4c09b85d524d60edcb365355876e05ca820c8311f120edc9e7882f1c430edc0cb8f17211d3c7e2ce92629a3f44a414e8d1e9c470d447118f1eabf334348f54f17820204fc0b95307876e4c1a723c69f0abe402a730c76f0b963982983cf89260e20ac0cf8e471f1220ac78b95f91c4220cc98390410c42172c0cf96030ede041c0848101020a3dfc3fb87ff105e04dc6f98e751e264d547138d76a6ab0414080882b26aa023c1488e271bd609c2723ce47194a05ca9aac82b033e4d549ad909b201139367d2855d1c9a1332710c3b71f1220ac7109306a08320ac0cf90411c8e45dc0b94ca5827e20ac022819f05224f647138ca526aa) (ReplayFast.packedGroup 6 0x3e4ca288e650e0650a46a6918b27c139967328e5f1a963e72a1ec8390d9e400c41955f19c1a53ac41a90bb10721b3c3b487cd08f6403c6ae90d3105e3e240cb83bf1f2605dc9d690ef0e9e1d0caf8943d1a224c5c41987e52c2646e298bc6070b3e1c1c68a91b8a1a753ac85d8839106a1f3423d95fd21a6353498b87690d9e38347c4882f1a024b9428693e1252e51448c54d01a9d620d485d88390f9a4c5c36790031065462e7ce918b1a024e5a869d31729d620d485d88390d9e44549728f89105e142c286945121a54c5e41b9317106653ac41a90bb107240b4ae58f89077e1f34706940f105e4c7ca0f5317a17620e4402883104f63e241df8e0d106e53ac41a87691066503c4179173283e04d411293169a2b1da40bb93ad24ee34547ce53ad9d1605daa07cf89217620e41df8e0d1f2653ac41a87cd0ed21b3c23d8d5d201e20bc77690ef1d1657c43a78743287a34448e9521797c6301c90b8ef11bba437c8f34e6587760efc9dc54eb9f12383485d883929d61b644178e65281e065c41b88330d764eb43e786252b3e42ec41c94eb0db220dc6de92ccab3f47b4acf8d8b083e1434215921123725704a0591cb026642faacfc833217620e431287cf0db220dc1ad8f891b4a3624acf9451259b42ec76a8838a75b3e2470690bb10721b6441b883124824eb46c5961d1cce388a9d6cf89217620e46d28d8923aa514476a540f906e0d6c85e80e3032e20acaba91bf281e4eb496695e51b0a0e5c1c7814b024e46ec0bd4da38fc6368a732cf891c1a20bc0cb90bb107253ac36c883711ca20cc3b785c11cca0eec8ce83510e821d347c98e2302ee04d487790f326021f3c31290d924ae3fdc8fe87e3211657fc9d483011a0e1084a669211251a3d4430553019cca42ec41c94eb0db220dc7c483bb1c1a20bc711919d026a43cc98083311f72287c6fc819714d2433c55188331bee4254961951b29562cfc6de8b2b2882529c3a6817721de44d47c9874114e229f454285c11d4a1b3c5ef8bf10dce1b944728b8110622dd4ac490c72cf2100473691d32752165c9f5932b072e40fc648948d23462de48668b8521a2377ca328c07215a3bc474b90df1bba485c5f19359173a498c656963b23fa4a6c8a5851d20a959e67c483bb233a42ec41c86d9106e3a943678bdf17e223945c08aa3105626c4b3c926925ae40fc648948d23462de48668b8521a2377ca328c071de23a5c86f8ddd242e2f8c6cd90e129ae428c4cf90a69ccb42ec41c94eb11ca3992958d2b11b0132ae1328b9c9bef287c6fb54eb9b8a3e241df94eb1906383463d8cab105d4be685d8ed5107153ae41990bb107253ac3f292f90ede3e2470690bb10720efc4178e2329d620cc7c99411106209ec9c287e50f0216942e08f972c2e1dbc41794eb106642ec7c48e0d077e3e4ca0888312a22490498b5511905e42ec41c883329d61f947c48e0d077e3e4c9c29411106209ec7118f970b8216943c0876f1dda43bca888ed4ac2f418cb0b91d72aae4a349b69239238a0fbc6aa91eaa5f350a431d86391f3a1e0497c5617906220cc85d8839232e4a348798ed49f2f1dbc115863b0c7209a47ce90f3194154461df87531ba720cc879928d1ba6465aa75c833217620e47c494eb0f9e189441795111f12383485d883329d620bc41c86250f9e20dc1df8f93283e3bb47118f972c2e3e2485d8e0d105e20dc41c83bf1c46335c76a5617a99a42fc2e091ed217620e43b78833105e1f3c41b862523fa57d43a287532bfe47e418094ecaa23400ca888e5125ca5144869cf310f124ee285fce0d21760d6cacf8c7f2c3957d676a8838a63f42ec6df835b2b3d3e5ea758f971f12383441783bf106e388c66b90bb1daa20e27cbc76f217620e4ae5827b106620bc3e788370c4a3e2470683bf1f2647f47118eed100a038c8f68f970e8a1d4caff90f3263e47e41349301278e42bc946824505920854924917f1b2657d27cbd0bb1daa20e2a75d0bb107253ac4028dc4a9d737147c48e0d077e53ac711882ea9d753ac7dc8f891c1a42ec41c83bf1f261fcc3fe8b9d10622dd441b8833143e2a8c41780e31dda29a40c381811f2e43cc1a887450ea64f1c857928d249229f46fb8a71150a42fca1690d2a17f2cac50f8df914d2433c8558df521de1dbc41b8ea517e22e044198839167e44d485f96171f7e3b5c86195af2a36562c8d193771b5e434481f948d16f22e149ac91c7180e3bc48f390df1bba485c5f18bdf08f61f346f491f922fd3e5e85d8ed5107158761ad80e3032e1dbcb0e91d71b024db41f784a509e63e5a762c1811d894c5e1ad819701c6507c7768e232c3a475487791d7094a13cc98b936c9c4704cca0f54eb905e53ac7c48e23026651443c485c12771388ea75876f1c460eec2528f709c4720dc7068e23094a3dc266bc3bb1c4553ae7c48e0d105e20dc1df941f243653ac85d8ed510713ae675c81c7106a11ec3e68cd6a1a708548695385907218d440286d92709434e41b90d3204551e62f794789c1b041c85d8ed51071567e41c92e523aa567c8dc5479a72e09f4a3c83bf215e081c0f58e0c9c8f1fdc723532f883a4842958d2b1265d3a2e87781831d153b0e6078ec2a1773e244178197026e0edc0b980f31f1242ec774882f032e04dca0b8109211239843b785cb1e2e1ffc4198621020a)) (q (ReplayFast.packedGroup 6 0x43ee3b784a5106a1f3487d847b25ca142c2868fe51f8e499297ec6c525f944ce89992fb089e11446d2558187020e0c11d82432b0134a62148d289efb20e409b8f7cab6320ac35b95b09e3b1d9c2e587d91e39536636294d89e3b1a742c891509b930fac9f05131a66a57b47884e9b87da3a6a70bc69d1c2d45963ec869d0b2245928d5c837235644c41a590bc9beb12943c18f78a8fb1dbc78c878328f941ee90092cb213a41ea6ddcb2b146236ec6fa92db1b9245c45ef92612cae3c7499590a521463e3aa02cbdf106a50149a79588a2bb20e48ae8f991b8e08bc0a89434a22b1e2c7bc8d6ca9eb594c5188a1f1fb25634a7a52dd935e20ac7ec92dc9cd320e43e6847b24fa1dd4734911524c9401641c850d0c76401285acb8526ee4d6485a51158a1a4452a14d2cb2851378e19391949b7736ec6f14d0f9a1e378a85ad0b523ea36627c7d289249e468c7c794ad23923b0a64dcc9b2351581e3589606aa8720e43f286d91e32550a8cecf8f2959517641a87d928b9375690591a326ee4c9c9ac8b851f7253ea761cb8526ee4d6499352ed967e4bb2993c83517be42d49938ff51bfa51aca588ec31d4a2fbc8fa53b3a8d64a249d994b09ef33de44528dd49dbb1f6476e8e1899cf1e24a034c819f3615a48ae5589ab1243448d18ff526ee37f4a3294b128d53f8e1ac819b1fc531ee63d8c809d87302476154b1980e3b0ab27cb352c9d3fd66078ff4a3ff47fc4194f8d9f1a52c275ecebd106d3fbe7f7882ca42f485c41a555baab620e283ad075107148561d59214aa2b04cca8a4da38d7e368a723c76d1c8d33ae6758ce6ab0b320cac250658f8a1f7c3e153c9a79220e27a0cf41107134f669e90649ff30ffc8d355f58f02170471c91932ac5457e41c880521f539e63678e789a870a246a14e678f063b047335217906e2fc475290d1242d39e64028e78a2a345448af4f7190620a741c98fa320f5485613c818524293af63c585a51d7a1214894909d2c1d536639394d8a3e3350c8f88842abc707e4af14ca18ede328283ac3b3054641d2706c28b1c193f467828fd09db307e41488ed89c1b09cc13855e3821a043caf151ffa3fe20dc7258e152985399ea1c8cb8acaf28c4b2b4d1b88063d82adfc4b90ec61decadf4dfb9bf64292766cecd1a35595e50f8fd92cad4bb69768b78a42f20d45ef8ea5242d42ee3c486cf0baa2014742c7691d0952c659f94b0a91352244154f3985163ce27a0c8071e8137266e48d64a587343c9614f89905e3e2485d80f31cce4ec28c9c6bb232542ee7c490bb107238347b895f5106620bc89487cf0fca18947fc941125ca12948ce850b0a1a1dbc66c55f58b8257d44188f711c1a44a485d8f890f024ee41918325105e4674972883310724e143f293dd19b557d65ba88311ee238348948a1f1bf242ec41c8f8915460efc4028b9d04f657d48b992eb19a208a44198b81219e4b3c3f290ab1f263b1480287cd106a2f7c4178d731dda388c53491d521de061c9d78cc523ae49244d78b2b1db250b49b68ded0ede58746fa828f1df20fbc04592c317de267c4e1951b1bde37fc96d94f71dae4a2459990c7239243448c391a326ee51948568c07181e3bc43a991e7098e437c28d8ddd1522300c5fa8be326b22e145bc957b214629f48535187a30e4582afacf711066169485d88390fca3e244178781100a0efc4188e0d0ede57d408383250ea6336ca288eed1c4608ac65490ef1ba557d685d8ed510713f8e14783b11fc53dc67b888350ed242ec41c95f51c1a44a441990fb0a1a142c79893aa9ee3383441b95f5053644a43b784a51ee157d641b8e0d217620e4afa95cb1f1220bc0cb90bb107220141df883701c657d43e792f906b63834894827d1fba36fc0f395f322e620aca16826b2bba334484d91d5256605cc6b98e75228e061c6c58ca71f0a4b2c173838f23ee4a74421811b1b3a0cfc9b155cbab9620d414d8ed4ac3b4b3cb0e5363906a4d8c2c48cb2abeb4be47c490bb107220141df8837106209ec8b9822504524b3c4178e232c394be685d88371c1a4be441a829b2be9433e6fc8a69219d4be685d88391f1238341df92f91f2604243b49129020e14342858f310f121d6a97cd2f9032e20ba97cd2f9217620e43e6847b1f1220141df88371c1a44a465d93a5205a20c48c78ccf1a9a20c413d82a1057e0b04b16906a9a9b58fc9b18d4d275a129c68a53ad9c1a44a485d88390f9a4d8cb1f8f89077e20149d2902d1062463c1928ccf0b821da423d93ad02020414ab982bd1f1651e4abb4cbb894a4be43b490bb10721f3423d8f89100a0efc41b8e0d225220bc65d95cb04fa3a2c85d8839100a32ecae5827d1f120efc3e68e0d225240143b4847b05420a7c90d80e325961da423d8105259e47544198e131cea4c14415959b1f0a1aec72e8eb4a43705cc0bb93ad026a486c8fc8cf719f620cc958826b0b82100c84d8e5a9d1758fc9d68e8b020a4acc8ea921b19a209a265dc769217620e43e6847b1f1220141df8e0d225220c465d8e0d22521da414d85c10f121d6a65dd63f275a3a2c0808105256642bc09a8cbaac5b20c408292cf1c2258b297cc769217620e441b8e0d2252587c14d92f8a0d705dc8358e5924ed38367c48e0d29d620d485d88390d9e1da43e6847b201e57f4869882f2be250f4972850d252e) (ReplayFast.packedGroup 6 0x359451892c31fb25634a818a7d105e29a4a7e8d47214a5a0c8d18d0f216e52ac927883310724e247de8bdf219a49a45f88b3f1546428c9768b851bbe519490b8d9b21c2267c7c64edb9b0e365c8bf8835053649cca50909b251a100c10090f31db64754a48517f8f12553c79a90f3251a45fa899c8070f1244ca7dec8392a9e11ec7de8de8a5af20dc96b8835053633e413d8eed1e6a58a48798f091e723cbc8dd902307020e3c18c92f528553a665ef8bf11fb2287cac694fd214a5a0c8d190cd26ee519490b9359170a4bb44cf90a89cef3e243c48401094a488441c8da3274a39dc9e48d70a73320cc41c8789094a1b3caa787690f9a11ec7428eed27321fcc87784f11a463a643d095bca9af20cc9018833106209ecb198b751f12287c6fc8d6514624b0c53e882f170220e49e788370f12343c7ec8f0d29ae20cc786883104f658cc41793cf0f12524c9a485970b3a4cac6c3939717be2dd44188f89143e37e46b28a31258629f44178b8117e22cfc6878a6922e2575485b94ab249e3af45ce8e4f23922cacac58fb923464ddca32921726b22e14a7d920b2cae4292a6bc82b13624e2496b922d2b1a351c534950329fa42dca55924f232220d414d905929ae463ca29832103fe0804879876f24e654dc8ea908d2c5203849fd93d70302201c6918e7b22fa37143cf83eb2bce109cb0654d7906620c4786827b2c661e248bf883310724e2431a8805106246445ef8b7517021e2467d932b214a5a0c8d190cd226620c441a905917be2dd45f8883715463bb4851818125da500c5c294d71bbe4384a328d9b242d44ce89985412bda3e02a01c835053607bc0e383371c1a500c1975191a45a20e4aa790bb1e6a464275ecf890f1210042529221107220cc6d1827b2c6618d475e92e5279235c275ed3f11dda43bc2008833298e52a475e9219244a142c836539790721294aa787690f9a11ec77690ef272e3724691534b826e38ba9e7c5c11f12287c6fc8d6514624b0c6878fd9279e26c4ac69503216e52ac5c08833106e4d2c738882f25f6557c4188fc316e6493c1c981371dba20ac0cc8e7524d22fc43c48b3f1baa3e8c8ed883517be3a945348cf7106e4bec4178bf1269639c409b839310662e049e789b1105649a40cc8e751f12287c6fc8d6514624b0c7ec958d2a06557c4188edd1a1e42dca558fc316e6493c3c48dd51f46476c904883499ef2e748e495f919ee33eca0295ad133e379a8edc8311f862dcc7c48789094a3f6450f8a310ed211ec8ed9517231a38946ad8b9d133e379cb4191a326ee36bc86a86ed0dde412c21094ec9ab720c4712868f1ab64cdc21092a4a5f74d2c76a53cf9ce220dc417934b1f12287c6fc8d6514624f3c97d8b9d2abe36842e087691ce220dc417813726964f3caaf8831080220cc3c48dd52926474c7d1859719e656cc6c34da1906a2f7c2e0883714d23a9441988311f862dcc9618bf11a1e3f64a4985971c0257e28c9d4cd232557e653e9171170220cca8194fd216e52ac92791c921a23fd46fe946b296251949bb91a32d064294901932a99e733ccafc555f8f12557c2e08dd4a5f74f3c4198e71106e20bc1c9813726961e242ea8dd52abe41e479e92a2a79f4d2c76a4f698b823a747b488349ce320e476a934b821e043441b934b1ce220ba9a5d34b065a20dc4198e57279e42ec41a8e9d105d4d2e41c832d1066395c417876f0b8220cc41c832d064e04340878789215e4a3470890bb0c6a20149a592fb1b424124a65883510561b9491692c5220e4ea48e294011d3e1f8c3d287991b063d449974e578b82480c3c488311a6a1f3c31290939fb65334a4ed09b22fd52d69f094b4a6973e2441c85d50f1212946d1934b080239dc91093c91ae139c641c81371ce1569641891cf0f9e533471c95a523a60fe41ff8d352d12360ca4e90929e070fbc7128efc9a8f28c450f958d1bf23f646a38a691e0553269d2918e9aa346ec6a854599056361ca2c8d97080653229fec8312b6e424c7704d3d890a34f27e6c78b0aae12844178137077609ec7be8fcd044e20d423d93fd1cae080441992750b4a4e0c77d882b09aa48b49cf93fe9caf11ec25085571cae33ac7938eb3044e1e2c1dd93d124ce16fc84d9123106644c42278f109d9b20ac2b48ecca457385ca9c8d34a1e343c4a458d829cb7489490c852aac0f16943f2878b1b863a0e7419196a13b4274b03539fa5964e7a6b5c10d021e0eec857922d21e5442e708910aa313462493e84010d6218d42df92631b0610ac9ed8d6b1cb648ac9f690ef23993d5690c92251ea939de285850d080239dc6564d7b880635ea911d2231fa63c3c7cd8f649e3f39648e64ebd905610043588ebd1e3e56c2a01c835280646148da4ebd906610a47ad8e72a26333ac89853338062060c07c80fb2665331e2e59174a5471dbc9308e16a9ef29f45188a1f29ea5634a7b4e179c2e20c2904c4a510621dbc34e9189247a3dc294ad1c925294356418883517ba476c3ec946521aa3fd46fe946b2962300490492a30dd638946634dd5a2520a748ed8834a52b4a546ea50359cb240d2b03c8370f1616943589607026e0ed475e960f090e4cd4b34900728c6344c2158d171056066495091951c6e49dc0879618ac8f4a9cb2353ed88ea4fb27bccf7920f546261f684ef23123a6a7e3d343210d)))) (q (q (ReplayFast.packedGroup 6 0x562c7dc91a326ee36bcab18f67264e4d645c294fb2416267c6f355639d0620c49e796031f12401495a876f23da20cc35886b921364adc41581991cea58cc2d28789094a558c4189603256a4adc41587e11aee4dac119823129da361c8db92c50e121cac7ba8ead2329558eab182351f4651149c194351de60cb470a8fdf07d6023c04884c7268256149fd8153276a4472ab1c83110663894b0192b50d721ab484d92b7105606642d2878927fa3c1c11982311cba4b14ab194212bea465430994cd1a3a35fc7e24ca1894a1e244198831259638643b792611942533437f94ec9c7b20bc9e790051d0658cc41888330b4a1e2430083ff1c7a580c95a919726d720c49658d771c3208d4a665197a32e08d470a9435090e4daab19c5c1105e20c441994db0f124adc41594c72c6632e2741d005279e20cc3c4827b044e17049c18e830b821e242528eeb1066170495b882b105e06641138e31287e3f3441a8e871bc642746b54eeb9dd656446504e839066169430083ff1d821f947415005a79e20e436c8ec110661294417900525ca04d4099941110621704650960721e64a32802c82f279e20cc41c87e50db23b042529005105e4f3c4198839270a5392802c83129b61f3c80295411056531c6509633865a395aa72c6d9094a53946509167105635aca6353cfa79e58cc417813727ae20dc1c98f89143e37e46b28a3125862fc43c48b3f1a1e12947ec8833170237147b4883116e63b747e1955f24d246548b59503212642dca5585c5249e37547d19159106e3e24b19882f1b8a3da44188833026e1e2484985c51baa3e8c51883931dba4f3caaf919522d606645b98bf104fa423c96a80e11e66406c8098e5d197e3a946cb85972b82361470d94932136324c64b8c99203e100c8e9903524993a9641780e12036171453488331f864f5c50f8df91aca28c496187891a1e12947ec8ea52a2e563c2a58fee9d4b20d45ef8ea520ee06649c492ad29be4fcc9605077a0ee32acafc515996564564ac58de52546464ca66944123462e744d8937723b636bca0250938b8258cc41b882f072604dc6e28f6910623b7441993cf27ae1e242528dd51f46424c419827d26d2426c358826aa6d320dcb19882f1b8a3da44188833026e1e246ea8fa307263b749b4516b943e38029b4d4cd24e54fce3c484a527e64da41fc916b1a1a15047b2933b226d557eb198dc5279e17044198f89106e20bc7b48831094a20ac75f86bb08020e4c09b8edd0f1237546a98fa31abd3da63c484a51ed2557a6e2c5c12c6620bc41b81371b8a38c411982ab10664f3c9eb8e8510623e8c1c98e190f121294888819929e60c840f790f322b23ccc0709689299a01cc8129651260653b2a79c82f279e58cc41b813705560e4c9eb8e8510623e8c70c8789094a53cc41b9633055620bc09b93cf27ae3a144188fa3072638643c484a50ed211ec8c68ee12b6652747ed54f3906a4a7c84993cf2c6655840c08187106e0aac09b93d71d0a20c41c98e19066e53cc8da92a3296d424e8ac90931dc1444641b9633055620cc09b93cf27ae3a144188fa3072638643c49193105537162e0882f2c664f3c41b813727ae3a146e2919510661e24888883520d258fc10095a4ac7f20bcb1993cf106e04dc9eb8e851cae20ca6e2c2ab106604dc4188fa31f1212944158ebf27e64fdc3d387a31b893a161558789094a3df411385c11d3a48bc41a8f3d0d9e1da423d8e852c7e587c8c69666a99318d4a64563390723b54b1988331072535c31287cf105e4f3c3c494b5242607bc0ff820123da5a24a669193294220ac1ff915b2c51484e41996331cae20e29a4d09b0d624fd2b19c8392c663b52877d0ef0aae05dab19c8331072535c31287cf296a480c41b88331072535c312882f0f9e4f3cb19883929ae1f3c4198625296a480ca6b8833107218949fb87df1f121aec3c48401094a48846d185c12692484c73e563390564e249168199296a09ec3c484a51c4a58cc1128241048a091c7de883505361dbc908909b251a4e2c18e902f208a330418093fb2c4e348c6835211906e20d414d88330c4a1f3c9c491fd0f1249cc6c984212422347473993a925ea4644b0593fb25a23c24a9b51919b2620d414d8eed2c5243bc7848d2327f64b42b19c833107218943e7938923721f8c9e4883723fa48b4a5a827b0f1258cc8c888350536441c41a905904f63ae419b9403030202bc81b962f24b23e0a883d2730842484468e8e732752441c19090e921e5441e3e7938908424844297876f04f658cc91686250f1209a48838e470d3a44cc6b88ef71e6a18141f795a29f7b48b441c93891f7a45faa5ac8390bb2174ca5a54d78b8220e476a8833240620c4a6b8225045220bc41993cf106e1e247868edb10663c34a6b93cf2926165c9958d872b2e20bc41c93a51f1220cc6d187890802129491084292732364ca4993a90d764d24418822504522dd450f8df91aca28c49618a7d1702343c53491712baa42dca55924f1cee2e7474c89af25ae201c7ff92449db720ac4d88edb17022dd47c48a1f1bf2359451892c31a1e3f64ac69503216e52ac9278a7d105e29a4a7e8d4710724e24934883317e233ec99590a52d06468c7de8bdf219a428c90b93a52265485e5ce937728ca485c9ac8b8525da267c85450a397022dd47c48a1f1bf2) (q (ReplayFast.packedGroup 6 0x29f44178e1907262fbc8688ff51bfa51aca58946526ee468c94491dd21494fde41993f1200a3b0441c8f89105e470ca968d3110623c643b79261222e2dcc5ce8a1f1bf2359451892c314fa2e047ec93f7046a189c8b9953904fa3804a8185c10ede1e0c6da86dd1e0a0fac6ac8a69227a2a8c6dd53f79f121dbc9308833200a3b0441c882f27e2470ca968d3110623894b0181370f0612949fb85c51b6a4ad49b786bf0d5e3c0441892cb0fc21c3470c8f0f1d563b842788f749e03530c78094cd0e221f4c3eb94b8a6df20c49b79200a7ef40149f88f890ede49844178ec1238654b441c8d3110624fdc9f890051d8220e47c4882f238654b469888312c061dbc93081371066129496587e10fd24dbc84d86af1fb63b8482987d71c323a9c95a85e123e54e6e5ef939b249e4a529b7c8330fd2232c3f092cb106238943b78783094a39149b78df12446162c82986a50d463a9c78784870e1a513aa96c76f24c220e409b878310661294a968cc7286220d434786970d261a54894946910624a8c7128f79115656dc722914f04c23974213914328fa100c1f593a2a38720bc7608839026e4fc480281f923865344698942d1062580c151929f2bc6401441993f10ede4984a688ec1107234c488b8bdf105e20c4b01813705464a7c78c8b73173a07e47868b8127fa08d43138fa3276e519c8c18bef06f629a459594f71c924c541fd9016a9ef3e2450f8df91aca28c49618d0f21723f644d7958d2a064b6c92791c9105e20e409b82a3253e470c0fc8a7d1546451ca7b92dd233a3dac9e28ef8a33b4a248ce90d1234642d29fecd311062580c15181f9285a470c09b883327fa20c4b0182a3238607e409b8833259635dc70c823304623b84a678ebea7fb480484d93fd04d608cc118827f1ebd578e41595e31fbe45248dd511790621b1492d91169ebf4b14a5e91491085534641790051d8220e48e181f90ede498409b93f11066172ca68900503f21dbc4178ec1107204dc9f8883304f6089c7af8ec704e220ac41a909b0d8a11ec97e8dd10d2e1a546949476a9a320c495186212c063c6434e8f3d11564ad483a914f253e08cc118826129a24b1441594c71fbe45240cc8e4910164d4498c95ed030e4b8478290c11e8d3afe09b88331f1212949628ebf297a4b9c90088cb1be2517415191492c8d3b069f88833200a584c3f28ec10ede4984b088d311ccd3b069f888330fca4014b0993850ede498473385c127e220cc9c290051f12584c3f28ec10f06129465c8ed9222a20aa733c8311a6a1f3c9e69689299a399ca618f3b10554fc62e0882f200a20dc7f18bf11f12287c6fc8d6514624b0c53e8b8110663f649f891e5026e0e4c3b792611e1a43ec7b48e9d24a63dc414e9435253e20c45b993cd0d3a3e8c70c907d046608c45348e25133e5334b44837b22e2595c8239477235638146cb8cef105e20dc14e8137072641f4a1a84a505a24c847138d891e7e4182677ccef154642dca268e1b03f6475c87a932102da0b3ca9b50b797be287c6fc8d6514624b0c68790b7173a2fc42528fd9105626bc6f3939b249e4724a02964d165645ec8584cef97be4b0c68790b71c022e7453e882f19de4e6c92791c9280a5934b278b2b1fba4b727b4d0fb10661dbc9308837105e47941c9813727e2401441a847b1ed220c476e85912aba3e1c95196891ff638bc79f925b264656827b4c8371ed220ba87dd3f11da945ee3c48217042a45eca7f51e5a7e23b5441c4fff9ffe201c8f254bd830252f28afc839100a20d4aa7915f0d9e43ec2858e6922f14fc641b882f106640143c493f1026e0e4c15591ed106e20bc9f882ab072604dc419900527ea20dc9228f7ca7eb20c470c92a2a3db34c44188fa31c3247b441b82ab07260d3c9fa8219042a4cc483980e129a947b68f6876f299a510c77053f18f1220cc80288392c264fc443b8135026649f480288392c264b949e493c7200a584c9728837100a427c7c490bb106a0d3c92091d51b125464b068c7f0ede1e2425284012442368c9ed8d7128ee165c9454c7f905646fc14880411f8e052c8a153c790621f3c951527da4fa07e4a1688371fc61294aab93c718fe54640878219042a43bc99683ef0ede4b7c264883509e60a6c82c965f22fa4ce47978181202949f641887cf24f94fc641990051072584c3c493f11f121e2480281f9106e3f8c41984a504f64a34922942d1e7645cc9e38c7b1056089410a820d258a1004a5484e31cfe13cc6d493d705364164751965f24f233746a853d78ede4f5c41594a9080220d423d86cf0f9a35747aa9476a7e320c43e7927d107220c43e792a2a4fb1dbc9308d35299a510e9e694771c723cec2cb9443105549163c488372176201441a8ddb05364904922927d033248b496294c71fbe4fc49ec9575237e3604a3f9536a4fb1b943c4876f299620ac200927d1b4a498c6c5842b268e4b14a545005a00a4f3c09b882ea79f17047c48a1f1bf2359451892c3105e4f3c7419633106620c47e18b7317021e2459f8d0f094a3f6495b882b136249a4ac69503216e52ac9278e3d0d622e74ac588331c7a1ac435c86ad213620bc9e792b71056066473a90051d0620c42d28789094a09f49a48fa704d63d9c11a908f106a0aa4650876f24c2592c71284c91e0e13c42768e5d1f8a3464afa558b9656) (ReplayFast.packedGroup 6 0xe4c8318837225212142d28d3309721e2464d95050a9236b4a234d33ab6e34cca498d3ca70720cc2e08f892b7a4ae48028183270620c4a0c94ff105d524e29c84e6a9ff12e43c481372ac205f44158f9b080253fc35d9493256e43dc92594892432167441b92250a9214f49dd83931a5a3b742955419ab7a05bc80280fb01f203f44199419270620c45ce85c11f1212e495c8789167e28c44178a7d2c92340c59592031c4a32049348ed3255a53bc9658393106e4adc2d289b11de6594c96190b92132426c7e18a8f1522515c29b94589f87594c41988311f862dcc5c08a6922e257544cf8dfb27353206ade816f200a03ec07c80fd1f1212e495c87891056320435d8d5f1eb53f5ead580751fad42661c988372132370c70a4dad87fe17ac6d652ad8f124ab437295a49da705bc07e85c109721e24769928f1c1653ba9c1c5c11f1256f495c9005030609ec9c18f631cb655844174e5b89721e244158e5b29fe524c70f84492b9e11146978e8c9ec74ae42e095bd200a03f407c80fb02de20bc6b3c4b90f12359c9478f631c1659b26b3c8351d3a20dc6b392b72b52556aa0cc5c11f1256f425c92b90f1240140c194192aa247bc2e0882f2b7a12e43c4880b200a03f4a8b88350eaa327c0b780fb01f220cc41886b12572561c41985a51a12180471a8621262635dc13094e6ab0f20dcac386e52b495546ab0882ea3df56f47c484b90b821e24a0c92b9200a060c8f7880b09721e2407e80f901f605bc64f95170eaa20d4aa8837d106e48bc41751efaac220baaded5bd105d57361b49526ab7b4ae48029547026e38fc92e84a5255e1704ade92b9200a04dc2e08f892a8e20ac64084a51c7e1e24ae691ef1aa556f64198f5b9c4e20ac3c492b7106e0e4ca774d539056100441986bb1aa610a47ad95bc9ff31e247fc8f52a5734ae441c8f270f12201c74a4f2790663e248028839105e4ae425c8f2724e604cc09a90f302de201c972923d0f12395c2e090f309721e2441c88071cc6060c13d92151c3e4a34a648f41106e0a6c78d832f068e0d3472d8c8f1c0654746c295810702220c70695992785395e4188e570f9e1894791952f0e7a3fb441c8807281a18943e796350b8212e43c485390ac6150469d841f2a7e511c1ff8dad1cfa17a48054fed9ea60ffca9f966b083e198469d853d1fd9396e415856929114ae6802882f1c7e170441c8789197149ce93988329abf20c43e794ff0802141c6a994891abe112429e92b91a5a396a939c82f10721e24802818324e620ac9508fdf100e03f474a52739f12129441788390f1240140c184010d7632047a992730b8239b48e9859d22ce141c40391d91fbe03f46e58eaf0dce4b642f58eef207636ca8b3cf8922ce20dc3c48401094a40146408f530d7649cc2148d930b82474479381831c7e4ec492e94551d524b4c7f38e9308c634d4a0a827b21d656740899424a3b31aec41c8f890f12476441c88070a0e1f3c31290031ca24b64a5951d990621704a448e1f25b2573a91ed23d10653b4e7698f27097a4ec2793c6cf0f123b4c71f8f62a47b401441c882f106a553c71f93b1097a1b3c83050059f12401427584a5105e48f441c81371e4e47640bc92a11f365214415523d905e3e2480284eb094a48f43c18df5105620cc79391d924be58446f98eed07d6550c4188d6b0b8232e291ed23d105e40147c484eb094a47647938df3105604dc0bc8f9b290948f676a8f89200a3c9c275882f094a4764776923d241a46f441986250f9e20dc6ca91b31bb639d4087883725ca47548fe8fb72cc236a40a48fa91e1e35ea73ace7525423e6ca42882aa3674014275925f07d648f42ae855f0c4a1f3c8d9957f296a4f848d393c9237259ac3f1865b0cba569a906c83104f620dc417900509d612944198f2723b2497c776920d00ce46cc76a810f021a4b14aab924122bd46ce80284a523b213ac92f83ef21d609ec90680671e4e3bb43b78d950f123b548d98fe5065a043c0868327258a4b9470890af1b1e58aca658e1b231220aa814d343205244a495f525f8ede497a7b8c1371ee140165c08833200a3e245188a1f1bf235946878fd9105e29f496193f11d8220e409b876f24c23c348e1952d173a34c44188b73222e580c5ef93f7105626c4aba8fdd2b1a53d47df8f7b1656540c85c92db249e472472282352a723dc45f790d114d23fd4a7e8dfd214a4eca722c8331f121dbc93090051d8220e441793f1238654b469893f710563f7450f8df91aca28c44d88137033239d441896032aea3dec7df8a7d29ea46fc88b8bdf173a39148ba8f89105e4fc476091c32a5a2e7480288330ede498441c8d31222e2f7c7868b8116e64fdc4158fdd1656287c6fc8d6514624b0c68790b91fb226c4ac6950325b6493c8e49269026e1e0c2e088312c062dcc4198f0d10722e047ec8a1f1b6a4ad4387936b17de5014534899f1b8259328bac5c116561dbc930883310623894b018b731e1a20e43c18b81094a3f646da9175256a35d4a3596891dc253348238f0511821a94351947707d617e426384c91ac214646cf8ea69c8b20cc3b79261106220bc41582911c4a20e47228e5d22860104826882f033220c4b01876f026e4b2c6bb90191f0a389c6c28cb71b2e4daca3b504d8b4a4132a35d2c31a1e42e450f958d2a064b6c92791c91072))) (q (q (ReplayFast.packedGroup 6 0x20bc950934b257240147c4925d097255d467392b91f5a20dc950934b053a34c409b8393200a55d492995391f363e2492e84b91ee236441fa917b04ce58dc8d08f2f210e47ec3c79480a2f74ae47c492a1269620dc92e829d200a55d41c984b922f54d2e4198837105e20d495c8fad22e609f4698925b10621f64a9c92a1026e4d2c8e7862311aa3e8c88194c12aba36248d8534b9a6220c441a87d925723eb48b992a1237a4d2c894955d23be11cc69251bd906a16443b386cf237a522c6924fad906620bc698883124ba56ec4158fad1016172c3c192a1200a358c9a291809f5b20bc69888312542497495c90051f5a55d4add88329f5b20cc698883124ba12e49509005030656ec7d68e78aaeb04dc41581992ae934c6417925d25724a84698880b026e20cc74e92a1026e497495c8d31101612e48028183277e20d4a98837d26e651840fc80fd05464524933817d2936350a74ec83707263a7493f88350b9618d4b368f7d1e9549fe95c8833254204dc92e8d31101609ec25c83931d3a20d4b36927f26c220ac2e593d327c638c4765906527293e6e92e92a1257240140c18f9b0ad220bc41592830522558407c88331c4e588441895b90c4251147eb9172ab734a8495c900524ba15a44159283105e060cab080f92b72389c2e084b90a82358c7cd8543026e20ccb10905b2aea1e0c9a28831193e56dc2b58f7f0ec6158c3b58fa52cd655348ab8d770522411c72c958523ae099c7ed8e2d2ace385a7ebcfd723ad55d6a98882b2506060cab080f91c4e0a44aba91bf106e494c1c98fe3053a421c6c2949b069655ac03a953b2c6e5592b10d6212475416e418883520b620dc73c953924b6454c88191bd1a6939e641888351cf23e8292ec82f200a4a8492e883320c2584c0c18f89026e551c25281792a4e50d44158f9b072620dc2d28edf0d761704a4c928b090a10a471c525d905e418441a87d92c2620cc95092b9200a060c09b925d1c7e129495795271a064a8409b84a5200a38fc0c18eed106a418441992b91a6245942e5905b106e0e4c999966d1e39340e2c887671f4254e48b98d0324b6440c41b905b29b24f2c2e784731c2a3492881c8350ece16443ec934b22525574881915108e6542a7d0c8350ece1f6431091651f42390c41b8e592696560c8948f1ca0c3584c95092b9200a20bc4188227026e4974830954b19064572830c831026e34c42e584a51c7e20d482d8837072659b483056139066584c9d88da3105d4ec695092b9200a20c49d8882eac2720bc41992b92c264a8480281832b9a3e2409b954724ba38fc0bc914710563e6c0cd93b110621f3c9158d9107ea35149f79173246e1f946938d6c9a8b4ae441a87670d9e164473c948b1a4a45ca6d1c7cf254240140c195cd25723e2409b954724ba38fc9d884a502f2451c4158f9b0336368c8de8d45254212943e792b9200a060c402869d27de5554a43802d0896111c41b91a71b4a0a7467891e91f9e4b1c9d4878f235e570c8114d45a2e635143c184851e324dc4a438f0f28120fec3f995952cd6469a6a2c2772a6220dc91b8d452b860de49538fc92652494291bc2772a6204dc41b8393053a570c91b8fc91f8e409c8d081d521214fbe09b84a52c26201435a93ef290e112c22388371b4a0e4c6a2829d1f9e1e3c7e391a12c6e338c84853b1894a38fc69888050b9639e4a4393b110694a862e088332542553c41a8ffd1b2a32e495c882f237e55d46c288392c26141c7a08837271e20c4a9e90bd0f1e40149408de4a71f4ae465c882f10560a449c79382a54320bc95c8cb910560a448029283107220ccb098ffd1b2a060c7c491bf2aea4a848868eed1b0a4b9409981f5097a073c88588310f9e46e496587e5106e46f4797829f28e2408c8fd878f0292450c20184eb09c932e641c92b91066584c7c48ffd105e32e425c96450ad24e0c418952f21ee1b947fc4cb98b8240144178e3f10721e2465c4ffd8b823ff2b22d54f10724ae4b0985071e82201c25c882f0b92173cb2288cf0b9620dc95c8fe3200a20d4a8a92810b8a060c13d918f271e31ec11290af242a4cfc014927124aa49ec87592e30426082c11f823704864ce481895351b0a44a4a149028ac8b59144184ffd905e20cc41c938310624ae480281832c263ff428388072a9e3d049bd937d1ca220d441b912925964a049a192d9237e55d4843878f19713ff68028e3f10721e2465c52d98dca20c43e790f725b244f47128d3507de411c9e691aea5b31b9425c92d922ae51ca9c1c839257240140c1827b1066584c9c188351ffa4e0c41a8839257220ccb099005100a4e1441b928124824ec428395bf27924e544159283245a4bba7fed173044a08a499f8eed1ffa3d0441b92812a2a4ebc7ff882aa72b141c25c88051b4615a49ca844d1bae599464353b1906e4904a8a92811fc6485413d81832762497425e933f1c224754a9490db00ce05e40a88145257a481c0a690392672044c08891fb204257446c2878f1ee54e0e95c8833200a553c9c193b124ba03e4aab538390724014aa78e3f1cf14ae6417900525724e0c1188233267e089c41888331f1256f40c185c129fd4e0e2e08f892b7a12e495c8789200a060c4199383280e20bc41581372ac2358c07c80fb1ace20c4769883520c61e2465c5063905e12e43c495232596) (ReplayFast.packedGroup 5 0x20dc1c9834f05560cbc83c8f2b19be4c849ba8e2704264952a1cd2a11a62089c41888350b2220dc09b83931dba497441990050462060c119953b105643dc99f82351f363e1c9fd847325aa50e47138f4b1b1200a492a854f269a3bf4201865f1fd53496692826aa77720c42c884b90da61b4479f9439277644f4a418f029a6320cc4178d31106248049a5925d1f121e0c95c8fad09724a84802956129b65384aa28e14a9b740149508d3110624d2c92e94db1d66548c95c8fad22e60e4c7c48f9b2ac204dc6bb92010c4e2354adb912905520a8ca2f854f20221f4ca86945f0ff238743c184b921360a447a18d871c96166ca1c956eaa1b099c2e291d72a1a0664ad5807501120844054550d8f0654343b1945f0ff2387425c8cfb0fa640042148f43246a1abca5795c8a02349747c4934b25423accadb82a325723eb48b9912928be152c3c1901105523e6c6988831200a558470e813724022354a9c84b923fe099c8eb94a3033256ac03a8e5901123d5c83880a90b164b047a68e06a9474ae47d68f89200a4a8469888312696497475995b723fe099c2e28783054644a4a2f854f1f36558470e84b9294633ea7a1d0010f0612e42148f431d764c5491a84871ad2139a67dcd870b3655ba8ffd25d1f124d2c9508eb32b6e0a8c95c8fad2252517c2a787831a6220c4a6d952306c63e6c80295611c3a0e4c09b8d7724022354a9c84b921360a448ff8f8925724d2c92e84b905221e0c67d8ecca3ff361c8ff858b1b123d0c7ab8e5d1cb24d9aadbd2a125723eb48b99005026e56dc13381f51de60664ab495ab00ea022410880a89de7497495c934b1f121e0c7d695b704ce1714698883129b63acc80292a12a460e4c7cd95611c3a04dc6bb8f190972528c6c3859b1de64eecab754a3a54234c4418934b24ba536c759952325723eb480295610852528aadbcd3110624d2c92e94db1d6656dc7c490052542548c1c692b91f5a45cc13f827707220e4c7cd95611c3a04dc6bb92010c4e3c643c184b921360a444448fd101fa45248f84fd19fa2361c2cd8ef3277650e4ab74fd19e321e0c25c8cfb084210a47a18fd128663d842a7853f1a0a3aea900c82f1d664d2c698883125723eb478c925d1f121e0ca9c8f9b09724a8480281372ac2387490094e12a8a51ca900d0011aee20c4a6d8ee11c4a4804a618f3d0fae1f4c84d88ad0d5e41d49b982670b8a54343b19674aac345cc0c1882b052255840cc949701f23f5a70ecf19097243dc1fa8e1d1a4e342ca6cd43922793ace9a592b91f5a45cc13e95391a6220c492e88350d8a3acc3ec94d90ece164492d8d251c2a173c8a8534b9066)) (q (ReplayFast.packedGroup 4 0x4cfc1138831106608d47cd8f8924ba12e495c8183026e54ec0be882b21ee52f43c18f191c3a56cc6c48e271b1a04dc11388310466389c9b29043029e38626c6cd8d1c4a5514aa64e259f1249747cd92a11a62089c41894bd200a08c40c182332a7620ac4198e1d1c4a3c6487b82351dc2411c9e68e591e3e49ec7138d8d29b136260fd87831b12346c92a55b3906220d4ad99140a97b40140c192a11a6208c4119933f026e05f40cd953b105652f4113883110663e6c7c4925d09724ae441b83932b763b74a98829d2c6e4244a16925522fa100c8fd8da909be4aa43c7902304263f6c7e084eb1ee13b7641b92a11a62089c418813707263b7492e8833200a08c40c182332a7620ac87b92b9106a1d9c2c893bb23be44e48948f3f264256829ddc835254234c41138831200a08c40c182332a7620ac92e88332b7620dc09b83931dba43dc99f823525724eec7c393fb08e64b548eb8d2525724a846988227106240141188183046654ec415925d106656ec41b933f1f0e4fec96a91d7285a426c9508d311066089c41a88310b221d9c41b813707263b7492e90050462060c119953b105643dc99f823509724ae440391bd06ce1b3c9ce8cc927ca522c9fd95371b1200a493890f1269a4b8c98d92f6a13704dc0be819b297a3e6c25c909b2872) (ReplayFast.packedGroup 0 0x82d105240141db883907763b52802c82f200a4a8469882310466))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000000a0000040a0001000000000000000084000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000a0000040a0001000000000000000084000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000000a0000040a0001000000000000000084000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 86, 91, 156, 173, 175, 182, 205, 207, 235] 0x8000000a0000040a0001000000000000000084000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
