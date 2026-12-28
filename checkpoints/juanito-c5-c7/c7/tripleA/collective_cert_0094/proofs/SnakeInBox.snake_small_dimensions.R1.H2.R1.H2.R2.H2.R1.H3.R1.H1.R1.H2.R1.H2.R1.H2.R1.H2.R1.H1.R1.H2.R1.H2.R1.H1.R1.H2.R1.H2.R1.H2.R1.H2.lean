import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x19231444885)) (.fork (leaf 0x13a25449885) (leaf 0x2b7))) (.fork (.fork (leaf 0xca15424845) (leaf 0x105e04262)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd95ab354)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13365f27c)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x11e80c)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf216424819) (leaf 0x1388c0)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xeedd63aa)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1546a1540)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb65652c8)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x110e1a268)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xe25bd24e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x142e7e284)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xcf597242)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x128e4a276)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf95eb3d4)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x1706d929e)) (leaf 0xd212414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 11 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 37 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 17 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 46 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 1 6 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 41 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 20 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x119882)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x133836)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x12681c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1408d0)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xc8589310)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12263d272)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xf45e1258)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1626bd296)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xbbd70238)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13683c)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x129822)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x14c69128a)) (leaf 0x1fa3b46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd4da2246)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12de54278)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xfedf625e)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x13a2344280d) (leaf 0x1816fb2a8)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 32 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 3 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 44 5 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 35 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1f23d45c8b5)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x10960b264)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xdbdb024a)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13f84e)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xc458123c)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11f637270)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf15db256)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x15b6af55c)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xb8d6a2d2)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x113e2026a)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xe5dc4250)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1448d8)) (leaf 0x1fa3ec7a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd259d244)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x13c8c8)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xfc5f125c)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x1528f4)) (leaf 0x3205c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 5 6 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 2 4 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 9 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x11a804)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10d613424)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xdfdb836e)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13e6754e8)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xcbd90240)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x125643274)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xf75e725a)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0x18a29446885) (leaf 0x1696cb29a)) (leaf 0x3205404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x11d88a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1378be)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x12a824)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x150e9a28c)) (leaf 0x1fe3ec7787f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x124898)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1306594b0)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x102dfe260)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x188f0a612)) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 40 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 7 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 66 [70, 82, 98] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 45 7 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 36 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2744c895) (leaf 0x2bf))) (.fork (.fork (leaf 0xca13422805) (leaf 0x132834)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x12589a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x13466127c)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xc2d7e23c)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11e635270)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf05d9256)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x1576a754c)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xb7567236)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1358ba)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe45c124e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x145683286)) (leaf 0x10f1fb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xd0d9a244)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x129e4c276)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xfadee3da)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x19226444887) (leaf 0x151872)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 37 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 2 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 34 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 21 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xb1d5c2b6)) (leaf 0x13225c44819)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x10c611420)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xdedb636a)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13b66f280)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xc9d8c240)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13a8c4)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xf5de4258)) (leaf 0x1d2364648c5)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x165ec4298)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xbcd722e2)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x117e2826c)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xe9dcc252)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1468dc)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xd5da4246)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x12f65727a)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x130830)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x11718d) (leaf 0x184f022aa)) (leaf 0xfe1dc1f837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 0 4 (by decide))⟩,(up h 76 [75, 68, 12] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 26 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 13 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 6 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 51 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 3 5 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 36 3 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(bitC h 5 1 5 (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1f23a46c8c9)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x10a60d264)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xdcdb224a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13766727e)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc6585308)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x139842)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12c8a8)) (leaf 0x1181c5)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x15eeb6294)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x11c808)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x114e2226a)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xe75c7250)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x149e8c288)) (leaf 0x1fa3ec6e87d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x123816)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x12ce52278)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x12f82e)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x13a24446885) (leaf 0x1538f6)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 6 3 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 19 1 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 43 7 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 35 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xb45612c0)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x134838)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xe0dba372)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1428d4)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xcd593242)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13b846)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x16ced229c)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xbfd7823a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11b62f26e)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xecdd23a2)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x15369f28e)) (leaf 0x1fe3bc5f87f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xd85a9350)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13165b4b4)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1318b2)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x158880)) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 1 2 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 4 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 30 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 17 3 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 46 5 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 11 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 36 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x19a31446885)) (.fork (leaf 0x16a25449885) (leaf 0x2bb))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x106e06262)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd9dac356)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x133e6027c)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xc1d7c23c)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x11de34270)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12b8a6)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x156ea654a)) (leaf 0x4007f8fa1ec3b86f0be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x11b806)) (leaf 0x17626c4988b)) (.fork (.fork (leaf 0xa213424811) (leaf 0x111e1c268)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1438d6)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x122894)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x12964b276)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xfa5ed25c)) (leaf 0x1be33c6388f)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x1736df2a0)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 11 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 37 5 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 5 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 47 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [73, 69, 93] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 34 5 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 21 2 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xb0d5a2b2)) (leaf 0x13225c4a819)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x10be10266)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xde5b524c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13a66d280)) (leaf 0x1f23dc74879)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x120890)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x12363f272)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xf4de23c2)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14c8e8)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xbc571238)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x116e2626c)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xe8dca252)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x14d69328a)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xd55a3246)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x13d84a)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xffdf825e)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x15587a)) (leaf 0x15a2ac1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(prev h 0 2 (by decide))⟩,(up h 76 [75, 74, 12] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 26 2 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 13 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 39 4 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 32 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 19 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 3 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 16 2 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 44 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1c2364688c9)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x109e0c264)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xdc5b124a)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13666527e)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xc4d82302)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11fe38270)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xf1ddc3b6)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x14a8e4)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0xb9d6c2d6)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11462126a)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xe65c5250)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x148e8a288)) (leaf 0x1fa3ec768dd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xd2d9e244)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x12c651278)) (leaf 0x1fa3b46686d))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xfcdf225c)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x13a23445885) (leaf 0x17aeee2a4)) (leaf 0x420740c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 38 3 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 31 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(prev h 2 6 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 43 5 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 9 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 70 [69, 66, 78] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xb3d60234)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10de14426)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xe05b9370)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13f6774ec)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x121892)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x126645274)) (leaf 0x1e23a464869))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x14e8ec)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xbed7623a)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11a62d26e)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xec5d1254)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1478de)) (leaf 0x1fe3ec5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd7da8248)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x130e5a4b2)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x103e00260)) (leaf 0x1b235c698c7)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x1578fe)) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 1 1 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 40 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 4 2 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 30 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 17 2 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 36 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1e23b4588ad)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x108e0a264)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xdb5af24a)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x134e6227c)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xc3d8023c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11ee36270)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf0dda256)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x157ea854e)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xb8569236)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11361f26a)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1288a0)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x146685286)) (leaf 0x1121fb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd1d9c244)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x12a64d498)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xfbdf025c)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x13222442809) (leaf 0x1776e72a2)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 37 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 5 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 60 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 34 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xb2d5e2ba)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x10ce12422)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xdf5b736c)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13be704de)) (leaf 0x1f23d45c879)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0xcad8e240)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x124e42274)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12d8aa)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x14621441803) (leaf 0x14d8ea)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xbdd742e6)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x118e2a26c)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xeadce252)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x14fe9828c)) (leaf 0x1fe3ec778df)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd65a5246)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x12fe584ae)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x101dfc260)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x15687c)) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 7 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 45 5 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 10 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 36 4 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1c237c6e8db)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10ae0e264)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xdd5b324a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x13866927e)) (leaf 0x1111f7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xc758730c)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12163b272)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf3de0258)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x14b8e6)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xbad6e238)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11562326a)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1458da)) (leaf 0x1fa3d47687d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd3da0246)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x12d653278)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xfddf425e)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x17e6f52a6)) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 38 7 (by decide))⟩,(bitC h 58 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 3 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 10 2 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 35 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 22 2 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xb55632c4)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x10fe18268)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x12789e)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x141e7c284)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xce595242)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x128649276)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x14f8ee)) (leaf 0xb21240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xc0d7a2f2)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xc216424819) (leaf 0x11c63126e)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xeddd4254)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x153ea053e)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xd8daa352)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13e8cc)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x105603262)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x2c84d09612824c41012) (leaf 0x2b3)) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 1 4 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 41 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 8 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 34 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 30 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 17 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 46 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 11 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(start h 1 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x13a25446885)) (.fork (leaf 0x16a2744a893) (leaf 0x2b9))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x106605262)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xd9dac248)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13365f4bc)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x11e88c)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x11d633270)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x12b826)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x148860)) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xb6d662ca)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11161b268)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x143856)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x122814)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x128e4a492)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x18e23c43883) (leaf 0x150870)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 37 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 31 2 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 1 7 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 34 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xb0559232)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1338b6)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x12689c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x139e6c280)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x120810)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x122e3e272)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xf4de2258)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14c868)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xbbd702de)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11662526c)) (leaf 0x1c237c6e861))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1298a2)) (leaf 0x1101bf)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x14ce9228a)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xd4da2342)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12de544a6)) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xff5f725e)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x181efc2a8)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 0 1 (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 39 3 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 32 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 29 2 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 44 6 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(prev h 10 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 35 7 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1a2334648c5)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10960b414)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xdbdb035e)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x13f8ce)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xc4581300)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11f63746c)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xf15db3b4)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x14a864)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0xb956b2d4)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x113e2043e)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xe5dc4386)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x148689288)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd259d338)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x12be50278)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xfc5f13e0)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x17a6ed2a4)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 31 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(prev h 2 5 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 43 4 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 35 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11a884)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10de14266)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xe05b924c)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13ee764ea)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x121812)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x125e44274)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf75e73cc)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x14e86c)) (leaf 0x5209404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbe57523a)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x119e2c26e)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12a8a4)) (leaf 0x1822e4588a1)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x14785e)) (leaf 0x1fe3ec6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd75a7248)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x130e5a27a)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1035ff260)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x15787e)) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 4 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 30 2 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 11 2 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 36 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1722d44c895)) (.fork (leaf 0x16a2644a885) (leaf 0x63e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x108609264)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xdadae24a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1346614c0)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc357f2fc)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11e635468)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf05d93b0)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x157ea8290)) (leaf 0x54028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb7d68236)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x112e1e26a)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x128820)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x145e84286)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xd159b244)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x129e4c496)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfb5ef25c)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x19226444885) (leaf 0x176ee62a2)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(finish h)⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 12 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 5 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 31 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 18 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 28 2 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 42 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 34 6 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xb255d2b8)) (leaf 0x1b22644b819)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x10ce12266)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xdf5b724c)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13be70280)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xca58d240)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x124641274)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x12d82a)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x12621441803) (leaf 0x14d86a)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xbd5732e4)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x11862926c)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xea5cd252)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14f69728c)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xd5da4346)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x12fe5827a)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1015fb260)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x1857032aa)) (leaf 0xa213424845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 0 5 (by decide))⟩,(up h 76 [75, 108, 12] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 33 2 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 3 6 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 4 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 36 4 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 23 2 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1c2374688cd)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x10a60d418)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x137e6827e)) (leaf 0x3ec3f87c0f71e43986b076)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc6d8630a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x120e3a272)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xf35df258)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x14b866)) (leaf 0x78070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x11c888)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xea15429845) (leaf 0x114e22442)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe75c738c)) (leaf 0x1fe3045f83f)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x14585a)) (leaf 0x1fa3d4768dd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x123896)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x12ce524a2)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12f8ae)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x17def42a6)) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 38 6 (by decide))⟩,(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 6 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 32 2 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 19 2 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 35 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xb4d622c2)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10f617268)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12781e)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x14167b284)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xcdd94242)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x13b8c6)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf85e93d0)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x14f86e)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xc057923a)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11be3026e)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xed5d3254)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x153ea028e)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xd8daa248)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13e84c)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x104e02262)) (leaf 0x1be35c698c7)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x18ff182b0)) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 1 3 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 41 4 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 20 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 4 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 30 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 17 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 46 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x16a2944a885)) (.fork (leaf 0x13a2644a885) (leaf 0x2bd))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x107607262)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x12581a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x133e604be)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc257d23c)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x11de34466)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xefdd8256)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x1576a7290)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x11b886)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x13583a)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x144e82286)) (leaf 0x3f43f87d8f21d43685d07a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd0599244)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x12964b494)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xfadee25c)) (leaf 0x1de33c6388f)) (.fork (.fork (leaf 0x19222443885) (leaf 0x173ee02a0)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 37 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 5 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 31 3 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 18 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 42 4 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 9 2 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 34 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨⟨(up h 68 [67, 66, 100] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xb155b2b4)) (leaf 0x1422644b819)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10c611266)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xdedb624c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13ae6e280)) (leaf 0x1f23dc6c879)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xc958b240)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13a844)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xf55e3258)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1656c3298)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xbc5712e0)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x11762726c)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe95cb252)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x14685c)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd55a3344)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13d8ca)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1005f925e)) (leaf 0x1b2354698c5)) (.fork (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1558fa)) (leaf 0x7e0ec1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 0 3 (by decide))⟩,(up h 76 [75, 80, 12] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 39 5 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 7 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 51 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 10 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 22 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1e23a4688c9)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x109e0c416)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xdc5b1360)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x136e6627e)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xc5d84306)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11fe3846e)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xf25dd3b8)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x15e6b5294)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0xba56d2d8)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xb215429815) (leaf 0x114621440)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xe6dc6250)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14968b288)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd2d9e33a)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x12c6514a0)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xfcdf23e2)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x19a23445885) (leaf 0x153876)) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 38 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 6 2 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 31 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 18 7 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(prev h 2 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 43 6 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(prev h 35 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xb4561234)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10e615428)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xe0dba24c)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x142854)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xccd92242)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x126e46274)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf7de83ce)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x16c6d129c)) (leaf 0x5a09406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xbf57723a)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xb215424819) (leaf 0x11ae2e26e)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xecdd2254)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x152e9e28e)) (leaf 0x1fe3bc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xd85a9248)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13165b27a)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x131832)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x18c7112ae)) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 8 2 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 33 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 20 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 30 4 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 46 4 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 36 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1722dc5a8b3)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x108e0a412)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xdb5af35c)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xd219424829) (leaf 0x134e624c2)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc3d802fe)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11ee3646a)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf0dda3b2)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x15aeae55a)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0xb85692d0)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x11361f43c)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xe55c3250)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x144858)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd1d9c336)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13c848)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xfbdf03de)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x19222442809) (leaf 0x152874)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 12 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 37 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 31 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 18 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(prev h 2 3 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 28 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 68 [66, 100, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xb355f2bc)) (leaf 0x1422644a819)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10d613266)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xdfdb824c)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13de744e6)) (leaf 0x1f23645c879)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xcb58f240)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x124e42482)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xf6de625a)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x14a23444885) (leaf 0x168eca29a)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x11d80a)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13783e)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xeb5cf252)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x15069928c)) (leaf 0x1fe3ec778bf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd65a5348)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13065927a)) (leaf 0x1e23b4688b1))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1025fd260)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x188f0a2ac)) (leaf 0xf21a42c849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(prev h 0 7 (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 40 4 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 33 3 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 20 2 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 66 [68, 70, 82] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 16 7 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 45 6 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 36 5 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x119802)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x10ae0e41a)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xdd5b3364)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x140850)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xc7d8830e)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x121e3c272)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xf3de03be)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x161ebc296)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xbb56f238)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x115623444)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x14be9028a)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd45a1246)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x12d6534a4)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xfe5f525e)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x1548f8)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 39 0 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 32 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 19 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 3 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 44 4 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 35 6 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xb5d642c6)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x110619268)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xe1dbc24e)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x14267d284)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xced96242)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x128649490)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xf8dea3d2)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x16fed829e)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xc157b2f4)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x138840)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xee5d5254)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1546a128e)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xd95ab248)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x132e5e27c)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x105603404)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x2b5)) (leaf 0xf21d434865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 1 5 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 14 2 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 41 6 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 34 3 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 17 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 46 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 37 3 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(start h 2 (by decide))⟩,(cycle h [50, 52, 58, 60] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25344a587dd11e136464a6894b12421f844914d8f9afa36046098d7b129a252c48c891b120e242447d88e71b0e222444d88ab1176232c46188c5019e112c3c44d879212241c4a6894b1102220c068844d0f11362e6a98d8b1291354e49d8d531279362e6c58d851b1224dc49c89211246361c46688eb181e24646c6c9070fbe2422607cc0f11fd361e491892111861f644624d899b0a36244694d859b0a35ec45e4d859b0a304c4564d859b02361444e4d8b9afa362a6c0cd7d1b02222a6becd7d1a9e21da6becd7d1b0635e4430886310b2216c425883710621ed44194d8b9b1636046c28d891af6304c48f8c0f11fe247448489071116227445688bd11a623ac46688cf1186231445d88ab11362224440888301a611443c44c0f9b1235f46a78d811b0a304c6bd8ca1181e35fc468886111d221dc480888b11ca227446688ad117936266c48d7b117d36266c48c13115d36266c28d89113d36166c08d85111d36066c08d4f10f136066be8d8110cd35f66c18d7d1099360e4228d4d108d35fe6bf88f09b17362c6bd8c131b1236146a78d81120624144788ca111d2303c46888bf115e227c447887910ca35fe42c87bf10b5303e47888c30fae2312650c8f111b21f6c46d4d8b9b1636146c48d7b1826353c6be88ed11de236446d8ca110f2223c44f88af117e234446988c3117a22b444e888b10ee303c426886101322162607c845181e211a650cd811afa2194433885b109a32844234d8b9b1635ec6098d891b0a353c6c08d7d1af2235446b88c3117e22bc44f888d111e220443c886510ce21644278013106220da6c2cd4f1b0a21ea6a7c86f1a9e21c26c5cd7b1b1623026bdc8b31ab222d26c5cc131b1622c2609c8a31aa222926c5cd891b1622826c4cd891b0a2244449888110f621bc60988709b17362c6c488949b17362c6bd887e9b17362c6bf886c9b17362c6c188569b17362c6c388429b173024603882e9b1335ec6c2887c9af735fc6bd886a9aff360c6bf88549b07361c6c188409b0f301c602882c9b0b35ec6c088689af735fc6bd88529aff360c6bf883e9b073014601882a9b0335ec6be88509af735fc6bd883c9aff300c60088289afb35ec6bc883a9af730045ff88269af32ffc5fe88249aeb35d45e64d77979635d63ce8bc89ad335a45524d739ad22a8a6b8cd69154135be6b48a9e9adb35a454e4d6b953635a63c98a989acf00243fe800a9acb00243fd800a9ac700243fc800a9ac300143fb80069abf00143fa80069abb00143f980069ab700243f1800a9ab300143e980069aaf00043e780029aab00043e680029aa700043e580029aa300043e480029a9f00043e180029a9b00043dd80029a971e7c3ca87ac9a931e743c987aa9a8f1e543cf87a89a8b1e4c3ce87a69a871afc0054d418d7a002a69fc6bb001534f635c800a9a771adc0054d398d4a002a69bc6a3001534d6350800a9a671a7c0054d318d3a002a697c69b001534b634c800a9a571a5c0054d298d26002a693c69100153496347800a9a471a340054d218d16002a68fc68900153476343800a9a37002c34280089a33002c34180089a2f002c34080089a2b002c33f80089a2718bc0034d118c5a001a687c62b000d343631480069a17189c0034d098c4a001a683c623000d341631080069a0718140034d018c06001a67fc601000d33f62ff800699f717f40034cf98bf6001a67bc5f9000d33d62fb800699e717d40034cf18be6001a677c5ef000d33b62f6800699d717ac0034ce98bd2001a673c5e7000d33962f2800699c7001c2f1800499c3001c2f0800499bf001c2ef800499bb001c2ee800499b7001c2ed800499b317240014cd78b8e000a66ac5c50005334e260800299a312fc0014ccf8912002a666c4870015332e242800a9993120c0054cc78902002a662c46b0005330e23480029983119c0014cbf88ca000a65ec3fb000d32ee1fc800699730fdc0034cb787ea001a65ac3f3000d32ce1f8800699630fbc0034caf87da001a656c3eb000d32ae1e9800299530f440014ca7878a000a652c3c30005328e1e0800299430efc0014c9f864a002264ec3230011326e190800899330c7c0044c97863a002264ac31b0011324e18c800899230c5c0044c8f862a0022646c3030011322e180800899130bfc0044c8785fa0022642c2fb0011320e17c800899030bdc0044c7f85ea002263ec2f1001131ee177800898f30bb40044c7780120bac0054c7580120ba40054c7380120b9c0054c7180120b940054c6f80120b8c0054c6d80120b840054c6b85260012634c2910009319e147800498cb0a340024c6385160012630c2890009317e132800498bb098c0024c5b84c2001262cc25f0009315e12d800498ab09640024c5384ae0012628c2550009313e1298004989b00141288006989700141278006989300141268006988f08fc0004c45847a0002621c10f001131060868008987f042c0044c3d8212002261dc107001130e60828008986f040c0044c3582020022619c0ff001130c60728000985f038c0004c2d80ca0012615c063000930a60308004984f017c0024c2580ba0012611c05b0009308602b8000983f000402a8002983b00040298002983700040288002983300040278002982f00ec0004c1580720002609c0370001304601a8000981f008c0004c0d8042) (q (ReplayFast.packedGroup 6 0x3512774c48f09a2142a773c1d903a6076c3d0878f0e6e1e02772c7a10e6e15343c04ee385020a1c3cb85d70b5d3b8610887969dbf1e2422e880908c13b760ea81f89db71b6c36b8d4a9db319c4339863f0cae351a76bc1b50f193b560ea81f49da71e247458d4708721172768c7911d9f13142bd4ecd9b3201e42844ecb8f0e0f7c2c483b29d931b7c36c8d4a9d8f1e340f58eb89d8b04843c54ebd82363af2761c1e103aa3a34760c4c90f1d3afe0a6878a9d7b04740908787081e140275dc2850f2d3ae60d9878c9d6f1e1c3dc8eb580321e1a759c7890c8611dc22b4ea79d4e2d22758cea7168d3a967528b9e9d5f3a9c5a54ead9d4e2d32755cea517413aa63c48635087e116a753cb431abe2d12752cb9b1aca2e72751ce8b1a8e13342844e4f894e393a750c1d90f1a07640ea81e10f1e132428d4e6d9cda2d8274fce6d16bd3a767368b629d3739b45b24e9996e60b345ba4e978a9615342a7878d0f420d4c0d94cef8f12115c22d8cef195e351a74ac7891d16351c21c84589d2711ec23980b69d23358c1794e8f8a9a1602746c5450f1d3a2e20184151a8d3a260dd878c9d0f35741a0825c9d0b08643cb4e83829e1e2a740c441019a1e3a73fc79108e215ea73ec79108ee15ea73dc2170f2d39e62e786709cef08543cb4e7584ee09ac6a24e738a961602738c163065a05d2737c6330c7a351a736cb5b1ac22d72700c4ad1c0139ae0ec81f89cd31e4407d81ee9ccf323c64d817a9ccb324464e817a9cc70e7464b83a09cc3060c0ce4e5f86261e2a72ec78700f2049400a4e5b8242066c2804e598cb2351a72bc6390c92351a72ac78b022a04bc6d44cd999b21e92729cd03083633f43c681d91ca31dfc3d04e4f894a352a726c4c90a0d392e6cc840b0812392606b8e3780861e1a714c1d503a6075c7138e291c6d391e6438d489c8b0f7c2dc4e438c2618346a34e3b855a0aa43b14e298f421bfc3c6870d0f361abc39886150c1238a43cb8e3b093233ae3c58e41862238fa71dc78d099a38ec28d4e3f8062052a71bce2703ae074c0ea8e370f1538a63d086111c5138de3d086ff0f1a1c3471b8e3f0e6a39046a58ceb0d5a0c4439886150f2d33ae71b87a11c7e1cd47208d4b0f1a33ac2668e431c8938d6379879a9c8b1e8437f878d0e1a351c72287311a5634bc71a877a9c8b1e843c68cf719e2145c69a877a9c871e343d08e3f0e6a38dc7208d4b0dfe1c3430887310d521e6a675c7a10dfe1e34386851d0a3634d42518d2f0ef605443988cfd024238ec6a38ceb0a1539063d086ff0f1a1c342658e2f0a3a146c6638e3b1c8205440a687b30f0e142c20b8d4719ee00c439887970d661e6a720c31306221cc43cb8cf70c26351a71fce370f421bfc3c6870d0efe1e0471e8d4b099638bc28e851b198e33f471d8e3f06260c4439886150f2d38fe0a8814d0f661e1c28584170ca6351a71ec6db0f3538ee656850a9c7332b46a34e378f421e3438687330f021b5c3cd4e358f1a147428b84cd1c6733f46a34e318ca6351a717c78d0996127c28e4e2d9b3204840cc85009c57107428d4e299a8e194c39a877e9c4f14b4292879103a61e32712c3bb0f0d388e32986350ced38863cd86b50bae1bc270fc2af05521e241f287989c3b1bfc3b44e1b804e01e40574e1986860d2c3b44e1784fe0a1c3394e158dc21e6a709c12b02e538461bc87450f41383e0bd8e0d82ba058c6a44e0b82820c1c0a84e098f1e1cf422485449c0f1e24323864101b6381602587989c070e8c3d04e01895e057c6a58d651a9137fe13882671a8937f61d087a09bf70c4c1b44df98bae368413487969bef1e44078857a9beb03cc07a8df38af61e426f8cbfb1815355e6ab8b1c9bdf355c58d4ded9aae2c626f5cd57162d37a66ab8b14981f303c4f34de7981e27926f2cc0f13c5378e60789e09bc3303c4ef4ddf981e27726c5cd8b1301361e6c3896c9bbb361c4b54ddb9b0e25a26eccd8712cd375e6c389649aa7354c4a34dd59aa625126e9cd53128537466a989409b9f354c49f4d899b1224d26e6cd89126536166c289169b97361448a4d819b02238a6e4cd8111c1366e6cd88c89b8f366c4634d7b9af622e26e2cd7b116d304e60988a89b87304c4534d7d9afa22626cacd95110d37066ca88849a9f353c43a4dbf9a9e21ca6c1cd83109536f66c188489af335e441c4dbb9af220da6dccbfd104536de3cf87469b6b1e7c38d4ced99da18c46a34db38ce219cc676881d1a8d36c62c087909b5f007c3c34dad899213546d5c1b90f1936a60a9878a9b4f023c039826d016936963ca87870f32082c2cb4da38f2e07f412182109b431e5c2e985d90f3207f41084d9f8c8a1d8a6cec7370ec9365e36686cf023605ca6abcb111aae2c4a607c9d91aaa276a6c4cd85123636246074d859b0236146cb4d899b0a36244754d819b3636044654d859b0236144674d9b918623146ccc0770f12104c03e87869b2f239c47d88fd194223826c0cd811af622ea6c0cd81182622aa6c0cd7d1b02226a6becd951afa22226cac8811106363e026878907c201243c34d8b9b0e362c4b74d8792c2356c4b14d8b9b1636246c2895d1296364c6c388ff11d223ac46c88cd012e230a6c3cd531b1635f46c08c131b0a35ec4ae8d9312be251c6c889331232361c444889b1b1e22ac45d88ce9b27) (ReplayFast.packedGroup 6 0x42062dc8798a0ff175c37d4e119e2e38443c7507d8dfe1d8a83dc6c91db541e6043808f1a8941de6ae85f0a0eb074c0ec878f0e6e1e82839c35306d93cc61aa8f309aab35540c0507189923c2a6c1cd8310bd41be4f489eaa0db27a44f6506b93d227ba834ca391479419e51c8a3ea0cb28e451d506394c22992830ca6114cd417e5308a629fc33f8453a505d9fc229da82dcfe114e53f7e7ef8b3ca0b33f7c59d4fdd9fba2db282bcfdd16d53f6e7ed8b969fb33f645d34fd79fae2eba7e8cfd117a53ee67dc8bda9fa73f4c5f4505593d227c2829c9e913e5414651c8a40a09f28e4521504d94722912825ca6114d141265308a6aa08f298453650459fc229e2821cfe114f541067ef8b3ea07f3f7c5a0503d9fba2dba81dcfdd16e140e67ed8b98a06f3f645d450359fae2ec2819c9e913e940c67f08a7ca05f3f4c5f54d879b0e25fa816cfd117a940ae7dc8bdc9b17362c4cb5029860e04ec0a8502798be316405a502586760cf46a450239b1e012c02187990f0e162432085b8a0431b3c3658e0502e5407e01880330b594076025833302e5406e3c7808f035240667ad81caa02f1e2c05b81a102a5405630c88191cbe0d9a809c79b0d9a131437850119b32103c057900f804e1e1a806c497091e352a805c49709263d9c3c3500980e202ba803c6f10f3540162838cb30a01400e29681eea003363c7fd8f230c763fda7ffcffb1b2d3ff631d8f769fe319347f84ffb9b1e012c22b4ff980fe35127fbccbb1a8d3fd633a8ff388ae116c6878e8a9fe31b2c3b54fef8d961e627f6c43f1d193fae32986749fd335046a54fe78f420ddc3c74fe58c1639ba65bccb5196e3a327f1c4c90a11373621c843f1a8d36261db87869b77076c2af878c9af30c441b34ca18436088c3d14d9386ea0e826a9c5091022140a6a7c47708f607ba6cac0c71a8936467b087a09aff35fc47b4d8b9b16361e6c38d911b02366c6bd8c131afa36546a78d8310be21646a989591296372404d88d89b2336446c28d5312b2364c47b4d919aa6256c6ea89591b2224ba6bfcd7f1942372447c4d7f9afe360c42f8d4f1b2a35f46098d7b1b36328446f4d839b0635e46dc8821103e36ec41887af1065354e6a98d891b9624244838dcd12421f7c4914fe19fc21e3c7f1879114e2075c5374fe19fc21e84538855d14dd3f8e5388f4f14dd3f865388f4d14dd3f7e59b8d5d16713f767ee87990c822da27eecfdd0f122da415d8b669fbb2da43278b669fb72e4c6b18b949fb32e9472f8ba29faf2eac6b38bac9fa72f945f38fd31fab1cfc3c74fd397ce3c5c5f24fd1979e1c145e84fb997ae2f647dc8f319e621e827e7c2af05621d927d0c04b1f413f3609f81370f453f2e553858b15513f2655c8abb0b4e16743d24fc7811602343d14fc580d201ec7b04fc39eae3afa7e0c51b0f193efe3c7844709a63a327d9c78f0a963eca7aac0271e0a31747aa4fbd8f320f7c2c485be9f77133c0c8878c9f732f5c1aa8bd89f6f2fd45fb4fb586a60dba7d9c4c91d193ec632687649f5f13247ac4fad84fe0da27d5c35706d53ea638283930ed13e9e0e6878e9f4b30b46a24f8d80e63e327d1c131025a1e8a7d0c33302ed3e7e28285071b32201c7244f9d826605046a44f0784923c1a7cdc32f1a913e666ac8d469f2f174437c4f9582fa1f1c0bd4f679ece05ea7bec04b1ef93e0e72f8f829f271e642de88130b753e4614d82a71a893e3e13e8f8d806202ba7c5c3b30f0d3e263d08f311f013e1e6a78d949f0b09fc1b64f838dee1e6a7bac78900863dd27c0c7810f413dfe553859315513df63cc8d8f008616fc7bdc5890f0d3c96792879a9ee33dc47b64f798f123bb406d80831eb53dde20c841b1a8d3dd60408eec9ee71e0c3d04f718f3220142e04f6f8dea1e6a7b6c5bd0f313d2e3be87a09e9f3d3c7a54f6b8bae19c27b4c799046a1ee411d4f678f6e05da7b2c54d0aaa1e3c0c1878c9ec713140fa4f6185820b146a24f5f9eaa023c0584f5d8b96196c33a4f5b8176030c6a24f598f1a152c290851c9eaf04ec0978d489eab3c1405787d11e313d4e290827f0f1a0d4c1b44f51830606442844f4f83d2153c3c74f4d83c207ac3c88f4b8aae1e327a4c04b01ad3d1e0438069016d3d163c881d903e13d0e36687629d0303247408d449e8319d467886709e7f156c2aa878d025e06347444f3d826a04e43d14f3b8a9a15fa79cc40509a6140a79bc78901b21f5406d4f358f0e0ef440083b49e67009c03480b29e630d6c38c878c9e5f1be440686f29e5b1e2402280d89e571e340c881b89e531b0c6a54f2784621e6273dc787003639ec61e8c8d1a913c9637b88170de9381e3228e069e4711843c44f21811e021c6a2834104f20db278fcd8f0086011c75987989e3b3b043c64f1b80d23c6603d8d449e2f1ce41c287a09e2b0d041b34f138d821da2788c2330f313c3e3d0854d0e821e02786c0df0f113c2e3c68f0309aa06443c74f099db63b247014f078baa1e62782c0b10f6202d2781c1b70f193c061b687ff06d1309e3c68c27184606da77fc1cb0f1d3bf608e81729df713143c5811d02e53be615e82af057219c42e987989def13142c14ef58f16009c0a58da9061a0c1c61c8d489de7183c3038d469de31e2422e880308b53bbe0b9817d187232546a44eed81ae1e22775c07500ce))) (q (q (ReplayFast.packedGroup 6 0x2af26e1cdc3158535be5568ac29d373a6c6b7505ba0b635ba6b5d05b1ad5419e5069066a0cb2834832506fa0de27f281dc99d136137666ec89b6a07b26744db4ead92ee26226ebc977131d3e1e7c38dd69b9f373c6eb5031a062370e6e18ead1d373a6c81e903b1d4a40dc7ebcfd71bb3376481a4f9f9f3e1e226eccdd91fa13fd67a08ff49bb337648168f879afe3e1a6c1cd831af937266c18dc89b03360c6c04c139b06304a818cd832061370e6c18dc29d5b360c7564e9b9b063a6a81ecd83207940ee6c1903a9d4b360c75250379b0640da7ebcd831fad40d66c190349fa3360c7e84dd99b063762816cd8320593e1e6c18f869aff360c6bf4dbf8aca16626e0c71f0e3936163a587489b0336046c24c139b0224426e4cdc9182535f66be890c982735f44894d7f9afa35fa817d02f17e141ae8178bee9aeb2f046ba5039a0722ee2819d033177140fe81f906aa0bf417c8354dc5a07e2dfa6bdd05f16fd355e57c8d569fc32be47f04dc795ee3f826cdcacd15c1411e5668ae29ad335a455b4eb19d622ada826d04d208d3a7e8268e9e9f73281c50e4dd5940e287a607c9c1181d3aae4e08eaa9b17362c4d44dcb9b9637526c2cd851f7135f66be88f49bbf2fcc5fb4dbd906236f2836c8331b7940ae418902aa0a720cc8154fdb9fb62eda820d04120a541ae8208b80a0ab41045bd4fdf9fbe2de2829cfdf16f9416682c8b769afb35f446f4d819afa3602817cbe3205d3f4e5f08fd29aeb2f1c6ba4d77978a35da81ccb8d207140ce5c59038a07f2cb481f505f965640fa6abcb0f1aad3f865868d569bdf2c2c6f7505d961237ba6f6cb071bd941165828dec9bd72c0c6f55043960237aa6f4caff1bd140c68188abe9b87370c55750319b862aaa6b4ca971ad13ac654a8d689ae72a4c6b94ea7952235ca6b8ca8f1ae13abe5468d709adf2a2c6b74d6d951235ba756cead1ad935ae5428d6c9b87370c6b54ead9b862a1a823ca5f208d3a7e52e9046a093296c8244e6d94b24122825ca5720953a7652a904aa0c3294c830506394a2418274dce9b20c5416e52690629b87370c82d4e9b9b86293a826ca372099413e51a904ea0af28cc8275051946241427eeca2f20a1419e5169066a0d328ac833503da07a41a2832ca2720d1370e6e19064a07b28a46e1cdc3141540ee5078dc39b8627ea752cdc313fd303e4ea8c0e9d57275c6074de793a6379a7ecc9d11bcd37964e78de49bc327346f24de39396378a81bd0371bc141be4e38de09b87370c83750379392370e6e189ae9faf26cc6e1cdc3133540d64cf8dc39b86261a7e8c98b1b87370c4ba4dd99b8625e26eec9571bb9376e4aa8ddaa05b40b46ec4dd792a237626e1cdc31bad40b66e189529bab24c46ea4fb9925e37526e9c92d1ba537464958dd29f0f3e1c6e84dcf924e37426e1cdc31b9d3e1e4948dc39b86242a6bfcdc3121d36066c08d7e9b9337246bf4dc391e6370c46e4d839b063e1a6f8cbf91be136f640f8dbca05720846de4d759aea40aa6bbcd771f7135d66ba902c9aef35dc7e85039a07240d27edcfdb1fad40e681c90369fb73f6c7ec5039a0723aaa7edcfdb1d4940e65c890389fb72e3c7ed503fa07e40ea820d04120793f7e7ef8fdca0b3416482b503fa07e3a6a820d0411d393f7e7ef8e6ca0b3416474f503fa07e2d62820d04116ad3f7e7ef8b54a0b341645a9503fa07e3ab2820d0411d5d3f7e7ef8ea6a0b34164758503f966a40fa820cb3320813f7e5988fdea0b32cbc82c4d6b950635aa823d047206141268249042a097412c8225061a0c24172831d0631fc1416e82d8a4b20bd41965129064981f303c8194de79bce414a6f2cde520a9378e6f1906a9bc33784836506fa0de27146ef4dd7929e375a6e7c9251b9d35f66be8d9a9b87370c6e34d7d9afa35ea6e1cdc31b8935f66be8c129b87370c44b8dc110ba36fa6decdbd1b7220d27eacf171fa9442630c8796a003012c8004ff59fea1e2280dc1a120353d4e2968f529db3388c76c5029a0521e2a808c409202140863669020a20f3cec3c8510583de1e4276aced50f2139ce7398790a207363c1f34e0b9c161e2a6d0c5d71b413cbe797879a9d6f3adc6d74e639cc61e82880cd61052943fe6b38326a1fb073c3c750fb83921e3a87ccd5b022143de1ce87a0a1eb15243c750f38afe1e42878c6f90f3543be2be8790a1db15043c750eb8a861e3a874c2370f31439e1098796a1cb1dec3d050e388ba1e22870c0170f0d437e0a8878aa1bb052c3c550db8a2e1e3286cc5470f1d435e28f878ca1ab14743c650d38a321e32868c4590f11433e6ad848aa19b35641fe50cb9aca1a9a864c39f0f41431e0e3878ea18b0e943d050c38b7e1e62860c5b50f2d42fe6b186949b6b3cc46da4d519aa2016285ec1f10f2142ee0fb8790a17307d43c850b783de1e4285ac1f30f2142ce22d8788a163115c3c450af88be1e22856c3bd0f0d42ae1dc8786a153036c3c450a781ba1e22852c2350f3135766ae825ca14708ec3cc50a184721e6284fc0d90f11427600e8786a13700543c350998b661e5a84bc5af0f2d42562d88796a12716b43cb50918f121914847c47708b938060b48e00a11b062426d878ca11719146a78670a11304940b94c7b82ee05cc0b1815d18f63522843c7650eda19ea842c79108ee15fa841c6dd0f49) (ReplayFast.packedGroup 6 0x422c3cd85d70d8a1b3c3609177230219c47a08ff5231e0484089811d023e0a1c3078d8f08a2343c66187871da6351c0bb878f1976058c0b285031a921c146b283071f560dac6a5878d069e322c86787a11d7e126c24e8f5d006642b2845c791216e48fc903878b01fa03ec3c4864524761e6c2eb8d972116363c91b51ef824247dc75e4dbb99723892920c30d060e383a91fc78b240e1e5c85b90b90f121e4432280fd050200c4188923f1d7e43740908113023a047c3c3840f2162363c1ef8799066a1e6c0bb86c524821e3c7008dbb0f423d340ec878d099243643a785029b7736ec8f752419c52058c1b48c8b1a9148fe08d8e40a47b057408b817ca47719d440a8676a2e345c43c65239a16232bc8595237a16242cc6578d0f1de542260239088a46b1e241ee840f216148ce6748cf71b9940968128e02a4633dbc3b68674a45f14dc281522d838643628f7c6450e6e462c0df87050dfe1c0c1b6839b23dd45b63c7818d22d948ae33a876d21e148a67458ea319d2140290acb832429489e0b18fa6a44b2aec3f68ab8a4472a9c1058aa8a4431e440ec90b4a43f24242208906a43b26b470089aaa437088487f521982ea39c40ae8d48a42f2dcc5ba82d305a2351290ad1ab2239484e46c809111b5471e01791c6a4232b9c3f88ae4a41f38c433a520d8f42352c76d87151f01482e0b0803f02ed40ae81583ab1b7948263cc83e32321481e3c880ed216d481636b8f88a4072a9c2c88aa8a4031e6c6a58edb0d5643c28ffc6b10b1e42fa73bd0e70fd639da8fece311de619ea8fdcae715ca08a410f87a2a3f30c1c6a451cf8062473a8f7d1ef0f4147de4078502a3eb3d2c6988e50a3e7031c77551f18b2a42fa8f7d1ed23c238c47a551ed8f1e1b6c76d915f09a243628f5c20b218147a655d820d157131166228796a3cf47347ad90a8a3cb381c7378d5f1eb5478e7ad8fbea3c31e3c269911ea3bf40ac1d68dbca3bb3d6c8ec4c7f98fe326c6a451db9dda1f7c07051d99e1a1f1485351d79eb6431a8eac6470c8219148e9cf490f3147461408796a39f0a0405751cd853e0ad46a251cb8e761ccc8bc51c983aa1e828e3c2451aa147166c790b0a3872b9c1138ae4a383236420e88daa37f31547ad51bd9ab640928ddc78d20f23c0c1ae8d44a36b110c8da4c839dc2320c6a451b98e6e1d9a8c8c7990b9e46428c4d199082246228dbc4910f0d46d6740843b2367357c6a351b18b1a41da8d7c0311cea02ba8d6c03f00821e8a8d5cb730cbe2dd2867c4dd219d46a664990a0a34f3bc43c350eda16612c487651a59c6239428d1ce811dfd46866dd87a0a327128c8c94dd7982637446ed897b1bad467e01280b1181b30346d4519d95ce089457250cf8752433a8cdcd8f009643428ccc4010822351a8cbc2cf220132863cc8ca1188a1fac7884f3587523cd26e2cac715b22bd482e8b291b8a40cc5c39055164e41145778af115ce2b9456a82251582351455d820f157138ce6878e32a32b2dcc5ba82c3058e3512895c031225643726ebc98d1bae26146e7850d11b6360a8c9c49f1a9546462c49080a31f3bc485987871b1e3bf28c6d1450c12351a622c799214a3c9c0fd8ca0982f3c447938c17188a1e8a8c5c7370ecd4626304915ca30f0cc43cc4ca1811a022c6509078a30b2ef48128bbaa3070cb46a451818d961b3c3cc8173008e3fec8bfc40f0f0d45f63c48d471b9a1004791517ba0ea1d9a8bcc7a103aa1e3a8bbc6151ed545d605a87bd016d45ce65d90e2a2e3074c3c7516f888610ec6a34e49880a392272ec787005207f40238e5ca2db05747d350ad8f0e1e2485683d507b21e92856c7870f1210048578cb9215945ae6ba906aa2d32a9c0ff8aa8a2cf26b40b289aa995b1e3426e90d3195a32d487151659a1e351a8b1c7a10f1a1e3c39b8e511c62136465b8fc09e5736b4795878ea2c307a47954e4b9c9610243c4515f895e12b46a551459c6245128aece310ced368e0158da2a1ef1e847a690f69f871ecc0918fc29847308c62f8d44a2b71e246e68edea2b3174c7e851578812102c71b8788a2ab2164019885aa2a727dc7dd89f8a2a32ef47648bbaa29f261409e8982a29b046c090811d0a02102c3c35127869a449a718c6571c61452e04a80931a89452648480c5120d451e7818c8b1d11451633b881b0ce5450e76d8f88a283332c66490d89c6732d4719513f9eae3ae289ec7871b12201485651139b1e444a89dc797079644e62c49092a26f3b6c87851339b1e012c0219132a26b046c0b951339f1616243cc512f9a963b6c89751319b320204280512f8e123e02896c11b033944ae18783091a9144a65de86e11775449e1008d5ca24b17443cc4fcd9db63d2a6dcc7970c3e1e5c2c486b3079636e27d1cfa31f9a3522891c5a30b361e92702c5891c0944863c7911f9c02436288ecacb158e371c88e51119c02444288ecadd15b22bcc577905d208a2ca45938dc520aa2e1c819511b86b20da27f3c54b0aaa3f9a682cd050f1544660ab8d48a22f0dcc1be91158f4215343c75113897205ca888c4c921b134167ab90dea18742048618ce51a0a351a887c3770f42443676d8f80a21700ac3c34db98ba2424a6bec35906d932963cb83c7213232946c4502d84da0daa7e8c67319f636ca6f4cde9164540d65698aeca06f2b4c5744ea5955a)) (q (ReplayFast.packedGroup 6 0x33cc84953258dfe1c141b652ff83ce4bfa991d0c90fd24312681c4c91a054c86188827b06cd396632a8e58a63f103c98ec3df21614c6e08e87869f97488c7e58798a63311c420490b0a2b737348ad90b30c723a2a98bc4770c8619c2691cd251a463e2a71fc78b023638fa63eceef18fa05ca98ac5d72042408a989c09f1dad4c46382838d1faa1da28f2c64523ca1e22987c79108fa4c363c8854b21e54c2e7ef8b88a6133f543b353078f16453486e51bda37a3b22982c7a11e9a37f2981c7910a4e155487952098f3219049045301808e05e28eed1dd0f11316e0578c5b016d44fe89f878c9c73340c71c90d69a0f38746838762a36f366403891b70a014bfe1a98e02a5fb2b3c9128ea4a4cb30b493252fb9a66425a64cc0bd1b29325e64b8c9922014be66f792c3164e37b68228ded24222baa97bc73b1a954bd631b8d8ca5e71f9425e52f19ab23512977c78f0e6e43626d1cda30f2d4a469488366a5db09fc1b34e458f32162472252eb8f36175c80352e9985235128cfd19f0f1534de6998d371f01349e6938cc71a95340e86a8d0321ad328e8498ca321814b9e3228764a5cb322c6438e029d331e2423b8e989ceb41e473a80b0a5c71e247768f0d056e3d6a970d28d016131661b38c5906dd4b7e38286ff06dd4b763228676a5b719143c44e998c8a42c281fcdc715e641745948aef208a2c9c81f8aeb20862c948209039170e2e245c18e991fbd414e4848907243e3a043c74fdb9fb62efa836c78720da0044829529991b2022446d4ddb9bb64a6296cc0ed01fa42ca96bcc110f454b561058786a5a726b425489aaa5872ca481f905525854b3e9678abaa5a31b343cd52cf8b4a2ae26a9c4d11aa54b3630486111a8d4b2e8d0856b21794b266e6878ea2d3124420792bb101e1402911d22322d21e1a963c06f1a894b1681f904125872e1c81952c188ee42f295fc9852326260a95ec7a10e6e4692807c4950922403c86e5009804e402295dc491081e140a95cc6190c2a0da295bc70f0e614ad63898784a56738c43d050a38c8a11dc338515393ee27e48a984d50f1d3da67b490a52146363c7c585910f0d4ac61ab836e9fd347d47f48f4aa55f175c3cd52ad9576168455c52ab84f635e2954c333224a1e6a953c1d303f14a869508f0ca54b1e3c2648e08a5470aac77652a1854e3d6a94fc34b06861d8a94ec7a10e6a3dda6eec54b0a9a377294dc5d90f3537763d090730f19303e2a5854d1baf1e341a987a09f370cac7cd5155880e1e2265ad0b1196a3c8a8bece572165391e61c8e469d533aa43c4919922fa18fc85852159e9a07648795275898a1e6a94bc17d252e05ca898c0430a5a44c42808eed20221e2a93bd27724ea485288ed27524ee44726e2d27724ea3712901d20322aa375a820d2772081416693b9058a063480c8aa90309faf45549018fd69b17362c6074eab9b163aaa6c1d1551b0537268aa8dc89aff45546bf4dd9a2aa480c6ec4f87a2aa3e1a6c0cd811bb9304e8aa8c12a0bf49dc82f4e9ba406455474d4dc3a40645546e1503fa4ee40fa81cd27520713ab69018eaca06749d48194fdba4ea3f6a6bdd2771af5415693b90549fbf49dc7ef5299a40625ea684d20312f9361e6c389949fdf0aac7f78d08a52f325461f8d48986f30dc84e4d0985620abc3b14cb5996a34246a3529586963cc43918f84a527138c29b8766a5230a0c8844e798c8239e2947c6cd0d9e05ca720c78b0c0e39043cb528d80661e2a715ce2b0f194a2e20485230a094a263c48dcd21c547ce3c490a923e6476a943c0471df93c1e1218f0721254a162e9879aa507011415c8eeca50341e40594e479936391a93fcd8f07ca05ca93ec2050b161e5a88cc15b2231331667e8cc51a8e19443d2527b8226047c6a452798b0a41da6f5d0431bd6484481b4c33986635226e5c63b1b1b1cf43b2508d831642343c74d8b9b0e26646c54d81a2aa360449189211b1a372a908cafb24222bf293bcb4f24ee1e5c1418b50a4ef2d3c30c8b50a4eb1e6c5da86cf1765361e6c3920392e23b144b95155a2aa1e2a6e5cc131b9545a68b492030f2d49ce86f87c11b5148768b3921d0f1d49c606384471a8a357c737526f8a9a160a60bc08d011641e462b8c16a4db1fbc1b7514b91b2452c46d526b954e08145545019a0321e3a934c28106cd499e2a58582a4cb30a478152638f0e49860fe909a99633c443f590a4a15742ac6588f8aa4bf11f4338525da2be05ea92dcee50f1d44be89787a0a4b324242238906997b32e465e8e8ca4af44f41d48d46a4a7494c3c75255a04e09b41b452539c9e4362928c78b023640843cd524f82364082926d19321a9492e1368d44a493046c80e52479ab2194c77951a19e9a4682922c2a1056e41e2856d01d0f313d2615c8f48a4870d5c6d550cf89a6141291fc2811af1481e90387890c8a481c91f878b0f221d8c3b28705219e1e3c37f90b701fa03ec921879b0bae42b433852438f2e0c441408366a15b42e480a81d524561e82867c7650ec61e4439e90b71cd203f486787970e063b4c7a085d70f353d7667d8ea0a19f1d8c38282810dfe35e28fcc30d23f1461e3c4840f2162363c1ef8173230e3bba8c0c32d02c605da845c3311ddd460e18683072306490291fd23f0d9a1e6a91fc7910f16481c3c4923f216e03f407d86452476) (ReplayFast.packedGroup 6 0x1e24681915aa7131e3c8da90c6a5d31e3474487e91dad31766338c5d25d14e1e3c58f5724e54e161958e0ea70707a47a6878d0abe1e829b3c78b00564d9a9c0c27f20114dfe01380aea6fb03b46fb5193a3263e729bdc40f004e1e1a975d2eb0f2d4de69a381ed21e54dde6c7804b008e1e248bf8e98a2ab363c025915521614dd63208764a53b14d43c7502784e635729b9c3e521614d6e2388582a2d70c441b45129806202ca6efc7a11bbe44a48b54cb18f32325464f8cb0a6a34d2c9a850178e0a14029b6c6451ed5464e6b39192a4a7494c36d8f88a23f1bfc92e4f999b1e3e62627cfe71f4d497692e878b1a56046c6274e37808e1e62627cc4f0f2e186413f86451ed61e6a627c78b062200c486e524da49a1e3292ec78b1a5613b427c834b06ce0db472f830d06220c1c798879b0f2e497408d8701189e363c0b9817d251e383464a878f23f2303c7008d5b21ea160c97790d9086e10f426384c30f421cec1a98d4b0f1a43542508d350f4a17348784c4f9a561e2c380811b09fe13b41a58c4f1c6e05f494b8e0d033a1e3c607911f1a5613fc3a88073216138de71b87c70f31313e0b98c4f1c6e1d447fd8798989f383c0bd878f181e447a71bc6cb0ba219347fd90b11c8a38da7ccc64f01aa42c2654d10721331e3c8eece0d02f9387e70f82af216149761a5878b06ce49d418887970f361b347104e2f818a329687e8c9d1dfd347e607836a9a5f40a47ab92971b553eae7d58d48a4a32b449128ace9ef33b9467d8f4a9e3f3c7c3c75365853e0ad49b24ecd898a1e2c02591349b4f18cc39a8764a6bf1e3c68c873b24a534ae6959347216d314e3c480bd018e47346a28c531dd934ae3c5879b1a564d7c6d387891d9a1e641a5830706220c343cb80731ef2012c08d9297033934ae1a586ff1d9a1e646d387891a561e5c3cd935f06de4944262878b0096046c0b990df0662382e6458eeea4a31e6c3c492510bae401a7bcc79b0bae404a9afd35f0f1534ae1408366a6bf397c6d387891d9a1e649af8d2b1ef21314025811b02e6437c705908a9ef3369c3c48ecd0f32012c695935f1cbe0d2c37f836f18b2369c7668799268e13e47bc878f1a5e303c6d84d2fa68e3b343cc8da71cbe0d2c37f8c591ef234bc1b78f311a3e13b427c8ca50f1e046c86f813d1c5e352c6b3873b1f3a4364929833124b934ae9af8e5f06961bfc1b78f3118b2347c6d387891d9a1e649a384ed0096046c7bc878f1eb20d4c3d0854d1dca1cdc69591ed24a605f27bcc7891ef2473415a806d23b932969a38571234242d26d3c47726bd4dc63d0932f0f193fb63c7873d1fd93b369a390b71d9a4dc41a584fd09fe1bfc381934708ee11f4237847f0f1201cc6d3878d194a42643cb91cf0f1542663c480730f16173c72f8307061a046c3cd9013033a1b2c8119296994b1e2403987870c820d9c62c827905021e5c2e786190cf632941e7878b02364372652c7870f2e16246528789227a44cc7c5909919523c347768cf919aa1e947ad8c630aa235149528f989b4f4dc423b878908fa01cc37f8ecd0f0e19041a584fd09fe1c0c9a38da7189e1e5c2e7936d04f2186433d901706de0d4c3d08e311ab235149ad91331e1a318c776535b879e1e2c05b81a72259405e3cb85890b9e397c84983cf0f1644b408d9016a6db0d2c37f934708fa11dc3c48073016a0db40d3912d0f15313e8e7878aa6cb3d6c6a2878f017a3c7e39b854d1d193b3627c84ed09fa13fc9a38ecd1e3e42da7bac54d25793c7e9a3847708fa3c7c7ba8f0d1a13318c6849365189e02ba9b7c2671af94dc69b8934726de09fc70d878aa6df4d1c23e90b6a6e34d1c85b937106961bfc9a3936f0ada4db43cb827b06ce0c443c5536d84fe0d2c27c84ed0dfe1c0c27e84ff0e024d1c9b6878726b63b2c3c485891f16363c7868eed25da0db464093730daa1d3c0b98c7b02ee049c890537386da3cc47e79373204e0d641a8878d253a3f029b9cf91185a067408d878aa6e30d2c37f93710d961e6a9b8d3710f2e4bb472f879b0ba2401a9b8c27b06ce0c443c5535b87960f3c9ad536fa4ea42da9b6c073268e1e2423b90b6a6d71e3c6ad9182a6d31e2c1e583cd0f2e4d9e18890dca58f021496353659a124d329b1c35106d94d86786878925c6351405e8e8ca6bf1e4407e90b6a6bb409c136836ca6b300c49ac8796a6b709fc0575357a6ae1e3288ac37506fe44529acd28d004e3dec7c55357883e3f029aac02726a73dec80f5351a552401a9a7c3330f314d3605b8c5b25d14d2e367879a9a13009c3c55187a46a461a6c3cd87134d36066c08d08a69306440c18502a68f03c43c4847901fa1e428c4c4012311479e8f38788a4e302f493851ef823647ba91bc661246d3f0e7e1878aa25744ac3c54ca5994a1e1a998c02726614bfe97f87a0a63f4c7c3c45319a6321e228dbc073236d3b3e7678790a5074a0c3c451618a2a4582729d1a11ca549ce939878aa3b347643c451139d8a444a8efd1df0f0d4d161bd8398a6873eec7d3534186b2351299fc3571a914cf62688502a6771b2c3b15339835e0daa99bd3371d7d4bf656a8ad725fa2b4299bc1af06e14cd614c82a520f14cce2a69304a6634a340188ecb0f2d4cbe13f9072a65b1b2c995c5d11c894ca61a99324a64f1b2c3b24d038f1a152c6814cf3a12a)))) (q (q (ReplayFast.packedGroup 6 0x37d29f2d3e51b3210249b182af1dda03cc3c8934727ae102c3c3880b1da232a43d0837306ee1e3c987878d1bea0d4c77d878b065e04747ab9029252e4ea2654c80b1b32102477693471da2427c2058787220e1e3c0e2878b023a05f29b1d3e527ae10246cc93630c8e03bc77651458ba636649ea91450c8e4d1c77653e5a2ae4f9285acad91b172b0457a8d8aa7cb366420493e51dda4d1c9eb880b081a0ffc8a287a1216a0ddc3c78ca901da4c3a654d3d707fe10346cc840927ca3bb49a391450f42102c3c3878d01da32a29cec275273942d6320936299531e4465483730f16047401393cea6c73f543658764a4db49b41b653e5a7ca1e3432385d327ae10341ff93d50f424d8c9a3867527b23d046a38d0f217232a41bb8fb2a6c70ffc20686470ba64f543d093d7081236649b190b508fa497c97193dea6c70ffc20686470ba64f543d084091b321e4423e925f19524b8e971861b0c3a0e2c9b153e5a7ae4f9407693d727ca191c2e9840d07fe4f543d0922124be4f7c30d861d071641ca9f2c6470ba610341ff879108fa497c8a28ca90c3618743d0838b20e5369648491491b494f1668693c4a73b080c743536188fa3b3a971d2e31dda1e3c32382b70542152c26493d926c145162e99145241d32a62e9847d26ea19049ec514599da182c8a25303a60632a4814878c9bff05cc0be8c950f1605746ff91f9273a4f8e97290de9bff030c05d815d1bfe47e41b352a1a5423bb29ebc64127ad4f8608e90dca7af42e49eb93df277e42e423e85d3081a0ffc92f93d90c36185c30e879727c21b2c3b553e18e0a35e43c553df88fa174c20683ff26ea4f6407981f8a7b319d47a08d0d1a8d4f5e85c85d308161e1c4058409081a0ffc6cc915727ae4f641578eed05b2455c405840b0f0e10341ff847d1da237cc879878b1df60474197936702fa1e5c30b867d1c621e846fe834f27bb303c9edce0d0f1d4f6623e8ed10ba61b2c83e8df321e61d8c3c58efb0e0a04749b3817d0f2e185c33e8e591c6237f43d0834f181e1e3c7068c7925d94f5e85c85d30862497a9bac6cb26e94f56718920f085a19ea9e9c6170c3a35e43cb53a185723cb288ed34b0d9a3bf29e3c7871c62451433987991b4237e40fe8275278d3fe60358ff8a5874c1c5658ac715be2bcc82e8d5725864474593925127413ca63648f28a7a32e0c8d592f89eff2b046c5cad525f34c1c97c5223809605da6f5c4770b0540d681a8dea9b2b360493591531f964c1c4c889a3137237845018a151fba37246e88ddb131a26844da8de314022844834904b1d5e2acc3c78a492292418c6c18d6d1b9e2ac47568ac720762b648378af520ca355c6b58d6f15aa4be657892f89b7b1b349734d7f9afe360c6de8909120e414c6158d950f1139de73b87969d57361c75592230f1e362c96989c2a447361c8b38eaa9b0f36044cc8d869f973f2c3cb92231efe1e62755c9bd1d554f3e86e8e5523f14f36395861906d94f2e32b8db29e773cec3c853c98482091c3d14e1da6960ccc70e4e13808e384a6c0cd8124d725349a3894a9eff3dfc9358786a78f42746158d44a517132494553c599f6351a9e1c73b0ec94f063c784c91b9a3a329dfc0f3055e392a6dfcb731cb22dd26d2c4490f1d38262058787081a10241ff8d990086392c7048f0ca44b2b2c56e8adf159e489456251038b6e440c6d28dbf07d1382605e8e0923663e429c8c6171cf145e639e873522f138ee1988e0ca77b05dc64e927aa7731c0424b91fe9f1f16248614e3f8f3617443659006a24b1e6c9a58329224a401a812d0250f414eee8528c9f02f14b562c892d4a6e71e243269372a60f2c8494d8b1ea75f09fc3c593af260e4eec3d08e3f0cd219bc07d8f451f1e1e5c12593b900623b843cd85d31b421e643c381fb277a140c407878d1c761b949658f4b20ea07e271dc0fb0ed61d8c71d873720ea0b7c3c790b5269214ac9c880b09f1f175c3cd53af8e0a1bfc3c5923f275d4c1e98387050dfe4bb43cd85d70f2e0c443c553078f164c1c18893aea60f4c1c3cb85d70f354c1e01880fb260e43747168f8ea77b36642058f8e9e8b0c449d753bb8f361e2c9dd8f4504fe03ec2eb85d90ba61e5c3cc8311006248fc9cc93b51dc21c140fd930718454eee7a2827f01f61e6c2eb85d90ba61e649da878b0f2e0c4401893991dc20d4c0fd878d0a46308a7a2c0fb1e8a4eec3cb85d70f354eee07d93bb277a4efc3c3840b239e1e2a9dfd3bf04fe00a46d0879aa77f0c443c553bd9c7e1bfc9dc8500a77738fc37f8d990a024ee67628cea9e8b14942968f450f194ede2cf8d4a9abb0a8c6ae53b5852e0b0416f4e3f8f36175c3cb878b062238fa9c8d07918ba4e429d7d3af0f354ece3c58e3f02364e9c939534f87be4d3a9d8c78b21ba1e6c18893af8bae1e5a9d6cf311cbe1c941b74e498f12366472453ab8f1a41e489f51a9a3523c9a69dc7631a761d9a9d4c79121e64c342a78daaa74f32140b98c791ddd3a468fc833f1d214e966958582a7471acc3cb80310f154e86560904515b62bba9cfce5f0e520d9a9cecc7d21bd3aee30c8ebaa73713142c14e4d8a423932611c0af184602c29ccc28122d54e5e1b081ad01694e569688d9ea7271e243219372a7230dfc77f538f8c6a3a2a885d10b24c54e362e98670a7171e340e990baa2b7) (q (ReplayFast.packedGroup 6 0x33fc3c24d858ac236dc6c285629fa3175c8ec8f0d1d431e643659022a2f338c49d05175a2ea021c8d7511d8f22155429090f29d733ae43f38ed6a4e306bc059539d9c6239bc91d4ec38c8e47347aecd5922b940b61ac902ca54b1e2c01281391d7d4e863d08f4b21ca1cd438b8d469e2b37e478a8f5aa50738c491d4f4d80963bb27c7c799080a3e3a6fcc26d04f23d6a850d37f004e09e49a653c79cde4f1c6a353cba79619ca7f2d2171ab236fa84ecdcf21394f567d190dea7cb4f946b5509d9ad63ab49f2d3e520c937fe9358dd11ba6248c9fbd21f1b054d4e9bf9353015d4116822925e9d9f373c756514587fe10248a2840b1d9e10349fb87a10f361e2c6cc87990f0e01146ff909d268e4f543238fe521414f5671893d522ba48ec7a2861d0f2e00ac6d0509d8f0e01146cc8eed23b2191c9ea85d71e8a1e5c0fe802b213a37e461591cca7ef3b3c9fb81d90f1a07543c78d99081245143cc840b0f0e01146ff879b2342202c20683ff1e9a0ae494193a1268e4a946a38f5d0c1619dc33987590bae3b0c3cb939d24e13d367678d99081245143cc840b0f0e01146ff879b27ee1e2c7a6911d22f13d3632380ed1dd945e60ec878d101610341ff87630eca41f48bc8f4d1eba3ddc33d8ea11e8a3cc496f4ecfa7ee1e447a7880b085e43ca743c2071d0d4fde85c93f71b3210248a2879908161e1c02283ff081a202c3cd8ecf1bfe186c37f847d1fa21e5c3c58787008a366408e910a9fa31acc2eb8fd10e614d0e9a1878e9d9f1e1c3c8847d1d9e1e2c6d993610f0e011437f811d22164a3c0b987971a0e0cb419886b30c3e351c3988f310e2234bc3c64dff81e64a8a789c73b1e254d869b08790a7ef4fdc07681f927ed4f1e39a8766a14338c43c38799008a4d1c3398f2d2536175c7a2879703fa00ac8508c69278d4c0e63392651a8937de7a28db0a3d70dbc62883689da33b443c84ddf9bbe1e6a937c47d24dd3b4623e8ed09b67047480e52c395fa1e6463b91c3230a4b0a8acd1590f214fde3c8840b0f0e45143cc804507fe36643cd93f708fa1e2c08e910b0f2e175c30b86731b66009c67c90dd2136397c8f553f790164fdc6fb842f220d4eee3738f88a1c30cb41988d049beb26b40af89aa9bef1e848a2879905563664205880b27ee37dc3cd8787008a1e2c08e910b0f2e4c3c2eb86170f1a0d4c6fa90e11cc60b5c9dd50e19cbe1e2c3c6910b0f0e4f3c01991f9028e424c6d5820b188643826fac27f1a714eee3cc832d277537de3c8880b0f36131423e8df2a7ef1e442058787228a1e64022840910160ffc6cc878f27ee11f46f98df70f363bec6ed878b02da442c3cb85d70c2e009c3388db32136191c6af82071eb63cb26fbc79108fa37cc262879aa7ef1e442058787228a1e64022880b081236641558eed268e4fdc6fb8df50f363bec6ed833102da4c0a6facdf50f354fde20591450f323664204880b0f1e1e1c1558f2d008a4fdc3c58ddb023a07146ff53f78f0e0aac0228eed1bea1e6a9fac209213545168a2879aa7e743ec61f8efea7e3315c77052c3a58635d28d9cd6f15b63f2c57a8d5725f136964838c791b4a46ca9f7cda51a8d3ee66b18d48a06330e461d8fa6a087410c9f4503f9d5e4f7a7bfc797159e3f247bf515988fa37ca8b2c35325bd31e64848c99120d3dfe56c8f7ea5eb35b497a4e098c821d8a666cde327d944463c7854b2221455e6c18dce9c97319c63593049a730d4c1b44d039f3a340a71ccd6d27d54bd69f592c29e3b41d40ea8f1ca5fb418c8308a4720ca459c9f2d03b20dd4efe1a992dea327464c8694db19cbe401a651cca30f4938fe71f8796a28b45146d893bf1b624f9497e87a103aa1e3c0ec878d0992451436591a101e6202c20683ff25ea351c71c8f771abe3a8469c8e4b0f1e10246cc8647054e3fbc9e187011a96455c6668f0d193243d297ec6cb228a36c407992fd0f1e1cdc7e78e4aa5fb36c48a286cb01e64f940e98e4b0f1a4684405840d07fe3fbc7e784eb22f2351c7bb92fc9b634f943c88f4f228a102c3c3880b081236649bc8db1098a010c7258f0d1df6376c7f781bd0e0a13ac37f87010f1e382487a8e0118f24bb26edc17d023a1e2a676c1d90f1a343c6764f4d9016185c30e84230f2e45ac7988ea09ebb07643c68d471eee3d728a2d1570ba64f944058409081a0ffc6cc91450f423d346ed81d503b21e3c3c684c922ca4d1c21684211dda3c347e086470cf633ec6a3844919db3434761516583aa1e3c0ec878d09923d342e9880b081a0ffc8b28ced0c16106c8ac516583b21e349ec86751e8245947614ddb8f2211f487952fd8e2e3f028acd1591f813f2e7e592fca4d749ac6ed5307a60e40fa93bd30724ed37169838dc4a40749ac9015153a2a649ac7e590309faf49ac7eb4dd9a4d637626f4d3071bd13e1e9358f869b9f49ac6e74d699f9635a2752cfcb1d49417e983905e9d37454c9358e9a9b87454c9358dc29adf3f2c6b74d7ba60e35ea758cfcb1d6141be8a9906e9d573aac8a98fb89bab454c7558dd4a7db454c50053eb9f962ac29f4d3071649361e6c389bc9b0336044c953e79b0e26fa839d153140548868a98a04a7bf3f2c55952e39f962ad292fd307164d32a69838b28a7af36044c853638e0a0d0c28353e5a2ae4f926efcbc31bbd37d60798791098a) (ReplayFast.packedGroup 6 0x437486093a721e2497c7be54419d8a407487887691a6234f48065131a262473c3c55131a262510430a8796a1571e643cb8ebb26fe02bc3c3928d1c8a162477690951b1e3df4855925f9a66497a898c6b30f2e473c3c55441a882473c3c554418a5a1bfc3988797288244c43c5940b0f0e4ee4a21827f0bae4d4c05792a30f324a3480f8501216a425c2c683b1066638748788cff1a0e3cd46a354438a5a1bfca2191d50bae41f4811850121463b147768f49287144c681086cb0f32012c29686ff1d8a140439891310c8e3fbc2eb82b90cf6428c3b38f0d1b8634243c35441a8821e2c08d940f04fe0d94136819d23aa175c83e902321463e92a07d1d50bae41f49a9940ea5474044a2185d72546500aa21d1d50bae1dac6e1867aa883493c3c551318dfe3bb4207845526da1e1c13f9130a87f3eec3c7543d8a661e3aa1dc6550ca637f40f387a0a873191c3b183971b2a05ca724ce49219d474e36590211d7a474aa1bc4c90a0950d632383950ec542d6951804b1d7a05ca8a9c711218713346a34f9f8f323e7c77684cd1b1e010c7bd90c29b2b010c3c38d8f23aa464292fcd3f20194f569ea878a9e6b1e1c69e8d311a96403479a4e198e6e386263ecc8b18f935b61b38c8106d938fe72f83111c7d475e3c7835706b238348eb4eaf9aea41ac7db4df1807a05f460a909e9bbf377c6f84fb79f6e37c2836d06d1f0d4fb639b854d1ca1457e155804b01c139163cc864d1c8942ae85590c29f733ee48af4d81931a36026f1cc5906a2397c936836d221244ea90dd21b0f3149ae195837d07314d060c39340a68b0cac9a2507385b64e327d2ceed1e1a0a8415b8fa4a4433c543c753df8f2211dc8795267898a499a971cdf30b0646848e5501b8f1e1e3483c901b1d7d3f2e88b911527554e8e01393a29ccf39947338e029adf35bc7e54ca9993a4092a0bc7970d56505a7ecd2751bed452e6098dc91212241c063914a99631e64658832d02ed379e23b90eea1fb4e343cc5205a68e11dc96280aea39703b40fc538383aa4e0c8e592050f4131460578c5b214e31447ad4c33804a02ba652c78f06b20d5c7ad8ca5186643f273cce790f2d44261419108a0732b145608ad9282146fe78691bf1dd949869308786a0b31c1472f872906dd4c2e82a9043261635ea6f4cde920b1417e82f90389af735ec81c5033a0be40ca9f3d3e71bcd361e6c38fd8a7d74f9c7ec4d819b022692756cd8113454f5e9eb89a29f0f3e1c7564e9b9d364faa82dd05b27d537be6f78ca89ae735cc9714d719ae24f7a6f3cde724413f667ec92209bcb37948394de19bc241ca6e9cdd324d54d7e3c48c99214d4b0e63792c29fa33f443c44e919ed61e6a9f4d3e90f1d31c66388e90a5474a8c3c44ddb898a376a9e6c70527994c3e291930ea74b13e49d24e498806392268bcd1726bd48de33292369f534d2c7d44e5b8e0a396a75cceb90f1936d66da878ea7731b149dc5323a6461e829cfc705273d4de67a793789e933d243c44ecd8f16046c766533b8c9a4cea753c9ad02d226aa6e8c611278d45265248d871fb2488450c878f2292304c6e8926b1b0226344d289b91bc241cc50a904f1cda3a9c97189a1136a378c9f68a1120a23a7475793df15962b7483490631ada4fac5638ad915ea497c7558e9f1d62366c7f08d9522a640ac6df53698f161314019936921ba36a43c38043274d47a63cb8ad123d242d2a19cadd244a2b42a18c04b26cb47649b28eec9f9b38c47e64ff79c66343c7fb90d2a547012c95151af8f1e1cec8904c4b9f621e6282ed05d19513f0e75392e2a10f012c0b98331252d3c963cd8f250bae421a815d02b0f0d4f3e72a93cf23f23f0a908c5231fc54fbe30b847326d9490e3c68f572486352292cc90724b24fba937c4c524dd39d67379420a0370dfc80d5175989200c48ba80671ce9355e3238762a853183ca144fe19fc2355c9088af2a6731f5499c4c499892312c03a91ae9e6b3cd43c351c1a382351c46c841f11b550be32085d3246137163cd85d71b8950b637f8500a85746146ad9150a85318f48d8542788ee1914a12c3dd08c5505ea0b8796a847174c9ec52c5850237e47e88796a13b360c84e4db5817e058487e4dc19b8236d29f4ce0d1a920e047d3525fa0ba37bc9088aeea06b18249668e6f1bdb1cf43b34dc3882e10149e251539952454c6e18ad715e237b481a925f27d24b12930c02924c131866308c67214d4e36320938c9b4b49646d254218e6e1daaa0fc6171ed550765738ae5238608a410f8fa29b8b1aac71a4ecda1c23b3290bcafd1fc246146ba8799242e3712a0dc2071fc950666e8926aa82f175c83f8d33282b43044009096a827050c974541195aa4c1a659d34721dd38263658e089a2334446a34caf995e32cc87a52098f321b4c904540fa4921e626e2d2c31b8a352289cc22b1f8d4e8e3c38031251a4e8c89c8796a2af455c756540d999a2842a05c043280d50261be9226a80f1e2c08e802727c24e9c6d453e18f16009c9f05405a68e03b48795403a6a61e626edc0431bb54ce699c80b2a8030cc41968f56a6c31e5c84b93612181373e6e48dd124d626344d089b5207a26b4756853d1b9e24246c153ffa3024fe29fec78b1d7e437408f8f56a7f7191c79b53f9860e0c34697d27b23b936363198d8ca6c3200496a909a9b67))) (q (q (ReplayFast.packedGroup 6 0x381c491879915fa47cc7ad8c6b18ce3b3c8ce878f148e2dcc81e94431d3a33346b98a111b3641a46e390631ae24894579905d1c9236c41868575178643c490e8a7f1a6640ec71c906f158e419456c8d6b15de35bc8228aeb20aa410c7ef8b891af63c4467092ad19fe3a9495e9037285637a46ba8b851fb635dc7e9902f1f6e1dc436b93969e2350a46a392c51a7a3efa724c78f06d234e479887a1257a134c78f4d11a16a01c43c39415215a31346b090270f2e1e2c9dc807500e63664898876b0ec60a84688827f22be3dac33d9023285233e479b8d471eb61e3c79c8e490e7615cca0b900c9a231d8c038878700e6366468885011c5a40747b8925f21e134466b08d10a1871e3c1b3836907260cfc1ab8e0f23ae3b149a44d118a421e343b1876b20464f6c6d8857321e219f46998d3d19f24b129edc36706d234e41c9833f06ae1e840bb873727b542b685a80731b3244c47758d5f04da42b46888e5f06d20d64737878d099a14842824d11a15a42d47758d5f0f2e1e2c03a80731b3244c493c85210a0a1334737527984da1e341ac907906d202c41839355028e05243cc90871dad42b685a8eeb04da357c813879700e21e1c3c593b900e63664898876b215a397c355836906a21e843998735258942b63b18eeb1abe01c43c3807500e63664856878d0a42141471684cd203a1e647b892791a2142b6136835920f20da40589355029242b2813c7970bae42d43c590270eb6430c7888e06a04f44c485a902704fe1e5c6cc807300ce01d4038878718661b2c3cc804b0d821e2c9dc8c3121861c14381874f273e4c941b3941519023fbc6119353272e4d3623b867ca72f31346b08f3723ce47cc6358c670f1e510c9cb53539ac20c34365879900964d2c1618cf91a8e40849118c7b24f647843c78c9d288530c689890b5204e09fc3cb8d9900e6019c03a80710f0e30cc365879900961e2c290878d27023bac7888c311e6d4ace3c7934923ad30c66b085210f1a1b043cb93b908ee19f461894151cbe1aac9cf8d3928524b549594c318d961e6402586c126961e2c9dc8cf918624d4c9628705264a0d9c6408c7aa58b50a496a8d46a6a71b2c3cc804b1aca496e8108f07a30249ea96ad00d1a96135c2814c3199f21e3c61887030e9e138c9928dcd181e3a32618d42918615056a0a87969e2342d4898879700e21e1c3c585210f1a4e04775902704fe3664039806700ea30cc365879900964d2c7ad80c1017231a43c78f11214a4b5412082471e7a3c1c72f86e31f5a34e47988ee49e0f091c120827f1e0e407c9708ebf1f8e0c1c18691192445409e3c5902724b61d6c861ce2d2041496e81386cb0f32012c3cb8d9900e6019c03a80710f0e30cc8af8f370f1619ec92d8c4d21861d747169020a4b71b2c3cc804b0d824d2c3cb80710f0e4ee403a80731b323bac7ad8c991ac231a46358c670f1e3c44a2192d524b64304355900d1a961344284525b8f1e33e492d87030e9e4e5a92dd4291c92351a813c6cb0f32012c3cb8d9900e6019c03a80710f0e30cc8af8f370d824d2c3c593b90a421e349c08eeb1eb632646b08c6918d6319c3c78f1125aa409c3aa863d28863a349cb84d121821aac6a553978f1e3a347df84d1276f4edc6a350278f1e1e5c7b5867b0ad2409c3a784e31d19409e3608797277250a461890c10d563056806933da67a352a618ccf91a8e3ce4762902098671b2c3cc878b0c8e175c15582b9053e473433d90c384da357c9c0878d0a42430c382932518b23fbc61150c38ece1414a148d0d21854e06136808f06b202c41b48fef8292408285ac797216a1e2a9aecd331a9542d685a935d009636529aed35d0e0a3fbc85a913101c23bb48af827f0bae4e049768c33016a02bc9cf8787060e0c340a48c31203e39140be92d5182a446481393c918ba0b7a9aed0b526ba012c6ca535d9fde42d48988eed22be09fc2eb9381016a02bc8088787277239149ae8ec50236047c08981491d7a47bc281925525da3eb47a9878d26223cc43d0939706ae069c6a4944123023b6c92d535da03a19143b14fefa16a191c2eb8fef1b1e012c02190811ef61e627f7d1311fde1c149ae87030bae191c85a935304fe09e48af867b1fa24b146318c990f1e4d346a2928d013e35646168e310f424f0c3a983971f66504c0b953c38e0638c43d087010eca36349e193c51a8e33f467c8ee31cbe1aac82c91651a96303c3c684d10a423f029a9c5d7016a4e7c9a98799239a30a48ec4fef8bae191c85a91311fde1d8c3b5943522be0a8415b82b926ba3f44811934d1a8a3d6ca1c8fa5028630a43c78ec50236393495150b5a2624d2c81086cb0d8a047c089811d0f321e1c025922323b2305485a8eed22be103c13f8c33016a02bc618814925da3eb438291ef0f1a4e5c1ab81a72486446464f8e1da792429285ac11f18c60ad49a68149028649548e68f5b193230a4616878f1d2e380487a90eb09924a8e39b92e90f4138668088e190a055106268878f20324d0c1a28e0c9c330d1c1a48e1923ad457e2eb90a2a3b347648af85d7214544c637f852d2262366403985011d8a510430a8ceb0f2d510689880731b3214b437f85011d8a33aca205443981e4ccaa20c0731b3201c43c3852d0dfe140476287972042175c29687970d661cc43c58ec528821e649d185891b52) (ReplayFast.packedGroup 6 0x4b5492d4ca38f0e16a42d586ab1a9640342818ccf1b11496e365879900963b9492d878ea5ab35843c386db25aa3bca856c797204e3aec89890ad1cbe1ac4355878b26fe328c9cf83670f0e50d492a878d244e39146ca8eeca4ab3aec3c583691e620d9ca1a931126fe1e1c92a80b51a7206bc1ab81ad034e1e8486f8ec5023649ec6b38d4b2882140c70c94311dda363c0b58f8f1f4e33c49f650ad8f2e409c75d91310f164dfc05a80af0f0e4a349dc8ca3215a4dac0a490f1237e0db48e9870326ae1e642c4909519e634cc85586471ee2420469f8d8f1a9605cc0be8d5b192a47e29abc1b11e620c34290804b24f205f49fc878f2222303c264873d26ae38ac6a351d39d7602bc3cb928d26fe1e1c8e99227203a355a8dfcebb015e1e5c946937f0f0e1c14a1a91bf0e0a50d4913536b9d761e5c9bf878706ce1c14a1a92271c8a3654776522780963bb480891ef244d42b63c58797204e3aec9bf87872772328c057928d016a2664567913117be23c44e1878d1446484c8a78087011e42b41b68367035a069c1a9830d0292472c89687a121e2487453f8a091db6356c8fc936b0e0649e43cc8e450b12248c67990ab0c8e49147c88d9d17da2e0c8a48ddea4f3012c1968172a6d73aec0578797251a4dfc3c3922723a71e64a1c91d2a15b409c75d878b0f2e4dfc3c393b9194602bc94691310e0a50d4856814921e246fc913d01d23aa1d8a856d3110f163aec05a83691a723cc40d781ad034e0d5c3d090df24f63b148568ee5244e1e3a856c3571d7602d40d381ad0e0a50d4988808f0f2e4dfc3c393b9015e4a3476d94411c3250c48dfc79923a742ac2c48cf29947328c3c69131204e3aec0578fef06ce1c14365879900960da492a80b523a61e3c8df901123de40828e9c78d0a423cc43658799181e13247e08089239a474a651d131204e3aec0578fef06d23cc43658799009649541b3934b005a02d469c80870f42473407091db182e1e3c78f84d11db63b9260bc7990096030c60b81592445409e81391310f163e3614091cf27320c440188f8d1b320d9c0588705216a328c28050b58a423afc0d7878ca04f1e5c2eb90270f2e42d4038878700ea019c85687050e064dac323875124f209fc136915f1dd6408c70391f31eb631ac633878f1f66510c3c68fbf189a397c9d69165257931363cb93b9282a31348785279a15a4dac3a887030e0a409c3cb90b500e21e1c3c593b900ea019c8988367273e4c94a0a90f124f2313662686470c8a19048118e0723e61e647ad8c6b18ce4e5c7d986d70db235ea93ccf3100ea3bac611835906a249e49aa81490f4214843cc85552046458c73893f8a6d742b438190270f2e42d403887870f164ee403a80731b324dac13f80a504da3bac6b08cd51cbe1aac82c8ebf19163c9465190dd0a1249ec6b38d4b09ae132c8fe878d23c745943d04f259cbe35848118f6b22be1c0c29085730ad21e348b287a123fa19ec7b78f250eda0a848f18f3699ab358413f87971ed611fc811867b22be1c0ca0a8cf919aa351c688933d1b8e36c43c784c30ada43c426991911a66142479b900d0e763efa99ecd610e0609fc33d941519f2351c66a87971ed611fc8af93b91946142426b84cd09a61e343c791651bf21e8479b8edb2322130c37d4ca39d8a4372688c7971ed615cc803536ba15a1c148138797216a01c43c3878b277201d40398d9922620d9c9cf93251b620c3426184c721e24dac6888ca31b8e1e3a8f2cfbb0a11371e06187970f1643c4a0a8cd71b62131c26183072046464463d93f91e6e0cb47224ca38f2e4e7ca0a8d3319ae4c9479887032772303c8119191197e46bc76e80c327be3cda8d7d325181e3cc438193b9204632fc994878d09921424762900d235e05f265fc7a1257a3b6c269848f0a1146463cb829f05361e648c88f6b0cf616241eb8cbf194534469cf90f1061a36c418393250e0a14842b9878d0ce24ca414d87a11db6356c8fc93450eca36747ea878f23ae030c706819f21f54dae87880751dd6308c1a8935502921e843cc901d1db636749b550ada04e1e5c85a80710f0e4ee403a80731b3244c48568c4d1a22397c3558dc723ca02947038f5b0f1e4cf43c68521286d4cf63c790dd27fa3b146b3933ca3cb01c403980751b3230542908505099213348f2878e982b0d9c98887870f1a191c6268645204650a470391f31eb63926633878f288639226e3cc4d00e21e1c3c593b900ea01cc6cc876b0ec60a846e3827f22be408c79b8f5b0f1e1cec60a4dc78ed61d8c6cc836706d20e4c19f8dc70f1a14842808e2d201a350c7be81729b8f3f5469c87a10e6e1ccc3c791d7201a4d22688d0ad189a35848138797216a01c43c3878b277201d40398d99282a34446e38e071eb631ac633878f2886385c2828e2d1dd233fa70bd00721e215cc6998e1719f23c426e3cd11215a409c3cb90b500e21e1c3c593b900ea01cc6cc8dc70a0214147168ccb19ff31343208e070f323d6c6358c67203a1e3c3b490f109921cdc7648d7ba6461e326e3cd11216a01c43c3941500ea42b462690270f2e01cc0338d99159e23c4290878d242635fc50489c313321e2c290878d229e4f5c9f58a191d56288c82b904d189a31e46098dd3131a26844dd8de1142a3f748248d690c8e35849dc913117be191432090232852)) (q (ReplayFast.packedGroup 6 0x314c78653bf8e061324269878d277e4af2850c04300e23c347768c63214139ce26292d50e0a1bfc73986cd1fb20dbc607827905021e5c9d28deb1e62316438187011eb63f440fc8d9900e207543c38cbf1dc9345e37f870506de303c79884e71d8a1c0468b924d277e494a926d24d21bd39ce3c584c525aa39cc3c68e8f0f421b346fb9164a5d71c1497552d5a5aa1b342628c150f15421e8438eeb2541421e14d80c321514b56262937d215b1e3c366827f04f20a0475d826d1bf21e5c8af8fd10bae019c038902323ce42b2975cd79273e4baa856d2090f0d30566fb91309f5f3ebc3c652538f421cdc9294f8da4be425292dc6e724b531f663e8366a83f409c3cb941f04fe3e32a0fc47d23aa507a7c6c78b1f1a397c60a878d0f2e175c813852b228a0c1c85690f125aa502c3828701264a1e1c79883cb210e012c7be91330f32497c2c49094a10f1e5c72f878d060e42b4a05878721e2421c3cc86172275421e183878d0a564514843811b1d81421e18683070f1a4514843927902fa06749fc878f222248442648f590e76452a856c52b228a1b2c3cc804b2042493c7604f8d8f161e5c2eb90270a5644c48a68f8d215a1acc1b38369286a50e46dc8d951dd936e6722940b0f0d50e60258c7d21bd42b68138f8d0a5644c48a68c150f2e42b4a1c8db928161e1a6dcc799226245343c687970bae45141e593b91c8a36e42c4913b1dda0d9c1b48cf3085644cc7988f9f21be0d1c2749192a15b409c7c6852b2262453480e91d50ec53e362958f8c982b1e2c60a8e5f204e1e5c2eb90ad0a56451418690f128161e1c1e593b925aa1c0c99493250f423b6c6ad848f23f244cc70287991c8a44ec92b8eed086618dc7f587351f9d4b563cb8e5f28161e1c1e590f1228a453496a87991c8a50e42c492191dd94b5680e91d50ec530563c59131204e1e5c2eb90ad0a56453460a86b30d621aac1b383691a7250d4798835925aa3c3ca0587869e1f1e848a283cb1c8a3bb48539133091e403476d87331e1e48843b44c15a2623054a058786a2631c148984c15a04e1e5c2eb852b229a4b543cc861722754b5602590e102e542b6295847d0f163e3481092e3060e45343739329264a3cc492d4f8da28a40848a68e5b22631bfc1b350278f16409c8988f8ca04f409c75d87970bae42b46cc807300e201d43c393b90f164b548618e5f060e0c348788c150a4238b49e68fef0f3216248d78c23213214247629023274142666b084cd1de546be290830d060e397c3cb928d029242548d785092266132484c51af9a660c34806925f1ace34f47be93f9222205f27f7c7970bae42b43c5807321860c1c60a85211b32012c7608fef27413b06762927b0a1246047604fefa04e3aec3cb85d7215a01c43c393b90f16430c96a8e5f21e230540398307061a148471693cd1fde012c7988d990132051c0a4927927f21e3c74b84c9235e34d486a4fef83620d4c05887a102923b6c93c8d5b23f138b66cc85d71c5a1414264878f1c1a408c0be4c15a04e3aec3cb85d72186397c96a90ad00e21e1c3c590f1061a4ee403a8d990f1a30547758fef1ac21c1438193cd26521e8476d8d5b091e47e4702879924ae00cc97081af035a069c9228da9194a19046ce5245a48a4d1292bc7970f0e162467992569c0b012c196918124461e3c7008c0f09a24bba60ac78d061a0c1c03887870f2e0d6404780b1182a381463c4fef8f1a409c75d87970bae430c72f92d5215a01c43c3878b21e20c349dc807500e636648988eeb1fde0db41a987a11db6356c24791f90a0613443c79349070e475a7f7d0270f2e175c8568eeb2186397c96a80710f0e1e2c878830d060e01d4039943506be3fbc3cc8e450b1231e48118f3727423d6c76293810f1d31e672f80710f0e36643cb928d182a486684a8f7d24be44ca7f7c30d060e01c43c38073009630549d08ec524f646043c793819ac23ce477953a1a74e36a260ac099028e052494b8ed6a1871e5c8138ebb0bae42b40388787277201cc6cc913106ce0da438290c30a42405c2828ccb099a30541a887a10c1e38c42aa8edb274130567758d611de5430e8138ebb0f2e175c8568d9900e244c41b3870506d24b5403a878d06b2430c60a8eeaa18734e43d0836726221c146cc876b0ec61cdc86152d5a5aa26649c052d58f2e409c75d85d7215a01c43c3878b25aa3fbc058830d060e1b2c3cc804b0d824d2c03a80731b3244c429092191e62308c0d88c79099a107428490d31d8a40342518da898f33584779514b9a6a403290cc36d264a396c28292191d814e068138ebb0f2e175c85680731412270c038878727721e2c96a830d243a361c50c8fef01620c1c3658afd0f323aac03a8d99159e44c45ef88f10f1a288c909914f2702452c048907920ae35fc9eb8c791ac246748268dd3137226346f089a1142a26d47ee8ccd209228446b49069209635cc6cd9255279a1d749948f31035a069c5f687a124b6472c6ef8edb14fe356c8ef903f23f23e1c97e8e3924ee3bcc33384d707524fb48668e2f0f1d49563c38d610d961e64183804b2696408463d8ec50f1e3ce477952d58f2e409c75d85d7215a1e2c6cc913106ce4b543c685211cb6408296ad0270f2e3aec2eb90ad1b3201cc038878727721b043c5913106ce1c141b48f31270234e41ab8eeb0f42) (ReplayFast.packedGroup 6 0x191c0258c44a7974534856934728161e1c202940501de4de48ac8ceb20421e5c2eb931502fa05cc9d08c950156026c9f1878f27f2437c9e5861518fa4ae29e5d3cb271a1e843cc8ccf25ca38ea9bed14d268e1e2ca02937d01de4de48ac90ad0a0a14047628ceb0f2e4c540be8173192a4e84055809b23ca18549f1878f27f2437c63e8368a7c7303c83851e58a023b146758797262a05f40b98c952042175c9c686730f32407419891e50ed21e3c7ea877327f24f8c8ee514d8f1642b48ac9027229a33ac3cb941f262a029c9d0d3a121b9479678985050a02332c29984d31d8a1da43b38e6f19d61b1437786ed0c7a39043cb8d4b276e505486090970f0e082c019807121354e4620b94289bdb19b46f68ef2a76f4edc2cf8e6ea76f1d9c69d873d276d4ade35492b69a174f843c353fba2be4fea8acd0ad22b21e3c685804b23024e443c593f922614e469c890ad22b21e3c685804b23021e2c97193f901564b7c6458ebe9a174e443cc90730c82174c3659379268e42b48ac878f0e061e2c077940528163d0433a9131273e1e1c1888307061a43c47b887971c1a1ddc685902302fa1e846a38ec502363cb420291e4a0e74d1c8849072a4b7132c2478508a5c7012c8c0927b1c754e463c5939106220a048985391a15a1e2c8ac878f204e11f48a287010f2e507c2eb807327221e84971807101521e1c992913107963cc4183925b2046376c89e8508a72342b48ac878f204e1e5ca0f878b0dfe1c14a0580a90f0e4e44898804b27fd4e462eb90ad204e11f43cc86cb2722408c6dc8de3210d416608c81291a91456637f870522b21e2c82c8311280a0a0468f50598f2e175c8ac878b26f24d1c85680ef01da501479d930d181e1e3499292df20b24f3404e830d271a3dac74b913f0f321d6c0a29401025e012c8788ca902f145668ac90ad204d4bee97d8d4aa2b345643d0878b0e021c0c2a687371f9a48fa988cec50236142291fc6ff215a1e848a287010e0a48fca05941f26221e1c0548509091e450c99251598dfe1e2c8ac847d228a1c0c382930f1cd607e49e9878d1fc64da421a923f1eee1e5c3198ced0bae19f27f1cec502363f8a987c47d0f164c3c8798f3b0f1a3d3c6079165264a3d14186910904fe02a413c80a304da19c4851913f0c8e4c0c731515988fa45642c18f4f03f13f363d084d109a63f32981d303214d3bbe0b9832f1ddd4c468568073283d30ae6ad90249e5b047c08993e8a6cf1e2c08e93669bb73b1472f8307061a38346ed817d0f0e012c24787991db63e5a89ed3f91ace460489e8798999f3f541bb87689c77012c0be8e3b02e544f62e8913d199e4802938c52d0f1614ac188803106d642d40584c618f1614ac01890b522513f8e2908fe2a6cb3cc495e51799db645e2856c6cd215a14ac29685210f161e347ec93651d8a12443c3802700e23a0c630927106d1318685693651d8a1e2c3668fd90a5612443c380271d0601c426f84f10a421e3429684c5221209fc13c828104da1e5c8af8c61268e03b49c68f6b21de1e643238f2d1d6e37e464c8c2b0f1e3c7c6a28c0f1c9531860388f47016e35140d781a918c20dbc98894351bfa31449af8f1ea6cb42b43c586cd1fb214843c6852b0a5a13149b2934701da03bc3ea90ef1e9e40b49cd836706d234e41ac8c0f0f423b0c9048797006242d489452098f0e1e3c3669435262248240258f5b213e43ec1ee92f29eb71e1c9dc85d71e2a3d6c3b48da706921ccc3b7877320fe19cc65184051de53b0e3c5852b004e42d4059539ba05a13149b29347215a03b48778f4f01de1e2c3668fd90a4214b48848279050209b49c687970f324db4025939b1e6e37e43c78c0f06de4c0c9889442a05b13149b29347215a03b487787d501de1e2c3668fd90a421e3429687050e0644c48b292df205a442413c82810f42303c9c687970f1e1e649b68f5b00963b0c84f5365a15a1e2c3668fd90a421e34295852d26ca473c6cc806700e201d40398787282e0d9c1b48d39262250d479883590f423bac6cf91f30f2e00c405881a7035a406479c93ed0cae39d28f9c36906b250a4904804b23e642a48f38e489b3f4c446cf8645067e50849595417a39e36649b280730a0601c43c3807500ce1b34262910904fe0a0413694170f2e3bac90493b922be0a7c02591f32152479c6338c6b0f1e510c72784d125ee43aa8e7d365215a1e2c3668fd90a5614b48e78797214240241b38787286a48240258eed23b64754808847728494286856878b0a56473c3cb9365221209fc8af90a10f0e48249cd8f4ca6cb42b43c586cd1fb214843c6852b0a5a1c14271913122ca4bb4816910904f20a043d0879722be42843c3920900964d947758067053e479c8f98f1ea15b13149be878b215a4b547689009236e1e1c8e787972412012c9cd8eed23b64044a13539b8c8e0ae47a14ed19da211f49cd8f4f03f142b63c592d5215a09fc1408ebb236e1e5c8af879721421e1c90491d51e923d0a856d0ad1da211f493792670f4239ac3c652d5898a4df437f86cd098a4b54975878aa5ab1e2c96a86ff0e0a1b342628fd906de303c2c1847d277e124468b8787004e01c490253bfa5aa1b347ec87050dfe0dbc7988c0f277e13142c182810f2e11f49d28deb18b244243808e7321421e1c90494170096393c28490f51b32))))) (q (q (q (ReplayFast.packedGroup 6 0x3b14290878d0a5a45943cb828100624ce475f8705027638243cc92e30f1e3ce469c8f750f4218f48dc5165a6fa1e2c856924f023a1e1c76285210f1a14b48b2828100624ce475f8705027638249c8879925c61e3c79c8f759a720da43d08f311ee945968568ea126fa1e2c290878d0a5a45943c791751c121e64971918102760d5c9fe8eb9005a026c04c809f010e023c8ea836b239a1d8c070934b182d45d68b2878f22ea1c14750937d0a5a44c497691091dde37e49fd5165a6fa1e2c927811d0f0e175c8ba8ec522ca3ce49c8921d0a9a4f1c71886070ce614b47a993651f5948769be878b249e04743c3916527223b1479c8f1322ea2fb42968bdf0f423edc83590ad26fa1e2c927811f023a1e1c9dc942b0a421e342968353159e270c4cc914f27ae4fac5048a191baa288c82b904d243a26e46f08a151fba41246b4852b11e2484c6e48dff131a26844da8ccd142241a48258d731b3636fc2eb8f531a7247ac95c8b830ce609b47778da51afe457c7378923255a33e47678ac9282a4bf456e86ab1ae23f846a58bc3158a477c6ba8ad91d36362a750c5d700963a82777d1091ddd45969be85210f1a14b438290ad0f16493c08f811d0f0e4ee48ba916522624b7c97687a122123cc41ab938d1dca49ec3cc8e051db545d69be917500961e6436585d31c12408c382914d0f2d45d69be90ad0a5645d49a390c2a2eb4d1c290878d0f1614ac1408031229a45d475f8705026a38243cc91c7053e5004624524fa15a493ca0293158f160c443cb8f451cbe4c5480e940b20424e840be81730f321e1c8788033192a19042c493b91ee247e484a8d3f1ab64d72a02ca09280a493c9128e09215a4df4296878b060e0c443cb9315061a4774523878f17da3d1472f852114461e345ef852b11e2270c6548d410aea29fca0d87a11f6e41ac810902701de3632a0dc78f1e261cdc8dc87690c7a4d2c36286e702f244848f0941b09a238c495a8d4aa8371d548f08e6e9b1b2e0c50489990f16453c9eb92131b9237fc4c689a11376378450a8fdd1d3a40fc7898acf27d628646ea9057209a39b46b48d731b362f0c3cb87630ed243c46c6863d0c8a248c6e78ccd142241a48318e39283634cc30386611de649645ba840525864b1401393ce9a6734cc339541b8f321e2c3c3802700e24f3c84d941b258534cea0a8d3319f2403479c8e6e99431e3c70090d923c24ede26893b71a9535068108df699533d1472f878d1e9e159c607854d1bee38d49a58179195204bc6a04ca9861a32a48fc5225a6fa1e2c1888acf215a270c4cc85210f1a453c9eb93eb143237545119057209a0c1c3cb9315061a47745238e6d1ad214ac47892131b921e3c6ff898d134226ec6f08a151fba3a746b98d9b0e0248744da8ccd142241a48318d71244a3f846504d41987e36aa650d0ad26fa1e2c18383110f2e4c5418691dd0a56328407690269943138c38187010f1e2fb4296878b06222b3c3cb85210f1a2f7c53f8e39158e2b6457a92710986131c2b38ca11706350488493cd26523cc43d08ddf27da4af48d58f1f0cba11147bf4d418f160c443cb830d1e8a397c7b5938d0eb61d443cc90f121b244846a08179065a50048fc8da91ab600cc97d4ca18e0a4cbc13f87a1264a1cdc7988f8927da1b9c3318764a4e31e2c188879721de37dc607875b264a4f34777c27f1ed5493e67590ad249e4df4290878d1dde1e5aa17c6cb0c8250bc3b54eefa052437c98a8eeea6731e2c29580311d7e14b414085210f1a4ce49384c498062312465080b0a49f4df4290878d215a493c704879900964382725c7730ecd49967a78c0f0a9a0da48f592651c96492a962c6070f0e4ee49eb93eb141228646ea9057209a3ac47368fc31b3626ec6f08a151fba3a7481f92251fc218cc32286611cde4b144918b752056346c9678dd91fae45445628ccd20de35d456c8a1120ca419c57a90611ad64be471c8d6ea49f4df429590ad204e44c405590dca80b4df429590ad268e409a870d0e102e545369a3828124e1478e36586411bee36748f1537da15a4df48a694050f16046c6758797262a4e8404d924f1d2e18543c5811b25220d1c7054e9782fa05cc64a93a727f23a5c3c74e0ba572382c86f524fa6fa42b48a693470f16046c6758797262a05f40b98c95274200942eb924f01d6039ca0287d501de45649c6915f1ed619cc3cc864724920cc46f887691faa1dcc3d093d505aa4c129eac78b27aa1e8c0ab91f8a60b1e84a2193050f1e0d3c8ee53cba7b21daa9bed14d26f24d1c8ac90ad0f1603bc07687d5280a039c075937d228a502c3c38807082e101428393cb023e044c9f1878f1f764cdc8848e770f2e0c4401891291d7e36d464581af1e5a1e3488e87a09b6b1e5c0188311221236d4089811f06e20da430493e91ba215541a0901aa7d31e849f48c73191a321c7d190e7188e43da73bd1090c2a181c9ce87a127d20d3c1838368a66f3eeca058787271a1e64025918125c64fe49218d65223a132c3d0834f266e1e5c14080311d7e323473b53378f42175c9dc86731a9639643608ccf26094f8e089811f229a4d1c07680eb280a03bc9bc9159261a3cec607853309aa36b49f1878d0f42490c0a18135028a02740438d391cc64cdc72c8fa9188a4b3481a8d61068246ea622d38d0ce619dc3cc929b0bae) (q (ReplayFast.packedGroup 6 0x44b403c8ff90f0e44349a592a923fe3982886c2990f420e649dc8fd5222a44329a2c27f253e0cac9a28ff9033a069c9a08f65016a0a949a380fb073243bc93a8e64a68b0a649a2530b84fe4a7c1ab8371060e1e2a6ddcdbb1e45312e9a5832d18954c9e3269326a32b1e6432690b0a1130f7c3c3529fa53e1e6aa14c41128514a7e8b2878908ee4a7c3c551a3a3461e3a6cbc0fb03f14a7e38283431d421e648b28789253e4d2c3668d9721121e1c322840f1ff54a7e8b287890c8a4a7a9e8ccf71969469e74091a69bdf2bbc8228def27a22bac8ca930aa7971bbc3cd52718c8a48ec96e879722121cbc8b551e185964782701cf571c8e32747014dff81f203a43d1541b9b1e05e295fd2bf0f1a453c3c54e3b82661e2a7fec64b1ff9478616491ac9b6733d4a0a8cf91b6532be3c786071de6183c6579288a15b3d3c8564cf599e233d43c24ea1a2ca4cec3c44de7a2ca379c3c45433959650ca8face991956424269bc6cb0f32046c94793771cd134b6023878708e2455268cc52d24d30c44934532ba6561e6268dcd1b1a2a346489787a10db63e249cc87970bae3e046968d371ce24ae479790f1269647d433086670c1e19943298cfb1aca3a847698ff50f1e363c63d4ea19a36345468c912f0f4247d436d8f89273234dc7c08d2d1ce244243cb85d725723cbc878934b1e02194c7798ea11aca345463d91e102ed39c63cb85d7282947c676d86e923e1493e7a785550a9a45b43c650fd81560da27b7c78b065e0cac70450658a424192989c78b1eae38249fe931306d1446e136911a9b8b37143c550cd89a643326e2cf5724f636a2978d10904da09e49788ed8a03f175c3cd4d1d8b1e347480f5139845e44e2764c79b0bae12342498ec91b8a3ca47b74ecd8f1a021c974c78d1a923d5c9744e0986ae3822820c307061a4c5693d8e0e9ad71c141a185009dc31e5c137824303f63b82974c19325d141963828343286d4cfe89f8f3f267d40ee1a18504a2af455c81d503395de40ec822906f206641945c38d6b262a4102730cedb21e2397c68253dd86ae4f728b2d1650f35409e7188ef30ce54fd63c3812327e94df68b2879aa01f403c3c55315a08635bc5754e09a4f6341273cd109050239e2856cc0f1c0545968b290ad0f16046c704931526fa14ac8569165204e03bc9a380730f16046c290878d0a5a38241a18e610f1e3b3494890fc9c134df43c590ad22ca046c27c85210f1a38243cc804b249e1e3c73893f921c1493e856937d22ca13e4704879900961e2c08d852d0a561484813934701da3b34183830d274e493c3d0854d21de38eca0d524f8f1a0d4c927836d032e3b5c04d8da8a49f02ac6d44ecd81da4d1c3c68ecd21de3d3c607836906de02740cb8f02a2cb4df4296878b22ca0c1c85683110f2e3a849278dff022647e41958c7b0f1e047c0bb911902ce05a464f8c9b193a05247a2811d0f0e3b14290878d0a56409c9a380ef01da1f54075927127223ce49e58799057242941cc836306be02cc7908fc71ac2311c7798d47218a195c33953cb8d9619049e552718f1e138c3a992710ace43626ffd0ad26fa1e2c8b283110f2e3a84927811323f20c1c7a28e5f0a421e342958dff0f1e31ec8c090272696323c6488799268e03bc97f864124564dd26ffcbed26fa148451190ad138626643c5878d229e4f5c9f58a091432415c927811322ca47e475389b91bc228547ee9049023a1e1c18887972772359c1838f451cbe047c762852b11e2484c6e48dff131a26844da8ccd142241a48258d7323c638249c88f390f322bf46df92e3065a291c8318d711ad2153439b93c70c0e505465092229ad34df429690ad0f16493c089916523f2470c1888acf13862664290878d229e4f5c9f58a09143237545119057209a3a9c4dc8de1142a3f748248d691b362f0c08f8bdf0a561e847db918520d635d481380ef01da2e0c53f92f4a3c7478c9be878b22ca0c4485685210f1a493c08991f9023a1e1c3cb93b9023e4c949948f310f423b9439b8edb26ea38143cc51e397da1e2c856924f023a1e1c8b283110f2e4ee408991f91ace0c1c7a28e5f1d8a4424a0a91e31c124e4479c879925c6291c9db8d7ea3c72fb49be878b22ca0c1c856870309c6478c3cc8d7f25c6291a6bfd37d0a5a42b43c5924f022645948fc8799065a148451189c313321e348a793d727d6282450c90571d4e26e46f08a151fba412429588f1242637246ff898d134226d46668a1120d2412c6b983110f2e09b408e82791afe09fc884915f12463b3c97e8d71207641bc8328b83159e37548268d691b361e1c9dc8bc317be416c7f28737245a488a7f2c7a11f6e3f94961906aa3c709fc88485210f1a1e2c8f18573271945969be852d0f1614ac85691650f2e0a049cc90270faa31828b2d165249e4ce43c790ad1d424df43c5811f0a421e34296852b204e37e49ed836706d23ea41ab8e0d02ed37e607793471d4244246fc8ef922be3cda99cc78b249e04743c3916526724e447628f39215a3a849be85210f1a14b42958f75204e442413f827904da4d1c3ea907301563be48af8eef213e1e649fe875924ca3c5464c8fa102d243aa99cc75f267145d604f8eb8a45b044c08f854d1c0244840df922d02c6490a99cd37d0a5642b48989027268e3bba8b2d37d0f1642b4927811d0f0e) (ReplayFast.packedGroup 6 0x39ac3cd8e65061a31d47a292f106da3614290878d06a63cc4708878b0a5645948608da91eae06bc88b8c9d016643bc7288d99098a198c8e281789b0b14843c6878b22ca1e2468c87971b0a1e6c7328f4525e20db41a98f31061a31d47088da91eae445c1be8e510f1e343c21c8ef31db14bc68b2878904fe4bc2732c78b1a321e5c8b28e650f1131d68b287890f1634643cb8c75061a399697683670bae4bc263ad0c118ea445c87784c51cc931d63c58d190f2e175c290878d0f164ac463a8d5b004e1e1c8b287891a321e5c7358e111e0e124426f84971db64cfc2b39315224205ea99fc78b0a421e34860933e9e0f45943c485210f1a1e2c68c8d850f2e39ac01980270f0e4ac46ad8c751e0e38448608d231db636cc99fd0ef1c6a4cfc72f827906cd36ce290878d0f164ac463a80270f0e45943c4937b006634643cb8567098a1bb498a8db30f1e10e46e6858d1f16424c229861928420db49978f889a471e2c013878722ca1e249bd80330a421e3468c87971cd64304364858f1a4634746c48d8f08a6186465c942106da4cbc89693bb21dd3c1e3cb878b1e0e3984358858f23fe401c6798707098a4c5496452b1a3f24ac46a44e6b8f164d2c1958333065e4aa47ab87990f3639ac6d4802726621e1c783c48f092e3982735d37b1b5136163c585210f1a45943c48d8525da0c341838e6b06560ccc3cc8dc526f63b7a735c52b1b0a09fc1b6878b0a421e348b287891cd6363c7918d9926f602cc0d78da89cd71e2c6c285210f1a4bb413f836d0f3639ac18690c1254e159c89686cd1b614a9e87784c502e539ae7a2878aa25b4f740ba4d858f1634643cb8d850bae1e6a6c2c78b1a321e5c8b287890f3619148718403284133066608d130a6a3612948c60f1ed548ae30792af99d61e5a725c4c50f354d06290930b22ca1e2423b929f21821e349a084f909ee1e2c68c87971c9643bc3c48477253e4b6c74c91350ed64abc338922b1cbe4a4289acd8f269612cc89a4e4ba53e1e2c68c879709ee13e46be930b22ca1e2423b92db2476392c7b2854d0f1211dc871912d1e9e01fc7fc9115234548c614e8398a6831e3494f930b0f420d4c1b68ebb24da1e5c3cd85d72147459485187889afb09b46be51b39ed61e6a860c5770ad615d429090c123664d048b28788a6831e3407d878b06221e5c9a090110f360c1c8b28e3f24621e6473581f9254e1e8483a878f1e0e32f47bc93770f16501c3c393b923da3e540bb832d24f53c1e0fc90751cd61e849538e3f0f320c443cb934120221e6c1838e5f0e06192c7838ffb0ed63d1419981770d8a47b471a4cbd8f1e32f4944863b1a8d46ce3c590c106221e5c1838e5f0aee15d47a28e21269645948d992db20261e247fa918f0c0e183c6c78dcd18f61e3a794d34b0f360c1c1868d491ab63ca48204cbd8f1e32f465b90cc9db319cc32b878f1db23a2c9d153418f3609fc75d92db1ed548c672f8f452025443618887970f361b442e88db0a18314ac290878d0a5a15dc2b5857521824432a10cf6b0c1e483a923c2a9053a48ec7b592471a8950be2019011082a03ec90750cd9b9a4332886d2db22ca1e241b383690f1634e43d0910d071a0d04382911b285e03ec808942124621e6aa10c7890f164044871923525a250843c3876b1e0a41d40d391a2a46342c46c7836707261e2c77e878727b64c743cc542fa2ca0d9c1b48d390f424434382879b285e1e64918937727b70d9c1c9833f0f1634e43d0870506d238248c0817727b61dac7c486c523d948c63cd878b246a4b443c3876b004e3684918510d8f160d5c382879b25b63c1e75087990ec63d0c8dc878f26ee3c1c94750c18aee430496dd16525b54306140879704fe3aec7b5879aa13b4c6c93f51b3a2ca1e248af879aa67f3d3c2a69115222e1e3c83c933ea5e311dc75d8e111db24bc4201837f222a1e3c9d1ccbd196e10e4866537d8f324dec9984fcb9e9e303c7e54e25804e04740aa525fa4be4a34013937b0f0e0f7c01887970b12389499884fd26fa19348688cb90f3600c43cb85d11fe24e8c6898e42a4bf4dec99880310f2e009c3c3858907be4a3494f92ed0f36397c2e890950d9619342e1925f21e14c6e1ef931aa3d30f948404d938582364a8abc2b31a8941be3c48d470c6a4a22828cc1328323ab44dc8de1131a26844da8ccd142e3f748288a21142641bc9099156a7cb1e3c524916727c94c26382838d26114c5e2e99316a2fb45f43c45409a8121e3a6c3cdc928323ab44dc8de1142a3f7474e903f131a26844da8ccd142241a48318e39158e361c50c90571cda3f0c7558e9f1d622b2c82394331fc247a48d99053213945f66e6917c99af335c86053458a9a160a990cc411b5d4c2e985811b0f154bbe7a781ad25dd4fde3c490d1236346c46e652fda0c64bf452493f71d9d4dbe61d91f8a6e338347ca531d8f12193498e4df59d4e37d48fc530b8a5a4c2a977d0ef268e02c2985c78b253e4bb4985879b25de4dc47ca86cd1fb14dc63cc84f91d414cb63cc864d26594bbe94f92ed061a3e146408e0d0f1e303c977937123f14bbe0af92eea6e34a7c7c292ed061a3204706878f181e05a4977c4e50a424bbc9b8530ba61614843c6530ba53e4c2c295852d09e613e43c58f8525da4dbc99793211e620c343d0879b0f2e4d146a48d5b030a))) (q (q (ReplayFast.packedGroup 6 0x437c75f8ec5006600c49bd93310f2e1e6415483330f36131498a9181241646b49e4821d1ed14fb63c5852b1e063eb413f85210f1a43049f6802725de399419f852b04fe14843c6878b1a3236447818fad1ea61e8474193ed004e446c1a08f331a8a0dfc29590c11c1a42d47d380b10a9a32ca9f6ce830f1639947818f530f4214843c68d911a320cfc8b2878921824fb4706927b06fa44947d3854d08ee43ba892d1650f1243047a7847721dd3ae67408f22a7db3a0c3c58e651e063d4c3d0852b0a421e347d6827f067e43049f68eb903563d5c89280b1268e43bc2a69408a24b4d043c391250a421e343c58e65067e3d5c7818fad035645943c4840f0e0a140c7418f311ea600c43cb879b18eb1e84a0484d118ea3b9275ccf0321bd4fb69a091650f121e1c2078e650e0a449428185210f1a3c0c7d68d91068241e40d6837f0f1639947818fad1e623d4c3d085210f1a364468c833f218238349a193ed0cd63aea892c78b1cca3c0c6c885210f1a346419f8ec50922437c7ddc12f1f36383a741c78b0a5639947818fad0a421e346c8827f0e0a45943c481a3034e3a0c9bd93491d8a437a741ce8301663b146cc93489e0736449a085210f1a1e2c7328d19067e1c148b287891cbe0c443cb8f031f7606348fc8ec9224a3ae495d910d0f0e1e64706811d008e05fa75cc3110f2e397c3c6818d23f23b248928e0d1d713b260c692751c1a3e6c75cc17b1ece3b143c3840f26913c0e8b2878921823c0c7a7847721de49d46c885210f1a1e2c7328d19067e45943c48eb9262a37149fc833326f6363c75987989d7315cc6c88e65068214843c68f031e9e3ae483c837f1d92023c99a81e30f161e6c18887971a3245943c48c8f0656047463d87871b1e103c9968f2304423a048804eb99cca0d7c6c885210f1a14ac3c58d1904fe0cfc8608eb9028a051c7ab80b1268e43bc93a93849d9314843c68d911e0607940f191650a561e2c7328705067e0d0468c835f1d921e8404690790352317463282bf058643fc6a48d5b1e5e383493d90f91b524fe401692d69e5f1e6c72f84c51e8a3cbc83d8db0a1ff36442958e65068214843c6907906fe3c0c7a791650f161c1419f8d1906be3b243cd87a11c1a0cac86390ff0e6e1b847a54f038a421e2c732833f06821e346c8835f1e0636ac83c8145026a3d5c1bf8c8f18ba058c0e84c8f9b2214ac73283410a421e3483c837f266a45943c58705067e34641af8ec90f4209fc3c48c8f1c3a404416f847718d244041108c9f2272324c3cc8c21272605e2634c37f18d2364a70ecd911cca0d04290878d20f20dfc07c91391b27058c19590fe991f1e6c72f86e1191e3d147978e0e9d931e6c18887971cbe09fc3c6837703ce3b240469335010e023c04590791ec2364c1d386e11c3a36ac0a281351eae391c64b8c8f066e032c79e8dff1e8a0b7c7978c2102f1387613f8789031a47e419c8c97066e3a040658dff20224242764c78d03ce0ddc75c913f1e0605140a3818f01663d846cc83a72692323c707879b098a3b226c8cd911cca0e4c1ca878f268214843c6878b1a3209fc19f870522ca1e2470e80e90f364ccc3b086cd0d961e647e5856726a21e1c20790b11ff6444c9ed817302ee140c1af927b028a44640b38c9f09aa429476b808d27913f2e6c8878f0a5609fc7328341067e1e2c290878d218243bc75d8f4f181e3f2c3d08c271f5a021c763814701654cce732838d0f1e14843c6878b1a320d0419f933306be3ed42b3854d215a3f2c7c187a106763b327dad0c1268214843c5878d22ca14ac3c78e651b220e4c1c6827f06821c1487792751f6a4b6c3b58737245e1e1c0138f331ece4f3c7b08c9b264548be3c4840f1de248bc8585247a226140a9a8c0471df53ed63d0873725b61daa999ce650f1e1c147a987a10e6e4b6c3b54e1d8f3645943c4934104fe1e2c8088d911cca0e4c3c787051c3a4b6c85890e30ed648be889922e9c3b45943c4827f0f1640446c8878f0a421e343b086cd0d9642c43cc8d8f1c3a3eb460793da9c3b36448b2878904fe1e2c80887612162363c3668e65072638740a481729c3b36448b287890a5609fc3c590110ec242c46c78e65072a1b2c3cc86cd072614843c68d1906820cfc058808d011641e46e281770442059c88c8e1c9b23459423b87889f9715347e58d9126653cce0438f329afb1e24871863f20dd346618383571f593aee2a690ee9ccb14843c68e650f420d4c75d836c9ccb399475dc79b22ca1e2413f8ebb0f1634648af87969ccb45943c484771cca1e2c1b3879b06da0c3472f8d190f2e14843c6852b1afa3ed48b290c126a2491c3c38027023a4f3c6d4832b035e02cc6cc83990f123e6477d5351a1de4d447a7854d27ba0e6463190fa9ccb39943c5879b06da14843c6852b1afa34647da9165248e1e1c013811d1b5206bc7998f190165491e3cb9247265a1e22923c3330732191c15992469ccb459423b87889f6b1e2c29091650f123ed43d084771cc93ed63c6835306ea0dcc6be8fb506da3c84186830704f24ba46a24faba3f23eaa732c79b1cca4bc48b2878b1cd604743c3811f0226384486085210f1a4ac41b68373222e0df464e832b1e6243bc728878f098a195c7548d8f02ed39963cd878b1e8a399263ad3b91db539ae3c591650f1214843c68d190f2e) (ReplayFast.packedGroup 6 0x14845118a0913321e2c3c6914f27ae4594490852b11e2484c6e49419131a26844dd93e71432415c8b389b51bca28547ee90491f86399496d878908ee2fb4755904d1d622f7c72f8311061a3d1471f8df70f2e2b3c71a90130f322bf43628d9b19a6270c6668a1120d2412c97e903f1c7250cc5638fe115b22bd482e8eaf1b220d7c1a98359181e1e848d585590eee1dbc76d923b0ece356c27a8fab216247d48e18aef208a415482f8b891fbe410c5758ad51ade2b049f28fc91d9e0f646c1878720a6081c03d8d5c9b2339943c58de70ace37dc3628e5f1e8a38d41868f4f25b6364438293090ece3c243b78c2a9b233bbc1b64eaf9786377ca1587791d5d379e86085210f1a459473292db0f1211dc6f38d9106a6079c8704eefa5b645943c4847705023bbc3cb50e18f161e343c490e12162438c98e8d8f096a1c1498487630ece4d2c29f817302ee444c8b6811f02c64d2492150e18f1613d420787630f0e4d2c25b93e1023a490298ec78b0f1a42c46c784b5280e1e1c98e879923024fe487093fd06d6047c04f913e9b2343046f392db22ca1e2423b878b0a421e346c8870509ea42c46c784b5280e1e1c98e879923024fe487093fd023e044c0a18e0922ea3eaa6c8ce650f424d04290878d22ca4b6c3b187670e6a12dc9a592db0f1211dc6c88797285242c491c84151de638c49e5934ca8531e2423b92db1b1e444ca038787081e3bc4a1485030f3632ec2eb8ef31c624d326c8c78b0f120c44018936727fa1e1c0b1840f238a05da732d3410f1645943c490c11cca1c1419f8d9108ee30947a793990f2e446c1838f450f364a4487792751d961e84a1d878f1c1a4b6c7fa91731b1e3b140be543b8a421e2c3c69165223630947a787891b2211dc3cd93990f2e4a447a28e6506be50ec96d9186a8771e2423b81c125b648ec7a0943b1da53b2e290878b0f1a459488d8c251e9e1e246c884770f364e643cb92911e8a079c96d91878f1e1e2491d8f41204e3b4c6e684e11a1a3a3288dd3990f2e45943c48d9108ee446c95c92db1d21446e6128f4f218245943c48477268243bc290878d1cca446c9cc879706820cfc382878b06ae067c0d58ebf21be00cc013937b230e3b147658f390f320ccc725931502c60df48c090c71b1e3ae29cccc250f1614843c69399062200c40d58ebe984b45943c484771cca0cfc290878b0f1a430461290ef201e1e5c9cc83110062303c9d5940903463afa9d5c78b0f2e00c43c68f571d7d403e8b287891b2211dc80792910f35403e290878d201e4eac1a99270a2e71e2491d86531c62195c74591730a054e763c4847725b64e7432b923aa4e336443d091651cca1c149a092710c0e4e763c48477273a100c2818cbb212149c63cd91650f1236448af53aba01e4eac3cd85d71b224ae485153ab984a43048b287891b2211dc9a090ef1cca0d0419f87050f16148472f835f1e8a37dc71a93ab18ee445c812877724e14eae3cd878d1eae47e49d58f2b1b56356c88a8503186a310c7848d99081e4dec3638eb70f31403e61290c122ca1e2423b90ef1cca0d0419f878b0a42403c72f835f1e8a37dc71a879b1a4a34148fc93ab1ab644547844d05984a43048b287891b2211dc8778e65067e1e2c63b9117204a1ddc938500fa01e309486091650f1211dc87785210f1a45943c48e6509de3b146c88477067e341419592db1d2242c495c8d8f27ba05e2612d1650f12364423b8e650f1614843c68c2527321e5c7b78ec509de40a49be92b925b63a429bec78908ee1e347a2879b25224df41c483331f361e648b68643204f3d0494452918c7e4a429bed1131d313dbe6128e65067e1c143c585210f1a45943c48f6f060e49d49be90271d9249040a28daaa6fb0cac199937d1b89409e7b7878b0f3636447a2856722ca1e2423b90c1204e1e643218ff51b1e4c6c95350278f1e4d043c58f6f0f3649d46c88f451cca0d8c2958c2527321e5c1a0833f0e0a14843c691650f12409c28184d31e1641e46b08ef322bd409e23b8d990806103c20a937b01661e1c83c811d1ac236a498090271c053dbe3c58c2527321e5c8b287891b2211dc95c92db1d2130962b391650f12399419f870526821e2c290878d06be3094013937b0f0e461c7b793491e721e34a0493129edf0d5c76284911c1a3dbc0bd5187a68214843c5878d22ca1e2473280270f0e0d5c1af856708ee1c143c78f391d8a437c96d91869e731e2c013878700621e5c3c4937b06a61e8423b85031e721344872879b1db61b9c8ff4c25a68214843c5878d22ca14ac3c48e6506a61e841af83610ace11dc19f870521ba3afc76281a3035e3d5c0598d990a0630943c784d109a64f843c390e50f361b9c8f88f74a1cb1e8479890e51f12195c29b8d7c984b0d4c1ab835906be1e2423b8341067e30926c8ce6506820cfc38293410f1614ac290878d22ca1e2413f8d191b223c0c7a98fad22364fb42b98567254a4cc486e8ebf1d8a068c0d78f57016636642818c259b320df43d08e0d1ede50240e8853b0a7230947c48edf1a8a385490d53318f1a0cfc9528f310e0a1e2c01387872662437c68281a318ea12447dd4c75804e1e1c018879726f6140c63a879aa663009c3c380310f2e4dec19f87050f1a3b149a4850326621e64199879b098a31d498a52a5a54a1e2c0f181e50356)) (q (ReplayFast.packedGroup 6 0x4ee43cd50d5a53e0dc29deccf5124138d667a87889f1b3e348785011990a36a461d8f9aa02700a4059500783a607e2819d3af04fe40cc382836d1ada4bb49cf879b19ea1e2480390b720261e2c93487970c8a33d43c4857920221e2c71a84c709861c1487190b11956363ca03878726564ef43b290d527fe1e3a9decd8f0666415c15493bd0731435667a878908723cc40fc91a120ea14dc7e090d52466329c9a69391198940ce9d7878b206609fc67a87891b620d9c322878f03f233d43c487630ed641d43c692ad20ca42da6d8c78b0f3633d43c48e5f1b6242dc80985791cca404475e92db21621d8c6c790571a4f501c3c3503383f209fc3cd8cf50f12074c3c6903325da35b472f878b061a3d1480390b7202615e469390111d7a4b6c70691c4a06740cc67a87890c8a1d8a819c1f903a61e3413f879b19ea1e241a18393216e40cc693901719963b143c58ceb0f2e175c900849327724904685520183aa1e843cd9201226e4e0c6fd51f799ea1e248fb8d82a34b46943d0535b9faa0ddc3b25179a2f21e8289bd1370f354d1686d93449b7736ec3c852d38f22075485c4de59bc237944e192d31369463e0239406a02303ec6f390110f1545a68b48786a2cb4b6c8b2508ba11605ca8b2cecf08e245948a290b1231e4fbc3cb8d8f0f164d9c75e8787251e415c3b1518f9d9e463c73f935b1e9e365a8c7d2db1d9e1e2c75e90db231e3a843b18799269634b40b9518f9d9e1e2c75e90db0f16459498c8d8f20ae4e840138786990b43746428da89c4f077485c53f58ba6190ca1790b0a06740443c55003a09a4b449a586c50d821b2c3cc900321724d1c826879101f640cc32291770f2e14943c6878b27ea389c0ec907523424a1c8c7878f0f4244bc3c3843f231245047fd93b31aa5400e82690030f213f9e7ab878d1e9e3f9c2aa903125c940ee382903aa0e30d4c7909070a5273ff49494e1f8c8e387a80bd29f202d50fe26a943ea21f38448874dd78aa615646eb4cd39bce44c2972cf571a921e347f392e49b3b0a046ce4de7a212379a8d5d1650f1240448848de69a734d043d04de7a2ca1e24140827f22be1e5a9b7d36f21b933d68b2879101da459485b53f5a7ea45943c84ee1958e3b8275dcec519d536762eb8796997b32f43c44e7984fe39e26ddd0db1b7531c67ea87669b6f19143b1508fa2ca1e24322908e9e2f1e3c78b8db6a42f50cc90b515ba09a456a8d8c43f23613abe757879aa3731b348dc4c4b8656312a856c54d2159453e8a78786a86f4134a1b53cfa79e1e2a9adcecf26b531be6378c70a7231c0c9c851f5a2ca47d274cd1651d31349e2948e649a6b34d4693541185020d9a8cec9991d594ab607d90109f7305a47dc53f5a2ca03b485b50338f1203b43c49165216d3a9e75391c32065332e2808ccb0a094a4e212842721c547168e2817ca28b10248a252fd8086011c3c4933b0f313d0e182830b1c1946e69a586cb1c261e628a2d1450f113bbe36086c51a9549b6936836d0f2e18649b6503d8c2a3a426ddcecf1cfd3ee60af8fb8989f051c9bd8dad0a09436e262879a9a0741347ab8d02a1a741348698faf21b6133c7a78c4ea33318e43c38e57233236ea767c52f1cc9360e8088500a02b1e2c96d87630e0a40549348796a02b1e2c7ec92db0ec61c143cd85d725da19c480a90129c6b1cb4732504d8a5a399282bd34f1b93363c1ee8172a42719148bd53d7921245bc48351b1a33246c28a7c20700f6426a6a8c02d01f201041238d50a68309fc9944e659cca2fb48608a7f268228244cc878b0a421e348a793d722ca248429588f124263724a0c898d134226ec9f38a191d56288c82b904d1d621e245ef92db1c6a1e3c523921f1cda360c7e18ecf207a379450a8fdd1d3a40fc5659433208e3bbc3cd8bc323721e847db906b26521d8c3b38f431d421b1439e89c30f322bf46669377142241a497e8e39158e3b849498d99081e4dec745878727ea02cc08e942b24c6426c6ba8797159e081c956907915824674a085293a2ca1e249a085210f1a399496d84771c6a3bbc3cd878f23721e849948f431d421e649bb87632696438c94985031d8a05ca8dcc78f1cca4b6c8b2878908ee43042a691b90e6e367475d84f50e0632f437386ef0cae33d433e4eef9dde1e6a71ac79b0a421e347778e351bce34e43d04de79c6a3bbc6f391671cca4b6c8b2878908ee2fb49a0878b0a421e348a7852b242626644788a23141224845ef90c114fe46ac2a68a4919a61c143b38f430eea1dcc4e19309170619d491d929b0f2e377c01893f11b0d4c268608a7f22ca1e249a08a090a42288c295878d0f16399496d8cd30e0a3d0c4e18de70a9a3a843cc93770ece1dcc39a87750ec64d2c9848e351dde3d3c23b8bed17be0da48248c5518ae3c9c16e90112096438a824c35913321e2c8a793d7124223c49098dc9283226344d089bb27ce286482b9167136a379450a8fdd20923f0c5248e9d207e50cc3c48ccd142241a497e8e39158e3b8457a8afd0f323aac8268eb11596411c7f090531b063b3c9f28d6f234e35148ce8def1bbd469e3c4818f1e66469c77f4ee195b62b649288ac0a0971e2c1ac904b0f2e00c475f8ee103463a0477f504b8bae4d347798cbb0876140c7628eff0346437a669ce351dde0d9a71aceef1bce159c8608a7f2682) (ReplayFast.packedGroup 6 0x33d471a8ecf1b76459437f8ec50f1633ac3cb827f274239fc3cd90150e061c1465e8f97228a11c49769325273e0c347988c0f0f1e394c21a91950f0e4cb479f8173222645547918cb50ea23ff47198d010f1a425c99486eb1ee53cfe71a8cf50fb636ec8b28703197a4d2c19691f91e7e1e849a08c4aa32b38d467a8ec519d61e5c3cd8703228a46548dc81732802312e3c68f771ffa312c9494e539d8a1e2c675879709ce1e6c380914507964a3421487871b5246540b9940123261e329d0ccbd1e9e365a80ace351b7611c48a291650dfe3a6425d9014a2cb38d48b2879a997b38d465e91650f3532f665e91311bce1e6a65ec78b1c6a11c4767858321b6451418887970f3632f49968787004e465408e93a0997b38d4767847121e63e5c3cd83110f2e457c2c1830d060e436c8a28cbd228a394c3c38027232a04749d04e538dfe45141e580fb1b2e10d4819874f1ca531ee37f830d060e38347ca927b01f60cb4819875b18f532f671a8703197a38347ca927b262240048c04f979f2e442430b879722620c443c54f979c6a45943cd4cbd99ea1e3c94487511979465667a8e351b1e011c8ca4c4b9a261d92a00ce3526961e2c08e80271b524d049e794010f42312c3cc876f1f2d36ee71a8ecf228a11c43c593b11b7643cc7a78ebf20760cfc72d943f1b5a1e3ca048fe71ac6402c86f4dad99ea3d3c2a5854d181e36b4298878d1eae380c791832b28353afe71a93b11b763b3c23890f30f161e6c75f8c0f227e379c1b8513f99ea38d4607854b1e9e45147678471061a0c1c89f8c770656445c8568c7f24d605e46c790b10ebe4592935d311028a36b289fc78d1b8a028489f4ebf9c6a4ec46dd8ecf08e243cc3c5878f1d7e0c34183900b1f320cac7f38d629f333e64935931499e738d467a87870f2e0f7c98f85890ba233cc8cc500b9c6a0c341838e0d06221e5c72f91450066052401392411f2a402c3c3934b269e1e647de93590b123e3275fce3527623b3c23890f30f161e6c8a28ebf006202b43cb837106ce1acc798861f22621cc275fcf4f0f163afc86e9311023e50fca048fe6a76343049d893671dbe49cc889878b1b6242743cc8e350dfe50b475e90571cb949ce9d893671d3136c66d893b126ce44243c590c11af2396c6754edf9b624ec49b391090f16430476f8d791cb633aa76fce3508ee38d467a83330f320cac1978db127624d9c3c590c11dbe363c0b8816f216249cc9c38ce50c723e743c693d122b6434c7f3915321ad3b7e71a8cf527624d9c19987991dbe19348584edf9c6a1e2c9a7931b07ca1e1c01593a0a6cf38d420793670f0d4ec671a8cf51b6244243c590c10f2e4ec476f93a7081e4ab46538787102a181c3cd938f1bd63fd46c78efaa74f3b7c3cb878b1b624ec488493a7226a443c382872b0ebe1d4c1b38d6d061a33a43038fd918f63312887d3a71dbe1e5c3c593b11c6a33d48608ebd25b642c46c7817321b6160a89accf50f161e5c76f93a70eba4ec486087610b0638dc89a90b0a74f11dc71a4edf994e38d419987990f360cac9a5878b1b62442476f840f255a4dec3c38d63023a4f847ec93a71b1e317a76fce351dbe443c199879725524d2c9ff8e450f0d4ffe71a832b27fe1e2c8608ebd0f2e4aa49a5802727c240446b18e5f23f230e46ad8ccf226e1e8276fccf51c6a0ccc3cc8edf0f2e36c421f84391de5443e67a8e3506661e6476f879725520cac1978db10f1644243828ce90e564e7c6b6927b221e37346818da90066009c7bd8cf2a21f33d471a832b0f1636c488487970e561c146b6927b06ce47e49cf917f19d20ccc3cc8edf25524d2c9d893ff221e39048b7510f8f1e356c3cd910f226e47249f9509da13a38d29d8ce350ae215bc8d08db10c2a20546cb93b126960ccc710879b0f324f848448c5ea76346846cb8db122124b6c67a8e350ae21e2c8608ff51b1e444c9d88705202e3af49bd817321ba12ec7ec53b18ae215bc1b38d6d1bba0c346fb878f097631ea9e8ccf527a136c66d887050f161e6c9d893170f2e1bfc93453b1a76236c298bce3508ee4c5a9d8c0fb0dfe1d748195317a6da38d26d8ce3508ee33d471a878b21823af46d880270f0e415c98b92db21614c5e9bd8e349b6338d43c590c11d7a1e6c86e8e5f19d61e5c6d88d99081e1e1c85f93171ed618d49d887991d1619cc023936199f24d8285fce3504fe4ab26d8ccf51c6a1e2c8608ebd0f3636c485f91a11dee4e846c792db216136c671a878b21823af4675879726da1e6a662ccf51c6a1e3c9448dcd09d63a328bfd1090e0a3cc4390836c98f733d471a8c7b1c1e363c3db917f21613e6671a8e0d18f63d9c8bf8f989c6f33d485891130a0142fe07d81f8a2af0e649189156990305748128c811c19317e71a8cf50c86174c7fa4f059e0a4dfc62f8f1a994f11dc71a500b8bae1e6a794d29f0339345694f92ec9ac71e2c6d48ebf060e49ea9ffc70127fd3a8e71a8ce119c63a8a9fecdb71c69333e3c781d5199e3e9a9ffc78b27fe1e5c3c793fd24f6358c68a90dd1e52397c3cd8e0d27721e1c8058ca70ec64b6c903500ba01605fc85f85871c6d329e71a90dd1cbe0ccc95487990b0e42fc24993a11b1e190c84053fd9c6a1e2c6428307023a4ff43c3878d081e47ba9ffd3ff0f2d48ce71a90571d314ffe3c580270f0e)))) (q (q (ReplayFast.packedGroup 6 0x42da746ce350f4241d48d0878f21b23a342848cc91fd2373476d8cfb1dcd4b0671a934725814a1671a86451c6a33d49428343067e1c149d88e69220a384485c93471c3e047463992d303a638343d0878d187219c48848c3d02fe45a46c7879927ea1e6a61eccf51c6a4ec4882934718e64b4c3d08e691c3e30e433891091c224a1419f8e0d004e04741a0934b06660e247cd879b0f3230f4a179373215e42046739011271131ce70f80270f3631cc7a28ce898e738d467a928506861e3c70f811d18e6009c38293b11cd242e48d09105268e327c6cc8403082a483c3d081d90f1a13247138333008e4a1c930916909521e5c86c90f51a26373465790dd0cf2397c9b04e279c6a33d43c79285193e0d0420a93b1217244149a38e690806483c3d08e271b32387c08e8c73004e03dc7088c2f0f324c8484e8ff4987b38d43cc93b1220a4d1c85c8c2f1c2203dc94283411c3e04740138c73193e366420184151cd2483c3d08e27264230f475a927d23d23d9a61ecc3d1b514c8667a8e350f324d2c1c883891f364c84859917d1eda42042208d5f24fa3ad484d8c11001e00346a287a3045a465a64fccf51c3e4ec488293472162363c64f87992726501a64fccf51c6a4ec48829347250a0d0c87184392162387c08e87051cd242e419991130a0613243c681d90f4219c4915920e9c3f38d467a9285276239a48828e11268e1e1c207923518e6044c93d8f9b1c3e1e3c858931f1b1e05dc64f90a5204e19c43078797072a32c2852d29b072a429270fce350f0e4ec48829347250a103c38290b903a6387c3c64c739c6a33d49d89105268e103c82b90b0a50b33d471a928506664ec46398e112172468488293471fd61e1c207923521623fec82b81772462047c93d8e0d1ace05a43c7879b21b21344264878d03b2346c6a58eef0e021daa7f5ce35250a0ccc9d88e6918e642e48d09105268e04740239287187205fc7f587a125a607643c7878d095213247f690d924623d047454feb99ea38d463993b1220a4d1c7f586711e823fd48848e8b096a12ec9188df722621daa61cc0271e8a33a43cd528599ea4ec47348c73220a4d1c3cc9285263e3fd467a8787004e04749d88e69250a384488293471b1e42749b98f9b0f36057461c8c410f1e38946d7938d1e820c446cc87970c1e4a22990cd8f26424dca639c6451c69384671a8645276239a47088307220a4d1c639836f06e240f48e84c73a76239a4708830718e644149a38c8b19121e6c63686711d224a6c6ce90e70f2d31b688483670c2a1e5c0188d62a1cf00c48734e119c6a4ec488293470e0a38443c3840f18da1e3c67090b903a61e3470fccf51c6a42c48f79056a46b33d491a4c6d9c6a0d0c7088787081e1c146398c6d2762441470f8ec523de140c3c6943f1eae0d5c76b809b1ac5387e71a840f060e31cc6368e1f19163d5c3c684c92076321429290fc9c3f0c1c86f4e11860e4f82674cd9d1b414dce71a8d8f07ca05f2670c6451c6945a671a817f02f6011c8b45231a76244149a390b924623384199832b0f3233d49b98e2927f239e41b34ce199ea48c467093b125a61e846748e11220a4d1c85c817302fe0e640b1815d26e638a470f91f90f3231641b3915722123d72670ce35276242e40e9878d0ea647ba918ccf5276244149a3878f2162438c29b923119c21d4c9234ce199ea4ec488293470f1e33a49448ce106661e649d89105268e39a494293d8a46333d471a878f276244149a38ce92162046c82b878724621e6484e83e50656046c77a817ca46338d467a90b10236415c3c392891abe3844199923107324b1c154910b204e407c3cb4ce999ea38d470893b1217244149a38ce91dfa33943ab875320ea42c483b878d23de4d3c71a90570f0e363c9d89105268e0f9425a87990666082c0bf839918de0aa433891b31bee4a6c3cb90e90056327c73d8154a69f38d482b8787268e4a1c3cc879b01f64e326e0cdc10e993bf63258e3499cb0d0c38293b1220a4d1c85c8ce51dfa4d3c3c34efd99ea33941a18705276244149a390b921c63bf425c8d6b0a06203c29b91709dfb33946c783931df9339667a93b1220a4d1c858528786664a1a674cce919ca442466d8cdd276244149a390b91de618443cb8d7922d60c441a18c351d764d3c6b585030f0e203c71281ab0f194d3e71a934f245d30d667a8ce5216148be71a8cf51b9247bc91791709ecf009c7b38c391b5147a671a87990da247a261dcc3b186a36a27f9ccf51fe638d2936d26d1c693b3e67a8e350f361e2c76791650dfe428c80a8705197a11c413f92ed06da303c3c792db263232ac26383db1cfe31ec3cc4cab99ea38d4238914525b6438c98c8cab1b76459437f8cbd0f161e6c767911f27421424851827f0e0a0db46eb92690f2e4e7c97687030e023d3c7cb8f3f0f321b2c71f85d11f6233448788fd51a7a344c3b78cc11eee132c21a8d4b0792420a79fccf51c6a11c48a292db21c64c646558d8f22ca1bfc3c587050f363b3c88f93a10a12428c13f8d6d202a4bb41868cbd06da303c3c78e0d1bae49a43cb939f0e061c047cb8c7b1e7e39fc21a8cd107960f243c391030f4a047498085cd2696335c8784f3fa87e405465e8f4f0fb6144479f8e89028a05e2851d1651f2e428c7a28de722614e8671a879b1d8a4e849f792aea743) (q (ReplayFast.packedGroup 6 0x3de47c08f851b421c9c8d84cd982364a7c13f837121be322c9bb908a9987330c66c4d218f22436c6f9525da4ba13fc690878aa4bb1bfc92e8790a0af415c71a4dc99b9238d2627cc4f1c6936de6db8e34a2df45bc71a532da65a38d2948d2911c694cae9958e34a347468c71a53bda77a414292fd25f1c6933d667a906ea73b33d49ce53d7a7ae38d2858c4771c6946c68d88e34a2bf457c71a534da69a38d29efd3df1c6939f673e8e34a6774cec71a5419a77a50626decdbd1c69372e6e58e34a72b4e5471a537ba6f638d298fccf5263d497692e8e34a5bb4b7471a52e7a5ce38d293fd27f1c694e2e2078e34a1db33d48765229a45238d291bccf5246d46d68da8e34995b33d46565085a10a38d27d8cfb11c693fc67f88e349d7b3af471a4ff599ea3fd2778ccf51de13b4e67a8ed29d6733d47594e939d2638d2677ccf519dd3a2e7458e34a1c733d48714e579cae38d2868ccf521a1388e7118e34a487192c71a4f518c6a38d28bcc63b1c69496e3268e34a177191471a4cd387be38d277bc3dd1c69430620a8e34a16f11cc71a51a188ee38d28c5c4031c6947be2078e349b43113c71a4c5f887e38d2791ccf51e4542ce67a90b2a50b3484942928f9c6a04742078786a50b38d46909285081e1e1c85f928f1b1e011c3cc879b18be329c903528f9c6a348485f840f0f0e4dec20a8403250a1e6c71a8645251e4b9c90384771bce4f647a28da09a4334840fc8e3523de462c3c7879b250a19148d090b7218211dc74c8ef71b1e436494793f919a636da85bcd21216d47be690918b0f1e1e6c762811d02361e1c8f787030e0242ec0fc91a103aa496c86090b6a4b73a8c92d9178a17738d4089811f1d8a34848c5878f0c8a1e340e990bb218211dc74c8f5121b2490a8f7ce3502363b1428091ef21824e2a690ccf51c6a462c3c792851a4219149a390b121c6436483e8cbb2636047408f811b022649ec3c3943f25be36dc3b391ef269648bc92152df9c6a47e49a386450e064b7c3d0915d221244c296fc34f25bd4c6e67a8e35250a19149a3907d23161e3c85890d91b1e1e6c9478db725ce3f5498d934302ba47e49038de722614c6e94281ed240d41f667a8e35250a19148c5878f268e42c486c907d240d436671a8d8f02c6436408e931b0f0e1e6491a9180a1b3363c0bf937321b141f667a8e3520fa4a1432293472162363c8c5878f0f36430477b931127f24a3c6f391311b6d41f671a8cf50c8a4d1c8588d8f23161e3c3cd91a120fa4d2c366928f02ee047c08981631a5e35947778df7262243048d090b89bef50fc2659242a0fb38d48d092850c8a1e6c6db907d0e0a42e42b78df71bce0d9a8c5ce3523161e6c6908d4f1c6a33d438186ff0e0a191481385d71e8a50443cb518b9c6a1e6c94286451b6e4cec3cc918b1a9e3ffa8c5d3bd19ea38d49428d210f3619143b3918b0f423c746db86cd1386487c60994191a761b1495f8d8127d626347db933b0f321cf49a58bed1412286428285032182400c762899915023b545ef89a1148e41ac4dd8de5142a413c7368fc324564d1c23992c108ea11b496588f120ea33ac51087971fba175c74e903f1baa40349c886ab282a37b430384391d2a466c87a83d5075e0ec40bc84ab22464252a0accf50f2e50542cf93f7075e0ec48494dd5a77a430454089c3182650646c093eb1432375476a8a471d3e3ac46758acf1b3650cc7f0898d1332268457e87991a422e0c3cd8787004e4f8402393011dea453c1868df518ee470c5e1942b136a2bcc6ba8ccd20ba284483490631c723b8490b8ea7253241b2915ce351d8a1914915936d19d61e5a915ccf5245639049444f1d9c6a33d43228f1d0a6e4b048714d219c6a348494290070f1a484c6cb4e699dde1da2803ce3504fe03ec803878f1a421e6c8f78e6914124a2ca1b91f709922a0485e85051c6a19149de8e35250a4cec3cc8d5115fa1e3c7898ceb159e291c755921f182650648ce899911e2480c4d089bb27ce379450d8e9f1d6228548278e6d1f86366c3cb852517be13248d08fed04fe03ec8cf8bed0ece1d8c638917b23164d2c36686c514421e847db89c31fba077c0ee906b1d3a47ec81f9433178645443c3802727c24dfc9808da9061a3f1477a8e4702ce43149e493b51e0945469de92bf148e1e3c247900d22a24b3c5628ad91aea4c1c56a8ac11c724e4483191c120d2373ca064e699a424a143cd8e6925b634dc3b15007a00e4ff43c6500781f6401a9fece351a424a148f7879b1cd23a849fe879926ee4a3a86cc32d0f31348607d8d210f36436473490c11b2e468407d90070f1a3b7413f87051c520db49768d6d20664e0c186934b0d9a1d3c707920d09964c42714d0d91c52365a690c6fd1a4240ca86cc78f21b24b84664827f01f61c1437f92ab2342377485e52ab84fe44c47a293251e621c1437f92ab0f1a1e3c264939f01f63f049e08cf71a014b868608e689a03340420f92e1212d4f0671a87030f1a03ec9e0874f2065436686c90c11cd1436613f879b21b24b04695907503b246843c787030e024c9c74650d99b2e09fc3c7879b2342076483a90d9264f1e84380932509a2450a86cd07503b246843c7879b2622436499387030e023a32993ce35250a07643d09075264e1e6494a8e691dce4d1471e8f9520523ee2664c0fb1d9e) (ReplayFast.packedGroup 6 0x390c29992b71cd1496e8f7878718e2496c3cc90d9183609fc3cd92151b461e2a90ace8b2316413472186b30e623cc438587110f421e3490a8ecf0f42306c13f91ef0f0e41343c58ebd26f63ccc73193ce98e31d9c8268c71211e14dc2824c71983631c43c591ef0f0e3664767827f209a42fc9bf90f305b2510a889d04d2225306e60d87911b6e4d2c92f904d2182444e74c91130a01430660d8791209a46846f98db721761d9c860918b27b21bbc3cd4c1ba50a1e2a6d1c7970622368a6a6c791234237ca7b0c79b0f163d843d08d4d06a6306c60e8c19183e3b3c7e3904d2342379c9428025027243cc7638da9181a14549884d4d9a9a453c3cb91a10f163b3c0128de7209a303497e8e5f0d66437472d8366a5fb1e3492f904d250a43cc2a98df3098e130c8fa8e99211e4bf49a586c50d821b9c88985090996143c2898d4b2246432a97ec78d24be413494290f30aa637cc26384c30f4a3e4c85d85d71bce4bf49738701264a344c79890f11a7a330c36e934d1a96181c9148ef3198e32b27b0d1a11d9e379c8268c1f1836306460e8f6121e644743c58f4f0f1a00947e38139181a36a4744943f26213d86942878a981b1e2c6cc928f181a02ca8a7c281209a1e2c1888ceb22623af27d8c6cb1f614bf67c98db69e671e1c0138f3325fa453c7b050d9a2f2436283cc08f20f23c6c13c82b31d0d404e14090129f273e4c8c786cd0f35463e7c987610eba4d2c92f904d231e1e1c8f791a11c6d463e7c9918f0f321b2c3cd4f93a34241347c98ca71ad647bc3c3870526c60e4c68a93b10f3637cc879878b26a23af43cc912b287a3fc2653cf931a2a4ec492f904d194e501c3af86ff234243cc7a792ed0f361e3c3c58de706ce35b41868f451f323fd41958d8f27f14bb63c7827f0f164bb46b6830d1f3238341c78f9b26863e9c284937b1875501e8d0925f209a3e4c68a8ca70a0e50fc28091ef0f0e4ec4a0387a1223a1e348798f4f281237cc860878f1df61e6492d876b1faa1cd49a18eff22da39e499a839902da40a47cd53358f1a0a9499a91b5228e42cc6c790589cf3497c8268e790a024304802939d231a1e5c7a183669df7497c7c9904d0a0247bc3c3833326a21e6aa03d25f1f264134283943f27623454653850123de1e1c8798f4f0f1e0ddc77f93431be64014a0383990c8e1dac77d879926a21e6a77dc3990c8e4ec48268df321823bec9ec85d30f35501e0b794069df7496c8f7878721820e6415291b52166363c77d879aa0b341647cd8172994f3e4c9d8925f209a329c28391a121e614cc85d876a994f329c883878ca0af43cc29890e2a20f1bfc9d8904d234243cc8838c0f0f424d04936879a994f4ec48268ca726193e4e7c98ec51a2a415a7c9cd151f264a448c78786a52347bc74c4f939d8a1e2c67587970f32496c7c9929127621e6c99685d10f0e42049f080271a52397c183830d1b5243c469f8d5b1a9242c47a78c0f0a9a445c81250b1a09a42c48794d5b9ab6395471d8d4b1a623eba895c79924b644ac3cd52919d8a3454948839302e64ddc68a878f25220e4c762879b0f32496c89552918f1e345494887590f36358c9958ff51d32174c8f787990f0e0ccc7094d639d8a345482b532b8f361e3c76293b1209a4cac199832b065e1e2c6758797265a1e1c0138d631fce4212995c79b25221d647ea8ec51a2a0e64154912b82f6058c0ae878b24824f84895878726561e5a7fad1a11fe94a469488ec51a2a493c0b9937725221e6c6f38ec51a2a493c0bd91130f32496c7f886ff226235b47a18e0f18de1e5a927c7a1071e0ccc195832f0f361e646f38ff10dfe1c046b6836d1a92356c9279142a5233b149488333065e1e6c3cc8ff10dfe13ec6938e0d26e63a62693c79b1bce35b2948c37722260e64323876b09f63a62637c79b0f323b142eb90810b1631bc3c54d15a1b64ec482691a11be5497e92f90db1a2a46843cd878b023633ac3cb85d72522415c85d8ff4a0af363c82b8d26a52334548d0879b24be436c3c5811b19d61e5c94885d7253e42ec6f3915f22ee48ec7a09237247a1e3c92e8ed321b31cf43b3523d9b1e1e2c08d8ceb0f2e48f486c940723f21e1c86f836b265a322c84550118ee61d949a58172a4bf41348d08df3250a1e2a68ac78b1a2a1e6492f925d1d421e6a92fcecf24be046c13f90111c3602bc3c38d99246540468088d150f32496c92f8f2902364a14985934721e6348493f817b24ba42cc3cd936f1fe2058c94e5011a4be3ca408d9010a6df4dbc6d44d15a4be3ca408d9285261634549a3937921e634847b28f95187e43748c191f90f1e303c7334d159d9e497c794827f032a02ba92fc27f26164a7c01887970f36497c0a38d1506e21acc798925d0c2a1cc292fd25f0236009c3c3938b1e524234985925d0a16437c2488307061a4ddc94b525fa4be1e62794c11b1e5201e43c38d9921aa1e646698eb2a1ab4a1486a90db2771435698591a11be54ee608d8f2900f21e1c03f806b1b324a149858f9527723d848d090f31e9e43541a78351181e3fe43c7838326e2468c1988dc91e454356942930b21e6046c13f90d5060e0c349b8878f2752391c88390f6a7731e6c08d8f2900f21e1c94f8ceb0f2e4ee47ca8d9924ba4a1498587a119b20c1c18693710f1e3cec2a68ee90e6e380476d914321d6))) (q (q (ReplayFast.packedGroup 5 0x5cc7b98ec5251e3cc4284836f028a4582687c7911bce4e54382904d22f2336c67191a126ee35343c58d0f0eca4f647a283669a1f4d2c37781730cea4a3c68790e2a75f4a143c553dfa7be4ebc826929b23424e548d290f3181e1c14936879aa34b4a143c553af8f224a143c553dfa7be1e44942878aa7bf4e5439e917919b6338c82693410f4215349ef93af1c6246848d2917f0cf942de85b9347264a1e448268d20a64b1e6c99290b7268e336c66f8ce31ea2451467a4f51a64a3d4439e8dbc9ea34c9439e90b701f63d4466d8ce3268e337c9928cf51b323af48f787871cfa0d4c6b08f2120261e5c0ec907118be3d4466d8ce3268e175c907923b1ed6396495c8dfd06ee3d8c8768e209cfb4c9485b93471b361e646b08cdb19be338c3d087430f3639f407d8f5119ea36f48f78d9925061e1c69c87969cfb4c9485b934719b6337c671914519e94a0e66d8ce31ea24a0a75ecebd183642dc0ec87a101f639f485bd3251ea247bc3c38c5f216e35843c580271ebe3d1c83c8d9918b609e46a25079a64a41e49688dcaa0f3337c9928cdb19c633d46b08c5f1ea242dc3c591ef0f0e009c7af8d9b0f3241e41368f1b1d2547be8f78ef69cfb336c6718e311ea239f49928c5f1b361e6466f934725b2388c67a8ef10cee4a046c787971b321e1c88482b3040e449c0149263186e3a1273ec791209a436c73e529b8dfe4e52742ce85253619d2742ce852352320a85bd145216e438a992c78f264a4ec4750917925821e6a9d8c7911f2645e43cd92c18d9a1d92711d3470c2a388a992c78f264a4b049d881d321714b067c98790a64b4c9439a87a126824e52992c78f0e6a1e840f383531a1a4e54992910925824b72940ccdb19c638c47a88c5f1ac2337c7118cf51de248ec884861b1b321e1c3cb802925013bde77b90d09b37366c889879124821e6c8d08cdf19c6395c66d94231f6149067c987909a7341e48094ea1a762074c85c50d198be4342889d1131b361e443cd8fb11d421cd469c51139b363e4c3c84c1b8dfe4e526dbd1bd21913fce6c78ff29d7b42e48268ebd1b36348275ed1a12171497692e8a08a3f30e048fc53958f16366c3c8904d272a3af46db8c1b0f1e444c9bd924121b9444e6cd879124be36dc8894d9ba50a1e2a6dbd34b1b6d481e94287909837306c92f9206a08f411c6cd92511591306e60d8791250a1e2a60dd1a1209a306c86c827f1ec24e543c592851d7a43cc9868f3b1e9e303c3c687a11f5a3c0468c8c4f0f3636a499d8dc5026a380c3cc832d1cc647840bc50d9a09a4364638924324b614042828ccb219e3b146a3879b0f1633ac942879721e6) (ReplayFast.packedGroup 4 0x4d2c7588de10eca43c450a8fd50ede34f482787a11da64afc73683670f1a28849de898d1f860c3464085531d3a268482391bd1d5e40fc4da90c92866333416c82cb058228448d58f5520d247d43c390631f924c7c9968e3915fa35448fd9038a46f35349ca925f0dfe3dac7208ceb0f2e175c7c991a1250a43cc85d90db246e199c8088d8f1da61e349ec854b02e64d2c3b290f11a1a34f46988dc11e2d3b4e9ca86ff0f161c146f387a106ce0c3467587970bae3e4c3818f4f2176130c86d91a1275e3b4c745878f211e05cc8b7934b0eca43c49ad8d3d1dfe33040c681a51f5636a4196928d004e33cc3cc53d9a72a3e4c38190bb23421e340b9934b0eca43c49ec8d3d23163a8c8478d351fed3dae9ca86ff1a9a1e2c67587970bae379c7c9870123424a148798f4f2176436c3828f6b0cfa3cc46b6836d2262303c186878f1c1a40443d09341059a3a646c78179269643c49ad8db69d331e3438190bb0f16468474c90b309d64dec71991931b5140468d090110cae3fca798cf3106d94a16942878a9a9b3534942878aa3f747eca0e8d54a72b3e4c9ca53afa75e3e4c3c892850f154ebe3cd93af0f2246848bc939518364ebc3c88d9b0f3242dc9ef878f1a1e4d043d087350eca4d2c92f8705209a338c66d90f31be61b9c3c593771c62)) (q (ReplayFast.packedGroup 3 0x3534089928f211e3b14284943f2176415c65d916f023a1e1c9a68cf919e249a4738534da72a1c143c59285234243cc7a7925f0e061bfc6f38d4d02264a3c8478ec50a1250fc85d9057197645bc9a6860724d21e5a8b7c78f234245bc6a38eff275e1e3488e87a123f20d9a6a6cd4d272a1bfc6f38f9323424a148798a7f21761c1467587970bae3dac72092370cea303c92e8d8f26ee42cc67787991a263ec2607cc0f06d949769ca925d21b6270c4cc870327ae304ca0c8ead27d6286437f8ecf0f1633ac3cb85d7159e379c7c98bed17be1c047a790bb098e130c8d08eab0e0a23c47b0878f1492459c0b98e9f1372) (ReplayFast.packedGroup 1 0x3c59207209a1e6c9ca86ff250a397c9ca87051bce0d9a942c78b272a379c9428f4522614a169ca87050f164a148d090f31e9e497c38186ff1bce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12000000200000000102001000000000102010000000000001101200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12000000200000000102001000000000102010000000000001101200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12000000200000000102001000000000102010000000000001101200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 48, 56, 60, 112, 121, 128, 168, 181, 188, 225, 253, 256] 0x12000000200000000102001000000000102010000000000001101200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 60 ≠ false
    have hv : Q7.OrbitH7.ext p d 60 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
