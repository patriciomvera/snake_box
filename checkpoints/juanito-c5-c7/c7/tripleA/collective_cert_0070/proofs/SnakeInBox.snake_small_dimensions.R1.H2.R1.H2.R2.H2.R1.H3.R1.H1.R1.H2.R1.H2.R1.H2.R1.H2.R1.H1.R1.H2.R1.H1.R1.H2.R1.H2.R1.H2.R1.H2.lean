import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0xfe1f43d85b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1288a0)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xb8d6a2d2)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x110e1a268)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xfa1b41e82d)) (.fork (leaf 0x3185309611021c41006) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xfa5ed25c)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xd259d244)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x128e4a276)) (leaf 0x1fe3e47b8e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xf05d93b0)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0xc458123c)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1388c0)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23a4688c9)) (.fork (leaf 0x13225449885) (leaf 0x2bd))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x105e04262)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xdb5af24a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13365f27c)) (leaf 0x1fa3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 2 4 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 27 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 21 2 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 34 4 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 18 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 5 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 37 4 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x5d03a)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xea5cd252)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x11d88a)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1368bc)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1d638c35863)) (.fork (leaf 0x19a27446885) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xba13425845) (leaf 0xff5f725e)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xd65a5348)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12d6534a4)) (leaf 0x1f23d45c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x3a06c0a813)) (.fork (leaf 0x14622c42883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf55e3258)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xcbd90240)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x12263d272)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x11a804)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x133836)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xdf5b736c)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x105177) (leaf 0x13a66d280)) (leaf 0x1fa3d47687d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 35 6 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 7 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 32 5 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 26 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 39 4 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2023f47c8c1)) (.fork (leaf 0x102a03) (leaf 0x1458da))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe75c738c)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xbbd70238)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xc216424819) (leaf 0x113e2026a)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15623c45883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfc5f13e0)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd45a1340)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13c848)) (leaf 0x1fe3dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x11e22c0780b)) (.fork (leaf 0x1021f43c841) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xc8589310)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11f637270)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x119882)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xc214426811) (leaf 0x10960b264)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdd5b324a)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13f84e)) (leaf 0x2023f47d8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 3 3 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 10 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 31 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x7c078)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xed5d3254)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x11e80c)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1378be)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1722dc4c897)) (.fork (leaf 0x1a626c4b893) (leaf 0x158900))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x102dfe260)) (leaf 0x3b03806c8d61a83204c058))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd8daa352)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13065927a)) (leaf 0x4007c8f61e83a06c0b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3105209411021441004) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xf7de83ce)) (leaf 0x1e234464891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xcf597242)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x125643274)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xb65652c8)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10de14266)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12789e)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x142854)) (leaf 0x1fe3ec7b8ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 23 5 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 11 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 36 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 33 4 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 1 6 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 26 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1f61f43d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe65c5250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x11c808)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1358ba)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19231c24847)) (.fork (leaf 0x19226444885) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xfb5ef3dc)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x123816)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x129e4c276)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11e21c07807)) (.fork (leaf 0x1021fc3c861) (leaf 0x14b866))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf15db3b4)) (leaf 0x3943a86d0ce1963084504a))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc6585308)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11e635270)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023fc788ef)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1328b4)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xdc5b124a)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13466127c)) (leaf 0x3f43f87d8f21d43685d07a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 34 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 18 5 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 6 3 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 37 6 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x64048)) (.fork (leaf 0x1021fc3783f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12a8a4)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbfd7823a)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x117e2826c)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x19231444885)) (.fork (leaf 0x1a22844888f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1308b0)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xd7da834e)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xd219424829) (leaf 0x13d8ca)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x13a2540e815)) (.fork (leaf 0x14621441803) (leaf 0x14f86e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf6de625a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xcd593242)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x13a8c4)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xb45612c0)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x10ce12266)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe05b9370)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x10c177) (leaf 0x13be704de)) (leaf 0x4007e8fa1d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 4 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 29 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(prev h 11 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 1 2 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 26 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(prev h 39 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x42004)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x14685c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1298a2)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xbcd722e2)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x114e2226a)) (leaf 0x1f23c474869)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1021f43085d)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x12f8ae)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xd55a3344)) (leaf 0x16e2cc51833)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12c6514a0)) (leaf 0x1f23dc7a879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x12621c42883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x18220420831) (leaf 0xf45e1258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xc9d8c240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x139842)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xb1d5c2b6)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x10a60d264)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xde5b524c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x137e6827e)) (leaf 0x1fa3ec768dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(filled h 1 (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 3 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 10 5 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 35 4 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 0 4 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 13 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 6 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12b826)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xc2d7e23c)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11b62f26e)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x2023c4608b1)) (.fork (leaf 0x1a62cc4d893) (leaf 0x2b5))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1318b2)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd9dac356)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13165b27a)) (leaf 0x1fe3f47d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x620b414825)) (.fork (leaf 0x12e23c44887) (leaf 0x151872))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf8dea3d2)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xd0d9a244)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x13b846)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xb7567236)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x134838)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe35bf24e)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x142e7e284)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 30 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 11 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 20 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 2 1 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 41 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x144858))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xe5dc4250)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xb9d6c2d6)) (leaf 0x10d19b)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x111e1c268)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1021fc2083f)) (.fork (leaf 0x19222443885) (leaf 0x153876))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xfadee3da)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0xd2d9e244)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12964b276)) (leaf 0x1fe3e47b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x3205404805)) (.fork (leaf 0x1021fc3e861) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xf0dda3b2)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xc4d82302)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0x11de34270)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1e23b4688cd)) (.fork (leaf 0x13a2644a885) (leaf 0x63e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x106e06262)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xdbdb024a)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x133e6027c)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 2 6 (by decide))⟩,(bitC h 12 1 0 (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 21 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(inc h 9 7 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 34 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 18 4 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(finish h)⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 37 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x43)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0xeb5cf252)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xbed7623a)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x116e2626c)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1021fc3e87b)) (.fork (leaf 0x19a2b446885) (leaf 0x15787e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1005f925e)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd75a7248)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12de544a6)) (leaf 0x4007c8f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1322540c815)) (.fork (leaf 0x14624c42883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12d82a)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x121892)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x12363f272)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb3d60234)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10c611266)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdfdb836e)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x108177) (leaf 0x13b66f280)) (leaf 0x4007e8f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 4 2 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 29 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 11 2 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 35 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 32 7 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 1 1 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 26 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 39 6 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x2023e4788c1)) (.fork (leaf 0x1fa2043e87b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe7dc838e)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xbc571238)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x11462126a)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1b634c2d853)) (.fork (leaf 0x15626c4788b) (leaf 0x15587a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xfcdf23e2)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd4da2342)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12be50278)) (leaf 0x1f23dc7a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0xda1341680d)) (.fork (leaf 0x1021e430841) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x120890)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11fe38270)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xb0d5a2b2)) (leaf 0x16e25c49887)) (.fork (.fork (leaf 0xc214424811) (leaf 0x109e0c264)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x12681c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x136e6627e)) (leaf 0x1fa3ec7a8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 3 4 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 10 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 35 3 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 31 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 0 2 (by decide))⟩,(up h 75 [73, 67, 91] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 38 4 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x7f07e)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xee5d5254)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xc1d7c23c)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x11a62d26e)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1f23645c899)) (.fork (leaf 0x1a62cc4b893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x103e00260)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd95ab354)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x130e5a27a)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x10218420821)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xf85e93d0)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x122894)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x126645274)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x11b806)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10e615266)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xe25bd24e)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x141e7c284)) (leaf 0x1fe3ec6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 5 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 30 3 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 11 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 20 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 33 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 26 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x2023fc788c1)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe6dc638a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xbad6e238)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11361f26a)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19a32c2684b)) (.fork (leaf 0x15623c4688b) (leaf 0x154878))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfbdf03de)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd3da0246)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xd219431845) (leaf 0x12a64d276)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1322240c809)) (.fork (leaf 0x1021fc30841) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf25dd3b8)) (leaf 0x1131cb))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc758730c)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11ee36270)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023fc7c8f7)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xc214426849) (leaf 0x108e0a264)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdcdb224a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x134e6227c)) (leaf 0x1141fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 3 1 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 28 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 10 2 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 34 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 18 7 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 31 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 37 7 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x73)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xecdd2254)) (leaf 0x1b2324638c5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xc0d7a2f2)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x118e2a26c)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x19a31446885)) (.fork (leaf 0x1a626c4a893) (leaf 0x18c711620))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x101dfc260)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0xd85a9350)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x12fe5827a)) (leaf 0x4007c8f61e83a05c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xc216410819)) (.fork (leaf 0x3105209411822042804) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf75e73cc)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xce595242)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x124e42274)) (leaf 0x1e23b4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb55632c4)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xba15429815) (leaf 0x10d613266)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe0dba372)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x13ee764ea)) (leaf 0x4007e8fa1e83b05e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 29 7 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(prev h 11 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 36 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 33 3 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 1 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 26 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(prev h 40 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x54028)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xe95cb252)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xbdd742e6)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11562326a)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1ca38c32863)) (.fork (leaf 0x13a24446885) (leaf 0x15687c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xfe5f525e)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xd5da4346)) (leaf 0x1722dc598a7)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12ce524a2)) (leaf 0x1f23d474879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x19e23c2780f)) (.fork (leaf 0x10e21441803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xcad8e240)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x12163b272)) (leaf 0x1e23bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xb2d5e2ba)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x10c151) (leaf 0x10ae0e264)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xdedb636a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x140850)) (leaf 0x2023f47a87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(filled h 19 (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 3 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 28 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 35 5 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 32 3 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 0 6 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(bitC h 39 0 5 (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xefdd8256)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xc3d8023c)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11c63126e)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x2b9))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x105603262)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13e84c)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x18e23c43883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x107145) (leaf 0xf95eb3d4)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0xd1d9c244)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x128649276)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xb8569236)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10fe18268)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe45c124e)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1438d6)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 18 2 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 5 5 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 30 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 20 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 34 3 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 27 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x2023fc7e8f9)) (.fork (leaf 0xfe1f43d83b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe55c3250)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xb956b2d4)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11161b268)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13222443885) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xfadee25c)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xd259d338)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x128e4a492)) (leaf 0x1fe3e47b8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x10a20c02803)) (.fork (leaf 0x1021fc3e879) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xf0dda256)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xc4581300)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x11d633270)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x13a25449885) (leaf 0x2bf))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x106605262)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xdb5af35c)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13365f4bc)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 15 2 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 2 5 (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 27 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 34 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 5 6 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 31 2 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(prev h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 37 4 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x60040)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x14785e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xeadce252)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xbe57523a)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11662526c)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1021fc3c877)) (.fork (leaf 0x13a2344280d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xffdf825e)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x124898)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x12de54278)) (leaf 0x2023e4748b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a624c29813)) (.fork (leaf 0x11621441803) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf5de4258)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x121812)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x122e3e272)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x11a884)) (leaf 0x1b22644b819)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x10be10266)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xdfdb824c)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13ae6e280)) (leaf 0x1fa3d46e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 4 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 29 2 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 35 7 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 32 6 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 76 [75, 108, 12] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 26 2 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 39 5 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2023f4788c1)) (.fork (leaf 0x10817b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xe7dc8250)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xbbd702de)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x113e2043e)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae34c2b853)) (.fork (leaf 0x19623c45883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xfcdf225c)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd4da2246)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13c8c8)) (leaf 0x1f23dc7a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0xba1340e80d)) (.fork (leaf 0x1021f430841) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xf35df258)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x120810)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11f63746c)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xb0559232)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x10960b414)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdd5b3364)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13f8ce)) (leaf 0x1fa3ec7a8ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 28 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 19 2 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 31 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 0 1 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x7e07c)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xeddd4254)) (leaf 0x1b2344648c5))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x11e88c)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x119e2c26e)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e450899)) (.fork (leaf 0x1a625c49883) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1035ff260)) (leaf 0x1151d9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd95ab248)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1306594b0)) (leaf 0x1fe3f47d8eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1422741081d)) (.fork (leaf 0x3105208c11021441004) (leaf 0x150870))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf85e925a)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x122814)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x125e44274)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xb6d662ca)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x10de14426)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xe1dbc24e)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1428d4)) (leaf 0x1fe3ec7b8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 30 2 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 23 6 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 36 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 33 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(prev h 1 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 26 6 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x2023fc7c8c1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe6dc6250)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x11c888)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xb215424819) (leaf 0x112e1e26a)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xc216428849)) (.fork (leaf 0x13222442809) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xfbdf025c)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x123896)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x129e4c496)) (leaf 0x1f23dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xb21240c809)) (.fork (leaf 0x1021fc3c841) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf1ddc3b6)) (leaf 0x3943a86d0ce19832c6104a))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xc6d8630a)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11e635468)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023f47c8f5)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xc214427849) (leaf 0x108609264)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdc5b1360)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x1346614c0)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 28 2 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 34 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 18 6 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 6 4 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 31 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 37 6 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x6604c)) (.fork (leaf 0x1fe2043f83f) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xec5d1254)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xc057923a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11862926c)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x13a25446885)) (.fork (leaf 0x1a625c4a893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1015fb260)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd85a9248)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x12f65727a)) (leaf 0x4007c8f61e83605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x13225c0c817)) (.fork (leaf 0x14a22442883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf75e725a)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xcdd94242)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x124641274)) (leaf 0x1e23b4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb4d622c2)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xb215429815) (leaf 0x10ce12422)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe0dba24c)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x13e6754e8)) (leaf 0x4007e8fa1e83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 17 2 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 4 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 36 3 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 33 2 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 1 3 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 26 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 40 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x4e01c)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xe8dca252)) (leaf 0x1ca31442845))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xbd5732e4)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x114e22442)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1021fc3085f)) (.fork (leaf 0x13a23445885) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xa213425845) (leaf 0xfddf425e)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xd5da4246)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12ce52278)) (leaf 0x1f23dc748b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x15e23c1780f)) (.fork (leaf 0x14621c42883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xf45e13c0)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xca58d240)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x120e3a272)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb255d2b8)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0x107151) (leaf 0x10a60d418)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xdedb624c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13866927e)) (leaf 0x1fa3ec7687d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 3 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 28 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 22 2 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 35 5 (by decide))⟩,(up h 124 [123, 116, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 32 2 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 38 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x12b8a6)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc357f2fc)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11be3026e)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1a62cc49883) (leaf 0x2b7))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x104e02262)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12581a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13165b4b4)) (leaf 0x1fa3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x7a0d416825)) (.fork (leaf 0x12e23c43883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xf95eb25a)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xd159b244)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x13b8c6)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xb7d68236)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10f617268)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe3dc024e)) (leaf 0x1822e4588a1)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x143856)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 30 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 36 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 27 2 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x2023fc7e8c1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe5dc4386)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0xba56d2d8)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x13583a)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xa213424845)) (.fork (leaf 0x19224444885) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xfb5ef25c)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xd2d9e33a)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x12964b494)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x11221404805)) (.fork (leaf 0x1021fc3e841) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10613f) (leaf 0xf15db256)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xc5d84306)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x10815d) (leaf 0x11de34466)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3b46e8cd)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x107607262)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0xdbdb035e)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x133e604be)) (leaf 0x1fe3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 15 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(prev h 2 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 34 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 6 2 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xc3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x12a824)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xbf57723a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11762726c)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x2023fc4087f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xda14426845) (leaf 0x130830)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd7da8248)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13d84a)) (leaf 0x4007c8f61d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x7a0d40e815)) (.fork (leaf 0x12621441803) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x12d8aa)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xccd92242)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13a844)) (leaf 0x1e23bc748d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb4561234)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x10c611420)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xe05b924c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x10a177) (leaf 0x13be70280)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 29 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 1 2 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 26 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(inc h 39 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x2023e478881)) (.fork (leaf 0x1fa1f43685d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x129822)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xbc5712e0)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xf216424819) (leaf 0x114621440)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1021e430859)) (.fork (leaf 0x19626c4788b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12f82e)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd55a3246)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12c651278)) (leaf 0x1f23dc7a8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x12223c0880f)) (.fork (leaf 0x20220430841) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x18210418821) (leaf 0xf3de03be)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xc958b240)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11fe3846e)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xb155b2b4)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x109e0c416)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x13766727e)) (leaf 0x1fa3ec7a87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 3 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 35 4 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 7 2 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 31 7 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 0 3 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 38 5 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xeedd63aa)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc257d23c)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11ae2e26e)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1a626c49883) (leaf 0x2b3))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x131832)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd9dac248)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x130e5a4b2)) (leaf 0x1fe3f47d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c628c31823)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xca13422805) (leaf 0xf8dea25a)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xd0599244)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x126e46274)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x11b886)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x10e615428)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xe2dbe24e)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14267d284)) (leaf 0x1fe3dc5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 17 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 5 2 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 30 4 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 36 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(inc h 9 2 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 33 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 26 7 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x2023f47c8f1)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x14585a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe75c7250)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xbb56f238)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11361f43c)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xc21742884d)) (.fork (leaf 0x13623c45883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xfc5f125c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd45a1246)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12a64d498)) (leaf 0x1fe3dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0xd212414809)) (.fork (leaf 0x1021f43c861) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x12c828)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc7d8830e)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11ee3646a)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x119802)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x108e0a412)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdcdb2362)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x108a0f) (leaf 0x134e624c2)) (leaf 0x1161fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 3 2 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 28 3 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 21 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 34 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 31 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 37 7 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xf3)) (.fork (leaf 0xfe1dc3785f) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xecdd23a2)) (leaf 0x1b2344648c7))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc157b2f4)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13783e)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1a62cc4a893) (leaf 0x158880))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1025fd260)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x12fe584ae)) (leaf 0x4007c8f61e83a06c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x14226410819)) (.fork (leaf 0x3105209411821441004) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xf7de825a)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xced96242)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x124e42482)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xb5d642c6)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10d613424)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x12781e)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x13f6774ec)) (leaf 0x4007e8fa1e83b06e0bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 17 3 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 36 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 33 3 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 1 5 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 26 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(prev h 40 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x5a034)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xe9dcc252)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11d80a)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x115623444)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1ce38c33863)) (.fork (leaf 0x15a27446885) (leaf 0x1568fc))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xfedf625e)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xd65a5246)) (leaf 0x1722dc59837)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12d653278)) (leaf 0x1f23d46c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x3205c0a813)) (.fork (leaf 0x12622c42883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xf4de23c2)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xcb58f240)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x121e3c272)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb355f2bc)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10ae0e41a)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xdf5b724c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x1408d0)) (leaf 0x1fa3d4768dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 28 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 10 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 35 6 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 19 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 32 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xc3d802fe)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x138840)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x2bb))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x105603404)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xdadae24a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13e8cc)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x15a2ac1682b)) (.fork (leaf 0x14e25c47887) (leaf 0x152874))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x12e8ac)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xd1d9c336)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x128649490)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb85692d0)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x110619268)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x128820)) (leaf 0x20230450841)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x145683286)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 12 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 34 3 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 2 3 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 27 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 42 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39cc66d895c9ce739bc739894c9cf339ac73c4e6f9cd639bc49d4e6b9cd639b44934e6b9cd639d473389111226242448588fb11ce238442388e29cf339e47378e731cee39a466d89d319a626cc4e889bd137624ec4a6895d12da260c4ce897d12fe25cc4ba896b12b6252c49c89311266037c286881a99a739dc7358e6d1cde39cc66d8e691aee334c73889811222266c49389b51276265c4a6897d12ba25b273bce771cd225ba73bce7719b6257a73bce731cee253a739ce6f1ce624fa737ce6f1cda24a2737ce6b1cde245a735ce751cd623f273ac8f51c7623da738ce71134539e673c8e6919b639dc7398e6d1cde26dc4dc89a31aee266c669898112de257c4a7893f12522454738c909109a242a669c9a312e621944ba4d7793462624435898a9cf339e47398e771cd2336c7368e6b133e26844c4898b1aee24a449f894f12be25bc4c0898312e625b44ae894d1276249c66988fd122202bc4844cd391ea334c47b4d779cde39ac48a8917121623f46bb88f69cf339e47348cdb1cee39cc7368e6f1cd6399c4c2898712e625bc4af894f127a24fc4988929122a245c48488ff002223844734e739cda39cc4954e6d923e38f44904e799cd239e44b84e6992c6391c4b24e7999b639e44b04cdb92a638fc4aa4e799cee39e44a84e779cee39cc4a08943126224ac48f8cdb124139e673c8e77128939e673c8e69125d39e673c8e6d123939e673c8e71120d39e673c8e7511e539e66618cc111bd39de7348e73125939a67368e69123539b67388e6d120939c673a8e7111e139d66608cbf11b939ce7348e6f123139a67368e69120539b67388e6d11dd39c665f8cbd11b539be7348e6b120139a67368e6911d939b665e8cbb11b139ae7348e6711d539a665d8cb911ad399e65c8cb711a9398e7318c7c9ccb31ec731c82d18f1395e72b8b649cc3395c5b14e5f9cae2d8272ece5716bd396e72b8b5c9cb32d6c72bc82516b1395600488a10015394e004889f00153946004889d0015393e0028895000d39360028893000d392e0028891000d392600488770015391e0028863000d3916000885d0005390e000885b000539060008859000538fe0008857000538f60008851000538ee0008849000538e64178827108138de4168825107d38d6413882f107938ce412882d107538c6396800a9c5f1cac0054e2d8e52002a715c727001538a6392800a9c4f1c8c0054e258e42002a711c71f0015388638e800a9c3f1c6c0054e1d8e0e002a70dc70500153866381800a9c2f1c040054e158dfe002a709c6fd0015384637c800a9c1f1bdc0054e0d8dea002a705c6f300153826378800a9c0f1bbc0054e0580161bb40044e0380161bac0044e0180161ba40044dff80161b9c0044dfd80161b940044dfb80161b8c0044df98d82001a6fbc6bf000d37d635e80069be71aec0034df18d72001a6f7c6b7000d37b635a80069bd71a7c0034de98d3a001a6f3c69b000d379634c80069bc71a5c0034de18d2a001a6efc693000d377634880069bb71a340034dd98d16001a6ebc689000d375634380069ba71a140034dd18d06001a6e7c681000d3736003867f0009372e003867d00093726003867b0009371e00386790009371600386770009370e00386750009370633380029b7f19940014dbd8cc6000a6ddc661000536e632f80029b6f15fc0014db58afa000a6d9c545001536c62a1800a9b5f15040054dad8a7e002a6d5c53d001536a629d800a9b4f14e40054da58a6e002a6d1c5350015368629080029b3f147c0014d9d8976001a6cdc4b9000d366625b80069b2f12d40034d958966001a6c9c4b1000d364625780069b1f12b40034d8d8956001a6c5c4a90005362624b80029b0f12540014d858926000a6c1c4910005360624780029aff12340014d7d88fe000a6bdc47d000535e623d80029aef11e40014d75876e00226b9c3b5001135c61d980089adf0ec40044d6d875e00226b5c39f001135a61ce80089acf0e6c0044d65873200226b1c397001135861ca80089abf0e4c0044d5d872200226adc38d001135661c580089aaf00241c4800a9aab00241c3800a9aa700241c2800a9aa30ca40024d4f864e00126a6c3250009352e19180049a930c840024d47863e00126a2c31d0009350e18d80049a830bec0024d3f85f2001269ec2f7000934ee17a80049a730bcc0024d3785e2001269ac2ed000934ce17580049a63001417480069a5f001417380069a5b001417280069a57001417180069a53001417080069a4f001416f80069a4b0b140004d2385860002690c2c10001347e0d080009a3b067c0004d1b833a000268cc19b0001345e0cc80009a2b04440044d13821e0022688c10d0011343e08580089a1b04240044d0b81ea0002684c0f30001341e07880009a0b03bc0004d0381da0002680c077000933fe03a800499fb01cc0024cfb80e2001267cc06f000933de036800499eb01ac0024cf380ce0002678c00100ca000a677c00100c6000a676c00100c2000a675c00100be000a674c00100ba000a673c00100b6000a672c00100b2000a671c00100ae000a670c00100aa000a66fc00100a6000a66ec03b0001336e01c800099b300dc0004cd7806a000266ac0230001334e010800099a3007c0004ccf803a0002666c01b0001332e00c80009993005c0004cc7802a) (q (ReplayFast.packedGroup 6 0x208a807c04901c9403604980790185402e41888090f061eba804c831101e1eba803c61d0c463eca802c6a30d5238d2801c8130e7e1f92800c025012202fa7ffc32d06960e027fec0d51ed238ca7fdc219022e3a7a66cc82b0572336415f4ff9826a04e441b4ff78bc618127fac81908ee22a42374ff3805601e405f4ff18ef222dc3b84fef8eee23043b94fed8a3a206a7f5c0851c653fa67f4840d10693fa63dc87c7106610244104fe790661cc43f64fe58f5a20c27f1cdf91c693f8633982cf105133de67b8e329fbf20c43578fc69fbb1e944184fdb8cde20aa7ecc0bd108a03027ebc2d306f13f561fa88309fa708344104fd18b0e163c40e811903153f3e2c3860a9f9b20d440587850bd21ffa7e5c81b0a3622ac28c4fc9831606546878d6f1c6d3f1e41887170f493f16072881a9f8708dc1168239106a20843db87fe9f8320d43db85e3100e1ffa7dfc28310513ef640d851b115e14727ddc451044e096a7dcc2150466099a7dbc3c308393ed63a8874b1c713ece27684f710713ec610a823304c53ebe4198225083d3eb62c386009f5720cc11584209f532064250860f08d93e9e11982609f4b1d543a78e389f0320cc1978401088a3e047d1c881083d3e860aa881c9f3f1abc18c88289eb33d6440e4f9d884620ca79cc6cf1e713e4e7c98bfe9f233e446264f9b9f2630027cccf9318053e5e7c88c4e9f2b13ec28c4f9397f639345fe4f919892394c6254f318aba3cc2754c835106210f421d878b1ac63aa27c7c833065e107c6a6837c9f1b0d2c197837c9e8f3d1c6094f8b9e8e30527c4cf47182d3e1e611835f18493e1679a8e9a9f07072c40f4f8190660cbc222840108453dfe40e81a71d353dc640f822b1ee13df67268e329ef739441c74f798bc6181a7bbc44510693dd62eb88209ee71b543698833068220aa7b8c1cb103d3dbe14488289eaf3d5c40e4f6d87c6070a7b5c15710393da627e80d910413d9e41185270c013d963d287a70ef6385471c4f63883220ca7b0c40308393d7e14388289ebb177c3034f5b862220a27acc71902ad3d5e0d6815a9eab0c241808e329ea7208c40585e90c0d3d4620f88329e9f106c4194ea3904216547514f4d82da0ef40c64f4b9ca20f041c74f49832a07e474f4f47981e393c6084efb8ad23bea7a2c23704cd3d0e411810304b535b66b68d7303253d061d6881c9e7f1eac4184f3d8ee21dbc70a8e1f1c713cee40c8083024e004a79cc7490fc93cde36286cb1c693cd60d5881c9e671ff441a4f318ab238e2797c7a9119a1e92796c8331a6a1062795ccf51e4634d41bb4df1906a1fe46f887fe9e53359c71b4f2789421942792c6a70d4238d2791c37906ee34ec6a18e329e4320741d58f1f8062054a78ec49b0a393c6e1be888f06f13c666c68e349bcf379c71a4f1789ae16f278ac55b0ac238e2789c47510313c46201841e9e1f01fc0e54f0d867a0ce440d84a710553c2e015808301753c263f688329e0f10143e388349e0b064c781c16502da38da780c03110513bfe024882a9dfb10fc41a4efb8ada05a471c8e531c6d3be618382ff1c653bde3a8870b0eed3bd60e7881e9de710f441a4ef1875a0fd2777c60110453bb614588289dd732d46624ee999663312748ce9117b53b9e7488bd89dcb3a445eb4ee39d222f52747ce8f15493b867478aa29dbf3a3c5504edd9d1e2a7a76dce8f15393b667478a9a9cf339e451b4e7f9cfe288a76bce7f14413b5673f8a1e9da739fc50e4ed19cfe286a73dce7b13f53b3e73d89f89d9b39ec4fb4ecb9cf627d2764ce7b13e539de73b89e89d8f39dc4f34e739ce6272a762ce73139139be73789949d8739bc4c94e8d9d1a25e2760ce8d12ed39a673489689d7f39a44b34cdb99b6256275eccdb12ad39ae73589489d0f3a1c49b4ebb9d0e24d2736ce6d12493ae673689229ceb39d447d4eb79cea23e2733ce6711d13ad673388e69d6732dc4694eb1905e1f22757c8270c953ab641386489d5720b42074ea9905a0f7a753c82d07b93a96412827a9d4720b40df4ea1904a003274fc1d3103d3a7630388229d37056c40e4e998cd61d5c3bc4e97906217243c287a69a6f0ddc69b837a9d2b1edc3f44e938e7e1d0408b81a703153a465e88e4517a53a3e54b8e431531334e55b81bb157139de73989cf1cee334a744c0a71c6613747258e349ce739bc7398e889cef39cc73b899c9cdf3a34737897a9ce739bc739897e9d1b25cc4ba8e8b8102206c266808710313a264cc89af136235dc4c94e6f9cde39a44b54e6f9cde336c4ad4e6f9cd639bc4a54e6b9d0e39ac49c4e87926224cc740c04b1036128c02388189cf339fc73c8a249cff285c7248a189cf339e473b8e73142627fc7428e7f1366266c4ce898912fa02b44b94e7f9cf639e47358e6f19b639cc7348a131d0a28544fd8e8313ce273473f893912963a044ad896b12fd3a1650089ff10de268a741ca0113fe275443989d69d0339ac7378cdb1cd228044ff89cd139e26ec4de89af133239fc49c894b12b625ac4bd897312ea036c283881a9cff26f44dd8a0113fe24c449980dd0a12206a73cce7b1cf227f273dc9ef1c8227c273cce791ce639dc4f589ed13aa275c73d897d133a334c4e68e7d937621c44de4cd399a626ca73dc9d713aa25cc43489749cef39cc73b89829ce739cc734896c9ce7) (ReplayFast.packedGroup 6 0x20aa8a2ce4b05dd450e15f882aa2830af4415513f8026206289ec639105144ee31e8828a27318dc41450b19c5642c289bc2d3059a1dbc38988289df705d477d4dad904236ac6d685d8a26b0884093818aa2671c447f25131812a01ec060512f8ea620e2896c651105544ae041802d01753c1e7f48f07104144a604980a31c65449e725868ea24b08b411b88210f6e20d2891c22d046e208474a8834a2431d5c3ac8838a23f20c4225907987aa4322858ce192161436686c9078a16f14547f68dcf1bde42da73ace75121d42a68548aaaa23b42a4556511ba1522aba88ccaf915f9445e57c8afea22b2be457d511396422c92888cb21164d443e5908b22a14f429c59a510da14e2cda885d0a7166542968528bf4a147428c60e50a1a142311284fd09f18a9427684e8c5ca21331fc640502da05a322284cd0991931441e8548ab0a20b42a4559510395f22c02880caf9160543fe57c8b04a1fb2c8459450fb96422caa87ccb21165943de8538b38a1eb429c59d50f3a14a2fda878d0a517f143be8518c1ea1db428c61050eba142311a874d09f18ad439e84e8c5ea1cb42a455a50e3a14e2cf2870d099193539fe73f8a34a1bf31fc64150dda05a322a73cce791499436e825835f100143661eb878b1061435e1e383c91c6d3bfe3a0873d1dfe062a86ac6150e761bea869c46108b620e2868c031006618da867c6732159431e18a88c31e82431a866c1a71039432e39f85870edd377641a8ddd1bc21ff2864c3f91061431e1f98830a18b1cfc2c5876ea1870b5c16690af0edd43063c28fe4a04b206c74084a520493ad640f8e8b098a3ad40e550bf9d0242ec7f686c7216d42f63639036a1671b3c85950bb9d02012428a50b9811238ca85bcd9b1c6942d61168262a1671cf43f750b19b5638e2857c73d105542b60818376a15713ec7ba4ec7906a100c4104e7789e613ec71a4e67836e399a75ac1271031399e08a8fd89d0b11c440c4e7b90620eac1f94e6d9e8220740d381529d0f03447194e83839601ec2f4901f106939c673889aa9cf339e473fce7f1d0639bc7468e6919b639ac7438e6d1cea243c4848e7b141e27fc76180b113113a0e7418e731cf6283c74289aa9d0739ec5088ecf141e3a0c4f14e719ce235dc76189ac9ce339c473a890f1cda3a1c7358cdb1cd23a346bb898e9ceb39d47338eb311a2233c75a88e11086238a73dce7b1cee3b144de89bb1d8e275443889d6a1532a9c79a8aa8a14f429c41090a910462cc411a8b2ea14f429c41a8b310be22cba854cb310bd62cba853cb3120222cba852cbf11c962fca851d0a31036306c19f8c18a147306c7b98c18a14331047288c42a13f314c7a08c50a13b316472a8c5aa1334264410909d1066325c7838c94a13b325464b909921371f044105099992e3fa464a502d990a321c81690798f2220d2816d02d20f220c284bc1af039d425619e833f205537a63d38de90c75424e2608e349a6f206c07380e510c234da848c7170ef134de1bb837b1a6e34cc6a78e32a11f154c41c508d8f161e14779508b827e04dc41b508996ce18445b4508796f22dec3158621107142160158152a107025c04e8836a02f206c6988d2f1a56086c80b50818fc610627e6c25f104535ae41584a10c1e195a817ce4f1c6941e664283d7190d41ee6538caaa0e741cc83d881b0452207a83dce2b1c4a3f6c3b987791c5e41cc83d88230442207a83dcf410bea41ec83e882b059a20a438b883120f20c4c82888a307e541ee115881ea0e738ac7128fdb0ee61de440e8e311c5e41cc40d907b0e2e20a444582cd105641f48178f730d9e144c32b8d6b08a611147e688229ad738ac71287730ef238bc83e87171e82395420c83bf1e6a20a440e803102a63e8408c8113103238dc30c8d6b050d41fe08b881ea05b32143c58c86a0d741ac40e502f905638947189029205e3a042538819023240b479a8194a0fb20cc367902aa0f738ac7128fdb0ee61de47a08e2f1062041c1898f3520f241c42fa905108920fca83cc83106260fda83bc83106260fd283ac20f1041415e03f9056a0e7207c40e811700fe3e0a838c82308aa096a837c433085e068a836c131025a20da835d01502b141a609981431c6d3f6e1698fdaa0cf0efc71b506588aa11344189053a0a620d2831ca27025628a2830c4551061417e0ca88550325417604782eea0b70cc419b8e32a0b30c4482bc031017541562368818a0a71e148255051906a1e448254f418e323d04418504f9cda3a1a826c83106260fe2818c81b008240c2825c7ff1069412640f81171fb1411e5b3861916d141163078818a087069441b504186ae0bf41bf50179036405c719807d01d140fe81f832f066a407c71982fd06f140fe1bd8377060a407a81cd0390ee540be8179028a07b20840dc80c9042140ee03e808d203d40e616b8fef105140de26784d11c6940d63c28800a067010c818c08b1f8940be41588ad0cb540b62b6816f104140ae3f48832a053195441550278ff620d2812cfc501162062811c833065e1062810c7eb1065407e1a583531c6540762df88b10b6d406e2b48559034e064a7ecc1d1103d3e362228f8ca01b40347aa8fd9014602f280cc81f00f63bd280bc0c9019a38ca80ac13b025e38da7f5c41d10653f667ec80bb10be3faa809c81f035e0742808c23f0bd6))) (q (q (ReplayFast.packedGroup 6 0x3e2e5168a3e9da328b45225109a2123b42764cec91da1446e88d8ebd9d7a443e88790f5a1ea3e667cc8f479e8e3e2c876d0ed1f233e447cbcf97213f427c87491092139435638990d4a21339c488450b5a16a208a801d003106539d673a8e6a9d8739d47614e6f9cea39ba8e2ce752389446e73a911a9d7b39d475e510f9cea443a87ace7521e93e6673a8f989e8f39d47a34f8b9cea3e2a876ce7521d93e4673a8f909f2f39d47cb509f9cea427a874ce7521d1427673a909ca21339d4884504f9cea413a86fce7521bd39c673a8e70a3bb1b8435951db8ebe19328ecc24905b9475e12483e8a3ab0d9c05551d3879e0b6a8e8c3cf02f1473e1e78146a39b0f3c00751cb879e09f28e4c3e307c1471e3e585049ce710440e04e6f9cde39ca8e2ce6f13893b0e76191c4a09f413c4e050dfa1be2702735ce6b1381471673589c69ce339ac73850e1a1c2328a731cc711cc53ae66378e62a1d743ac6334ebf9d7e319a878d0f11d7139a67348eb8a38743c461651c19cd230b2748cbbb1d213b065dd8ec0a37f2ee476051bd971e2e8a8ddcb8d174543e65c78ba49caf395c5bb5107a20e2dda87fd0ff21f1438e87190f8a14f43fc853506fa1c6429a759cac715b9439e5638ade9d1f29ec7474ecf94fa3a3a7c4ca7d1f1139e673c8a629d8b3b147674e739ce6439a827d04f134d39ae73589a6a1bf39ac86f4cdb994a32aa75bc8e11d6d437647090dca143428463250f3a1e6336a75cd0f3185d3aee8798c28a14b42946134cdba14a30aa735ce6b131d39be7358e6ea09f39ac82750e19926438284ccc912131398e63b8e629ccb31d473250eb987643aa75fcc3921d543c65f490f09cd32f9c8784e91979e3a42760cbcd1d213b9e5e58ee69d1b2f247734ee5978e3b9276ccbc51dc93b8e5e18ee2a23b2f04771511ba2362dfa75ecebd16dd446e75e8b6a9caf2d5c72b510796aa395a730cb531cc144165a88e609cbf2d3c72f50e5969a397a72ecb4b1cb9396e5a48e5ca21f443c72d4e59968a396a75ecebd1cb1443e75e8b46a1f32c7c87c50a7963a43e287dcb1b21f5443658c90faa1fb2c5c87e50f7962a43f2888cb132221444e5889110a1eb43d4889510b961a444a75ecebd221543d675e8b0ea1ff2bdc87f50e395ea43fa880caf322013e4e5789100a2072bbc8814f9b95da440a88bcaeb222d446657491169f333e6488c511595ca446275ecebd22293e665738ebd9d7a2b2a7a3cacf1d7b3af455d4f8b9d7a2afa747ca931d1d3e2654a8e8e9dc32a4477050a3951e3b8276fca8d1dbd43be5458ede9dbb2a2476e4edb950e3b72876d0ed1db542a65418eda9d7b3af485450ed950a3af675e8a689f2329b475ecebd14a53e5e52b8ebd9d7a28f284fca411d7b3af451550e99d7a28ba76bca0d1dad3b4e5058ed69dab282476a509da13a3b4a768ca051da53af675e8ed0a13b3af45034ecf93ca3b3a873c9e31d9d3b364f08ecc9d97277c7665109a2123b2a764c9db1d953af675e8ec8a213277475ecebd137d39c675e89c29cdf39bc7384ec39d8639c275ecebd1349437e4d48ebd9d7a2632827cebd132139d673a904e9dd332bc774502d99623ba275bc8cf1d6d43764688eb69cc7398c86e4e659cca40b2731ce6321bd39967329108a1d743ac87350a1a1424272875d0eb21d14286850909ea1d743ac7cb50a1a1423e42875cc3f21d5428661e90a0a1e343c487650f3a1e643ba852d0a5214543c68788f88a1e743cc7c550a5a14a3d1a878d0f1181943ce8798c0aa14b429460450f1a1e23e62879d0f31f3542968528f92a1e32fbc87850f397da43ca852cbeb214939665a18e58a1f343e487150fba1f643d287ed0fd21ed4446888910ca227444c853510ba2162c2c887511595c64452747ce8f21c93b8677091049dbf3b7c8834edd9dba446a76dcedb223942a68548a811db13b465018ed09d9327647644e6b9cd63a3275ecebd1d8139ae7358e689d7b3af475f4e6b9cd6336a75ecebd128e3aec4868eb89d6f3adc75988e4a1373fa484d4eeb995a3bac6548ca7194a3ba465888a7195d42fe02490be9d073a0c40f4f659eca20c2891d123106543562a490d4a0bb392c82e5025894e409285ac2132169390e721906e9dff1cfc77f506588ae41927fdcffb103d3eee7dd88229f633ec44114f5d9eba208a778cef110613a5674a8832a3733a0402651b7839e207a8dac607104546ce727832aa363391416351af9caa0ee28d6c211104146ae1058820a353081c41051a78bb620828d2c6051045468e7218580a3431824411519f8c06208a8cec5d31041466e2ea8820a3330a14414519787e620c28cac7f91069464e28d881aa323056440e518f82a620728c6c7a71061462e3d78830a313176441051878a2e206a8c2c7e510653a9e86c8ea6a30738f424c51818cb220aa8bfc653105545f672a872ea2f7391c25e4e89812a3a228bcce530e1145de71d8480a2eb390407b5173887620d28b8c209104145be21c8834a2db110441a516b8c7e20a28b4ce510df5459e3f38832a2cb073440f4e3f9c7e01a28b1c25d104545861328822a2bf098c411515d87ee20c28adc3fb10613cbe7978830a2b3096c411515784c2208a8aac4211065454e28c881aa2a3145440d514f88ee20628a6c4731031452e073881aa29303a440d51478576) (ReplayFast.packedGroup 6 0x3a6a736c83723f60b241bf52b9906a20cc41087b725713c0608b87171e0239b2945c81f022e20d42f98833224a08b4945882125721dec3be9049036a4aa48c4850b1cee448c3c187411f86406c7da52b9906640847848fe70a161cdc9584da99032183c6d48fa8a55b4ab441952b78f0a113441a4dad97520a545d352618616498294dce810092461a95ac4c3099638d2952c8211cee4a9471a512f88ca117c22c912f1c714a962cd91a6a45b11947fa52b1906a3dd48cd8db124314a9e9538e38a52b208c94a881d034e4ac40819160a563208c081881f022e208c0d388311066456444288350be64ac47498195245a07ac7ec522d906a20cc41087b720a63c243a8877b24ca48b47ec4eff947641a451c51c3970e2e6c5db8e8d17ca470c75f8c351d762f8c76c8bb117662ea45d38b97052a2e047198b7b05022de2958c8331062208c0d392af22b2221441a85f325623bfc45f881f022e3a049528e8b01064ad436386cf0d9a3fb4415885503264a6c3bd87d51fb2414c79981eb1f6a379c41085911b5a16da94dc819103e045c94d882103d63f6294dc835106220cc3db929b20a63c243b0900aa56b207c41192af034e45644428835256220cc2f98eff254a3a2c74091509bcf37cc6f352b39846309494fc34f06ae38ca67fc031242e463a682ca431da228ec76485a1131639d27a4c54d1c714a9608b8f829dff207c08b807f1dfe3a7c95280eb032a3d246828cff1ed94a967408049008220ac40c86cf20ae42ce414866d0c1e44b2958c8350be6207c08b81a7106220cc892822d256242cc7498f0920fa1e5c3bd882b1f861d4495250b3906608b489288350be620c474090b30f2e1dec7c18fc31d161d448a892a50d9e20aa859c833045a208489288350be620c494990b31e1220ac94f878320161d847e152b180fe3e0a957c81b103e045c03f8f829edb347468982431d463db412350578622415a945c81b01fa206c40f811700fe40c47e28e9f103201240eb882b2516030406188291f3e1c5c336860f21a1402e41a8ddd20154ab63db9020a5274a4c41952ab836a06bc8ce52a9836a06bc7ba52a7a33636c47ba52a59042207c7ec81b52312499482f52a398d6435c63452a1877a38da94ad295103d4a7e7408049008a206c36386cd2536206294ec83510621e0c6ee8f3ea537206c71a8e7709863fb294cc0c125164a5e7ef8828a52b207494a92971046069c8b09159110a20d408b88310f0a3cfc7f288c3105200c473652979046069c8b09159110a20d42f98117106220cc3be8f831fb201fc40d9297224a08b40da81d510423dd473b87831bba46347a09190a52f045c418882310663e0c03f881b1fb21dec0d3916122b2221441a85f30f0a4a5c36787d5105641947da85990b7e36b40f5905ea52f045c4198f8300fe3a2c7ec8885106a069c8a88e81032a3a4c0f58e9510414a560818822a5274494810529183d63fea947c83504662082946d1fb06fd4106188904106fe0d3c719528b8182212c06152898106049c74f528788ca45ea942c4ff09ea38d2941c819005a09b479dc0451e754a0641081b702ca41d2939c4eb24e549fe166837e9b2f16e46cb85bea4d7207c041926aa4fb45844429158a4f73ae4870527989de13e441c527796ce09bc5b4527594ce05bc532527389e220e2938ce8b22a149be22688350f661d2c832526da19a4562935c1271f0549a681b8e350b261702933c26b1ef549962b685691c71498e095881ea4c309a48a2525f832649760fd8fd8a4b733d46a08e32a4b3095c7775257903639dc7f65255903639dc7de5253898a2062928c0b51f05493e6358c69079a49361e58836a4972424019890aa4932ea45d3923d0c8220e2923cc6b1f4a31a2922ca3b027a28e2921cfdb0edd49063bd8f62a47f26f406789baa47b2ea43228ba6a477369c6d29188a473151c2a48fb4a46f369c6d185bea427484c3bb4da99b523c4a6f3cd931bcd48d638b90caa4673f6c166876f20871c5c4144ff99e82045c7fc8f59232200a48214eed9dda213c7b752318f0a16f2917d0370f1216f2916c595231148ae3079138a4533f748c6877d0f1238d2913c70f0e2a38e2912c1b11fb1424e2649092a4473b1c74e4e1b905220c4387918d1c3644f2910cfb50ef1487e61192031849487608b818aa43338e47da9218a43720c43568fc6a4331e0482552038dba480a90bc3a9074638da90acc6b0eb631a28d1cdaf08c236cc22d90d32242468a909c8c50ee148467e38828a3a34744209520f86fa222c1bd520d8cda20aa905c80d1f6a1dca845d06d211638da904cf791041481e79e8fe4a40b189c30f8838a4071b6471a5201834e099a8ffc8211df646228fecd4d1c6547ee1ad8361106d47e65c58b87237e47d28fbc70b0f023f928facb9f17362ed45d88e8d23e73b645f28be323863aec61a8ebe9d8f177c2f48ec6a3df47bc40e51f182ba38da6b2cd651c6d47be80a9190a3db436486451eb9e6a20747c2884f232147a61ed90c8a3cf0c0c8ae4e23a302388c89651e5972a2eba8f1cb95175547865b68b7c9d7b3af45c14e5d96da2e0a87ad0f51cb9442e8858e5c9cb343d472c5117a21639627a3cf47222d477e5669116a22b3d1c88a4e6b959a4452876d0ed157942a68548abc9f2f3e5c535509d94aa29aa874ca5514e1)) (q (ReplayFast.packedGroup 6 0x4b360a880bc9ff743742338eb69b17207c08e8f82a38f2d9c30b8b68a51b1c4c71ec61522d13d5e8cc88871ebd3a867508eb69d4b20ac40c86191d49367e5d48ba705320a3c41b4e6d874238da8fac81f022e3e0a76bcb7b04fe2de2747c45910713e7e5c08b96a523135c7444f7da1ba11a475b50c595a243126dccfb50eed3fc671981b91de9403e807882aa51f1ef43d9928e9b0308cc41a50b3a24a08e495450578cda415a94ac82302064a52831ce8122a14a5640e8823252a069c8b050af97520a5c5d35123a2520302949c7850b7d334e4c484d71315431688c9112a28313fc8a05295a52a208c442881d034e3d0a94ac81f104620d42f98833252a3f84418881d218a334c3bd877d2526448c74a88210f0a42bc8318e8b1a6a01ec041881921664b0424f902b230e04143da87b322823604090854724723f6471c919503763bdc3858de7035a160c2c48ff10b6e4af46dc8551105249cc3368e351efa20aa804c32d1c6542ce8318083103201ec69a8831106a208c4198fe12526448c3c28e9510421df43bd85f3034e045c7ec81eb0376064c0ca8e8110aa20ac0818f4324de42ca831c1171f0542be03f81171f054a4e419877d104620d42f987d3252634d403d90af0e7e069c08b8fd903d61d040c950af904242bc7ba8595022e3f62857ce771c9a38cc19690aea527045c7c14cd3903a323464e902d19b6438441a8833252a3f8463992151d724614418882310663f8441a92ad10422b2466992930f0a2c24570924b1682268c3a0873f0e7a3a4c5288c6114fe20ac5df885305560a8c1579063034e045c93a8f0113aa2f745d38b671cfe064c8048fe51cde39e494881f302ca05b47cf8e8f1a6a01ec4dd8cff180a3acc8e28b9120de3b2c8838ed7186228cc08192b3149627fc5308ed51a0a29dc5188a59214629245378ac514ba3b6c56c8a7315823e4c8778ad1221a2b0c88c910515aa444c5ba8f9b1cb646f487b8b71237e43945b991f4a18b207440d807f022e3e0a8facb8b170e47d27f0cf730da2206c82bc33b10553df61968f7c9b3b06cc80c51f39cba2e745db8e8d23c22e645d991f2a52b208c081881d252a208c0d39160a52b20744119295106a221441181a71e854a564198831252a20746ce873f1046415c4428233086e208474a86cf1056040c7a1920f06f620a47f087172189415e41185f3252a20cc418881d20ae367439f881f0efa1dec0818e6d1d16022403d80831032127c6cf87d50d9e1b1c41587851032412c7998fb5247241044148ff508ca11846d9845b1c6a15ec36d85892241410616690409b3f207c0418819093e022403f8e8b1046040c2f988330e7e40ac8918e952582461c3d987b51042367c3c2822f2282360409092390a8e3f648ca8e390376379c3858ef70b6e3fc42c185891e9215447ed8db91eae20e40178025016e38f49464d818f0a208440f808300f6022474585f3022e3f640dd8d9f1046040c0d38f01257a20a47fa8d991b02140c8e385330a6216246c5876ea2833ff427a8e4d1c6939b640f81171f05367640f881b00fe045c7c152c7890a20e2962c4dd1c69415e411881d252a20c4419873f0206207c82b91850d9e20ac9628f410e2e1c44414803120b20c4416680bd011201ec8cc837706fe410480f8d3f049a20d471985f30f0a4b1c6a58d9d23294b1694a88331046040c41892c522b243147ed83771f3e402445f8fdca58b20cc94a881d1046207c82b873f230a1b3c4158f091bda4b140818831049a221441a85f30f0a4b1c3d9900910423e7c118822f1e16206424f8e6d1d16022403d914110523c9486a8ffb24723fc48ca8673253e0dfa7fdc8191fea11946ca8fb51ff618d47f8514180f602247858819106a20ac01882cd208202f41bf91951a7648e47198d4b1b3a45a430d914110aa450a6cec75b10423ed4724811719fe0ef40b691ae9cdb3e7c7858819093e20d43c29059018202ec4148033005e00943508f251d324ad426b90d51ff6048491c85471d3e3fc43bb91951c7206ec33886730b0639b42db837f1c7a154436f88389ff7453c7fd8d9d0b6d3fee82a914f0c6636bc91050d59ca24352867c70b22931e1c7f250579036208c41981031062415c4148717229222148ac90c5219e3e7c7ef88bf2011452640d8823020601fc8a488330e7e20d4963882103da3fea965cfdd117e462a842c11d2109449e3099126a59300f401f8836a58f20cc3db8f08a58b20cc8928f08a587029c71952c190363a2c0419151093e206295fcf31254a38e295dcf310b22462295cc7350e8e38e2957cdb10b7d4a2e2f98834a52b208c94a8105103a069c8ac9161110a20d42f988311066207c08b928b0f0a4abc3bd877d24d63e0c7ec881900f601fc044881b257206ec0f58193032a1d04740885510561b3c93790b3a1664af601883111d3602f47a485b709ae029c817c4dd205e38ca7a4c5551e914ae641a878510421edc2ca90531e663dd48c48de7216216da957c8231062207494a881f020a069c8ac9161110a20d408b85f3255e4ae495e92bb105621540ca81eb1fb14aee4119295020a20740d39161106245644428835255e17cc95c883325761b3c8c24d05a38a3b2c76a8a311a094af640f8117034e064c0f58fd8a577207c08b81a710661d040c981eb1fb1406e01280bd199e) (ReplayFast.packedGroup 6 0x4ee62bd822920494ede1bf889b06ed4ed640f88350a4e22cc40e88330b0e204440d9209022e01fc7c153b390fe15ea98bd0370b71436e7ec886722c94c8e2c39322a5733ccc9d8c357069e480c7238e32a75f20843db9188a647207c991881ca06740cc40d53238a4e206c41488330a5e4c8c19d82cd06fe226c41a881111664ebc2f4889b106a20cc74e84550e7e3bdc9d887111f6a38e495c87b321b54ec64198db90eee1dec78487f11fc94ebe08b8e031bfe20cc2978527103620a4991833b059a0dfc44d8835102222cc9048f5304b217e499a93af1cfa4ec480988210f6e4c5a9d8ce051bfe1e147a4901ca75f14bc293881b10524c8c419881111660cec166837f113620d47ec92098446086c90452b990664ae471c87b31e1148d619d881106ee3f6c91a50db8f26436a7d6c8151f594eb618a9196a75720c418991969e4f20ac3078f26a037406c40e4da39c1e368c71c53a98b7e37ac2e053a7862202f290cc83510124862958d2b1101220d29d2c1a722b14e8e6b48d671df94e869ad80bca1e346fc5da8e8d17ca2ec476c8be321e22eb488e8be121e643ac61b8f8721494176183833304ea41727fec9bd13764b8c7fe8820a73f26f47b489baa73b30cc9cdd0a118d94dbe4c4809513153b5676a936ea5774aec410539984f220629cbca670abe29927d3c2131f4d4e265f290f11d764e229c9d39316f54df60dc8e9ea71b4e3493b8f5526f94e5697a80baa5774aec71c53938c522de29c8c0251d354e3e109937ea71b0cb41a5837aa4ef38cc7aa833306ed4ba640d92b525d14bbe977927710314e2e87890f3271330d475f538794763d2451c5377a30e3dd47459376a5974b2c418538587863d8a9c1cc351cc630cc850538196f618945bc520d878648329bfc22d04cd4df61a98378a6f7407c1bc537986720f0c7b153779cfa45929bacd8b1031419e1dd9066a6e7131440d5371a2a237bc7f6500f90361b0c19f900e9da73cdc8a94d719a1e35c2767d011046e4692682c67306ed3e8e4198fa31f3947ce41985df1d8e208410f8f50a67f20d43c186dd0f6e3cca9b5c19526d6062a936d26d10454b4e1a5837ca64f207c0939326a497492c969533da67a4cfc8f951f9a67a4cfc8fc51c3a67e4cf48e1533ba676492c68250f3a67e43ca88dd33b2496446a887d33b2496443a7ccd33b24963e627c8d24b26763e4284fd33b2496427a73cce791d9d3e2673c8f889ceb492c73a4ec3a4963b0a827d24b209d437e92590de9ce3492c7384ed1a6763b42884d24b221139be7378ed2a38b492c8e24e69a67e39a287ad33b249643d275ed33b24963af27a3d33b24963d1a878d33f21e143ae99e90ea9f174cec7c54ebfa67a3afa850d33d2141470699f91c09d774cfc75d50a5a67e42927cbd24b26763e5a88ad33b2496445272cd24b26763962876d24b267643b29b7d33b14614db699d8a329cff39fc5255327a64e207a9b5cd6f1a2638da9b4c33f067a46126f7cd931bde38d29b3d0d90f3241329b2c5cb1cfa06bc2f48785206e16f29b1c73f264a062a9b0ce8b1f054d7e86c83ed23194d762a5812510314d6e019881ca6b340442f48834a6af077c0604db98e7e36e29aac7d71e0e3d427c7c83308a63e3a9a9c18b0326335c68e8836a2c717c42f19162a6a3206c73b91929e53164c8d34d719ae23ca28cec821233622ec8ce534f9d02129c0c5534d84e2184441451f182c247c29a5cba90c862e9a9a4c113023638da9a3d11d1dc6478e96291e2a68b1b1c9a1c7bf20554d0610990129d8b3a2c8fa4e7d837616544104e799cfe294473c4e6fa49639bc4eb89d51cfa3b12962cbbd258a2efa99fcc05062a301a99ecc63264a318273fce7f2677289c9318a28a497492c40e4ec5a38a3b128e3ca3b0a9a28e293bd277238e20a299cc4d722f54cde6f68e34a57f4afc4105335a322213c74d52e1a4ea4b8441053338f064632998c8331e0e4552997cb6704e22da2996c317232d4cae2ef860aa65343742318eb6a4cf047c1d49266a64f022c7c15325878a1d044195323859a0cec1bb53218ec21e6c8255219a43220d298fc75120954c768cd8d9b23114c6e2ca8e9ea633208498bcf3123114c567a485bea6273f944618f3ea62306d477a528ba0224a2a987c1b122c94c363c3918c9cdb0e9c7365071877a05b40c75295903a208c94a810320e14c2e1e08fc8a5430e9c1d092a1260d41c641181a720e14c266cc8f12a60f0e9c1d08f04a5cb206474592e4a60b059408a81949b1f45446c79152a60742ec0c55135808a44d2980d0d71df9489608a9224a5ff0f447ea52f79036128497b52fd9cee3dd297dcdad1b3e4be60488e32a5bf115496f52f7a56a454297acf2b017940261999008a5bf1b3c96f882aa5e7060453f52d987824b62978cb7b11122de2977cb6704f22da2791cf2325db223c1be52eb80f63a7c67d80c0a5d339dc8c352e781064b960938f82a5a747144de89bb09fe4b4a971c9bd09fa26ea970ca671df629927a6c18d1e9a059471b4f6d83d63db296fc2cd25b54b766118c2506ca0d8c71952db9fc20dda96cc3a50252499a96bc989014a262a969c9a31d864b4c4c452d5804e027c05e52c5975222345d34d978b72365c96252d393463b0c8e2898b13763da494852d1906a38e47da878f20954b3e0b5803d031d)))) (q (q (q (ReplayFast.packedGroup 6 0x50662c38192a26b44d441552599ff23cd492c5417859a0ddaa0ac60b234a3cd4133536da6da03029e2c44506a60df29b6d12926da4f129fed3fd20d14d661278f3526b23a72a09c83308020cbc7a854119ff2094c8d2540f889220d29b9ce8100924dcc8a8540d8b8e1e248c64f1586263c52a05ccd7106d3d762e38f5ca8130dec1bb8309203d501e0ea9190a80b220c8b254038a4e182aa00c71727793f86419873f1e1149ee41a8cdb242a49ea8e4d1c9048d4ef699293bca74b4e944115379a6f220ca7b9cf731fc2206a8fecd3923f94ffe3639350a7fb39547a453fba02a41a42df53f59d024fd29fccec722aa087441053f79b6e20e29facf7301c645429f9cf0303294fc67b98f0d9e1a0cf48a853efa64a1d0c9f1882a9aa341d46a891aca7db35a48c853eb97264bc45c84de59f82379481353e9a2c207d40c94e13a13640aa9edd3db104136be6d78fb51c72384c3bb53e7904238043de9318a7cb4f9441953e3a7c620ca9f2c3c327c70ce47b153e1a516455a855c8210f7e42aa9efc7d51ee94f7610c8820a7b71edc2f18f74a3d320c417f91e8a7b30d341a48836a7af2074244848b10520eac8c753d58c3220629e9d35b27424f4c67a80baa7a74d6c9d080bb1a8242e29e8c823020a4e92822c031208a20a29e7c40320a5379e41a92310f0a379c79953cd9e6a4d3c250812710314f2e3a993c98cd61dc29e3d3c7011201ec8948f5501794f1e05d80c301263d52822d35b0056411482a53c59c6644a40539230a527050c09d9292a78700ac82290d0a783483441453bf8e2e1dba9ded20d0edd4eee1e1882aa6db02549184e638056207295ed2bd10394dde9bb881ea14342847314e7f9cfe2982737ce6f26d9424e4c4929113153f867f0834310653fe607f881b0a5604144114de98d4237a26d1ce0f1b454c863d19320a063045c40f52eba5d6207a67fccff103942de85b881aa07700ac81d4f0f9e1e207a7d3cfa710453eb67d68822a68b4d144195225a44a207a960c07f2581399e733881ea5134a2440f5243a64a490a78cc0891e314cd699a881ca6834d0440f4f7d9efa2062812c40708494ee61ed8e329ddb1dd4464876ea29b1cf48c2505b8f6e3dd2807cb971732403c5c9503ba6b600c47d48828a0f320c41899078a07b1cf4839c66d1e4d48d6419873d100a40aa6f8c83108aa4eaa6f0cde11fc9377e89d8ddf22713be61d5830f232d3a5e2509150a1134bbc844882aa03b46ec8fc4ded903a045c78f50dba5920642819c8230bbe469280bc83520223bca8dbc5e923494d960228190a10b421440e4d37956e39f455c5057823e09cc7bd4f19861a45129d4d3a91e3217029aec31506263f727e2c8110e2e3f6c86553239fb64eda904c81f241220d49918527116614bc7e285871066206c4088e9d0446113438b881b10224d74865882b1fb6415c0248d36a01f2e4497891e09b4738e46d18da70b81452e1ac88369f8b4c8c293852f1066177c9ae8fc510554d7640887170cda432a7e2c81b1042086c19d804900fe3f1284acbe3271148269048821212a149c40d881f043620749ae8f0ea12b48244108527103620cc84a881f04361df4408914b0e6a1ecc815900f26ca01fc8db500f8a4e206c40f821b0a5e403c40f852700fe206a8a5c8331022452c3da901710561d24361902aa02f20cc8a5932324122084293881b212a207c10d852f0676405c740807f1f89405e40f85270a5e206c19d9017043640cc727877b0d5a22cc40890db0bd239f40d792311bda1e1480e8daf244e38e474b8e191df237c42249234a1b7149c40d881f00fe46da8a5d2091042149c40d8833212a207c10d877d26ca01fc8db5095a64622cc41988110d5a1c5c3c287b0a41320cc40887b724121cfc78452098a4e22cc297858710661cfc41988111036207c90485e3103a42549ae8f0ea12b206c3db90950ef6452c77b8f30a297207c40d857b1d02045c8a590db03fe39f49d7532390520c4499153b39e62466c8d387bd0b2238e29b4cee727122f8c9daced91dca4b145d64f1587aa0ff2991c5271036207c99182291032022c0938f82a6472074991882b094a3c5441985270a5e22cc41493b526d21dec3a4881f10364ecc2a582291e1d4ece2c38527103622cc2978811276615ec11490731c721c2c81e93b7212a426c8fa93b7207603841bc844d1d3a4d642e691aaa07b0b5c86550739c5e41cc84a93b69e2b161c41985270a5e22cc414932310564ed49b48749103e206c1148f150ab240f440c808b024e3e0a81ec4a50a8e15ea993c5df206e17029a1c8330d864d0a78ac527103608a44158f15094a4c9c40c4f158a4e206c114858710561d2478a857b0a8e4c9c40c4f158a4e206c1148e030ef620ac2b8887f1e2a36c46d98dab0aae40f404581271f0540f64108527103608a42c38749105222cc29785250a5a204440c881d022e404c6f685c10b764d643c9903d0eee432c7ed8dbb276e20e482d848322ee453413f86191dd937b626f84e1229d4da64198749103e206c4089369230a3c249db8ded0d92426c16b82d50596432c2c387110e16207481c8e271c724ee4410821b204a40c440c85470af64ecc6d88db31b563fe48d5901104663a727fcc0c70196033c7fc90370b761e2471a909322f54ee640d85592772151c40c82292061) (ReplayFast.packedGroup 6 0x38d2817c9891316029c81754c1903a046401594251ab23a6aa12c81d005650927d0c81d1f4221e47b554bf87820ef480a54bda0e24fce1d083a726924fcaa59ce8d1cea518c76494b31da952ee77d8190a1432e4441489a314a2207496b92452651528e61a911d294642828f3c3db23cd52e63c29312a05f26244c58cd326de40baa5bd08b232152bea579116a96b42a473554b3a22e52c67c594af9d6639aaa56d2e31ce93b6676c9464a9573b247c554a98f7a3f9a904d2091045513641a84032899525e5df882b1aae42bc95194969ef33de441151ef877a0f048f754a794ce05a45324f79900e3de2a52c277227d528e61994712149525684e8e5b215251cc7358b87222e5252a50d1192901527e6508eeaa7073aec8529382a93b2e1c99e549ba8e6396c889911915a25266a3a8edd24ea4272a4bd3891d7152565d094939cba2e748449491976e5242917d22f1c6952467489368a91f394471b548d9a1e344483a548ba23a51c2a44d0e528d1411e533926514c9516e4148b91210e516a862d4731db6396ca3a90c4a8b72e6ca2d514b86ba452aa3dce5b28f54cf699e8e5d27d62e7482354879db651d2a42d0e51cb651a4a3d54839cea3b22977ce751d924bbaa40d11328ff396ca39547d9fb644b2a3dd473271148fe91f89baa8f343a476d947515a2446487e90e528d24e24a398e5b28ef444c8888b071cd649d4759d09d2151446e7a0876ea63f20d498c878d263d4076a2288289dab39745ce908917624ed45d69465223a3aeca388c35214a30cc807cc7321414226844900ea65f4cbc76a543ba8764072878d43b21e14cf6844943b2679470ea1d91c2a6774cbc99d4d379a6e4cbc844911aa21f34dc997910e9f3334dc9978f989f234cbc7c8509fa65e427a884d32f22113b269978ec89caf422472b51e1a1124782734d43b1cd143d669b932f21e93af669b932f1d7939768448e5c9e8f34dc9978f46a38350ec8e04f97a65e3e5a88ad32f1a6e445272ccd37265e3962883d089220d43b69978d3721d942a669b90a89f133e2469b8eb2a1cf34dc7c490e6a8eb34dc5605473a1122dc2a38d43b17c139fe73f8a769cdf39bc524546f9cfe29e2a36cd37158551ae69b8ac4a8d342245b95467a1122dd2a32d43b17c5518ea1d8be4a8c339bc523545f98e649eaa29cb9b1702411e5db90469f3f4e047cf523f937a48fca295209a4123eb28f5cf3523d635648c754258232463a911d223104542e603d90b89bcf171c6f351f98a92151c71c4f399e7220ca9c4d43b17162e1c5d08bb51d1a3a449c491f917c64faca12545d822e3c12994cf891cde39fc844932f1a6e29dc8518ac515b247147658ed51492297453990ef15862b54880910d220a2dd45218a5914de3b6c5608ad1220643dc8728b7325e23acc8538e57237a206473a8ec91f16427485491df2226396c5b88b8717362edc7489369172e2e0472e9087222e4ca47cc545b9702411e5cb9369a8764da29f7c73f27dd3a1e7ed8f7306ed425641181a722c14d1e8f29346a6d32ecc9b44e799036129c8c352ef9cde3e2473f8d37211250ec53b90a3158a2b6487390a7220e29445248a5d14e643bc5618ad5220244348828b75237a3b4452c8a6f1db62b04568910321ee43945b98b8b173e207497791131cb62dc45c38b9b176e3a4473c8b81258a2e5c84a52ef9a6e4bba67ece711cea3adc4de89bb1ffa33f4743881a9cf339bc73f8f892876422469b8eb314ee428c5628ad9214e441c8dd8a511492297453990ef15862b54880910d220a2dd45c48b9f1d8220747688a5914de3b6c5608ad1220643dc8728b73170a2e6c5db8e8d27122f8c76c8bb3172e2e045b88e5b22264bbe88c91df15c242a49228f8b21393d5e7ab88289f1339fc7c492ef104239e49cb8a7ea5df39fc93a8f889cff39bc5288e7e9a6f34dc40f5089a11220a4977904710553e2653b8f88a26720c4407877b22653fde7fb88229ec320cc2228f60a8b30b2416888369cdf39bc997ca011ff227fa823d047265e2062a2bce4d1ced416e41085ef20b54cc63eb9330a8ab20cc3de902a9c5b38b4714904aa8a714044105451a4ea29ba978cb8b173e2e845c892f11709513e56a8f9aa73b3aec8528c35273951361e98ef2a70b4e14419544b87823c0a865c813219551260c78d732691511e7458f82a883510441954458cda1cf43b75301a60220d29ccc6172731510e80f916c9f9b207c0d78fcca12b2ec45d68ee71dca4252a20cd6d07764552824c81f04424122a1fc2211cfa4122a1ec8330d9a1dfc8c2543b97be3f6c5ee4fcd843241226c0cd811f9950e694591251e6550de3f791850f6e085c4105435865a0d2c1c15433a592451aa18d3250fb64cc298bc221103a509c0d381171ab24cd29ddc4a12775370e3c48dc91b86172498b541d90364544a0e8fbc9c4346147109020a85f20cc81088c71e113f268a88dd926e135666b0818b1ab23f22a16c66d1a0a0ce4415542b8e2e20a4018881ca8533cd42c39158a84f20740d38dec9b17207c0418d8aa84b2e0476c8b9d1761508e7a0879d232d50867b98fdb276d496e05d925b0179507e18a86ad1052114c19c9416a18320248604e2b9c56389c8c453c586024f1267cccf91fa538be71791a6a83b1b2c73b541b9ff2040c777534fa69e20aa989d3131061)) (q (ReplayFast.packedGroup 6 0x4464889947f170e4e245d094932696445c9c394b09fcf059c73655258e6254947f351efa3de062aaa1c5692311550640e94b7106e0574736553f8fea20d2a90d521231d54f62c285e11d393b6e418830f1db554ee08b881eaa733d047ed876eaa2311542249510aa6f45740f49190a3f7308c8fd8c24aa6b4d6c9e351f7a3ee20c2a99c66d212154c62f582551d3954be1be83771a42342c41b552da136100c78450cfa19e20c2a95c4151c2554a688d93aaaa43548474d55279e6a1dba8b5d16b105154967138772a27f2064015913ea96f52dc40e51fda19247f41be511d900a4472a91d19706ee3d04a865521829635627f0c8131fc1547e8cb8d5f219154769b48eb89df33be4418501d9e820eac80e551baa1620d2a8ccda929cd52e640594b8aa2f20547e354eba20a53aaa8ad0e120f5544e9e1882aaa233de441a550f83f6064a774cf3529a1517ea2f8ee8a4f749ec774507ba0f63ba266dccdb1dd14ece9d98820a8cb47947728ebb186a5194807550d9fb6432aa85c7b70bc63ccaa84c5df29ed541e41586cf1e4d3a3e6de8e8f1e2540b63568828a91f523c9325467a8ce2082714ce291c713ba677494c52059455e539946ea65f290c737546d90661efc8b3546b88023d429dcc1b32771475e7518ea723ae0722812c3bb20494b0e0ec85bca12f425c40f52dd9a5e4b74a29536f9312262c9b792c2a8d334ec6a09016a8cf49940bb4d639ac645ca980d2812601519661991e32149518ea15918ea45700ac91550899cba4222a7ec5c729f9428e2e29032a3db47b42de53b5a95e4ed2771c0250175478ea4591e31dc53b861198266a8e3515471c4ebf9c664b74a6b50eba8fe5372734ce6921d547068e08ebe9dc73b8ca38546fa8de3b8273fce7f214551cea3790a29cdf39bc52f4ed19cde2972a30d46114b944268848ed09d933b2476850f5a1ea51ca885d10b28e53b9e77394629dcb3b94a324e619cc2519a72fce5f28d13b86770946aa147428ca354edf9dbe51b2877d0ef28d93b36766932ea92f354ca4b5415a82a455a8f5c58723d537a66f48830a413111490454fda9fa208aa7bd4f7104551d679a9474a56f4adc4184f5d9eba208aa07d40f104550e611b9438a81b503441853cb8e1a4f2a991cff926454f9e6fe93e6aa0b3dcc1a255039fb60b62a6fd4df10455396a6294e4a82317aca08535fa98a4d7a6cecd9d103d42067b99080aa033d54891514d90661b3c8a654ff94ce05d453254fd8bbe3a72a7dc833077e3d3aa29c82917263b5ca2954e998d210a4a7454f98bc6537a9d8cc23276230927c5cf7d1f1551ee889947aa9ef149c8d24f0f9e1e2072978cb9f25e22e4aa3ac56f02ea064a76ecedd28e93a3e6c28e8ea9eb117c8bd50dfa76a399484c4ebd993a4382787c81f04523c3a72dce7d0bd248c2934c5931c69370e6e192689d1b3a34a315105a20a519aa79c831074253ca76dc3ab22b9439687b90e528d243a476d947515a244648898e5b28e62e1c7c4906f220e2e2c87c94791daa3ae488b8c6b18d239ac3aa90a9208e42728e3c18b077e4daaa48cb9729213fee7fd8818a68f114c419926f2629499e1e09266a11f28ec51c854f211d35de2e28d76a56f1724a6292b71fc93b2e73f90a328d62b647c9910d220a519c8e28ecb265e39bc52e8a7321de51b456a8f9b21ee4394a348b8b173e39d47648ed114b229bc76d947515a244648898e5b28e62e1c5cd8bb7268e3e248378e57237a3b047be91c71d7935de2f4860a9f173e2c764904fa09e35dc86f4e91906a1f0c74852c59e82463a748c8350bde414a760cec11d224b145da54d790562efca6b50b18f6e3f046f390b10bb93e7e90f8f9ea45b48b440c539d99a638d44c484dd131544767da8feea76b39748448b9d17662eb49da911d28ca51c49ce54f387b24572a78cd3f1edd53be9518e49248d53b67ed876ea9d746f4a3c533390621a94999549590422c1c8239113292953a663492a3084e4a02787c1171e1d492673f90a328d62b647c48f9321fe441ca3091c51d964cbc5218a5f14e643bca368ad51f3643dc8729469171643e452c8a6f1db651d456891192226396ca398b8727122e84a4991171cd642a484e8f8b1d9239d44c4898b09b2136c92454e78e661d1471c54e5a1361054784538b9cfe428ca359461238a3b2c9978a4314be29cc877946d15b6268c8278ec91f16296c5378edb28ea2b5c880910d220a519c84e90a915a6440c87b90e528d24e24a398e5b222644647a392d715c1532e5de8d45299552c676494b0a68f3a3477392c517613af6a318d371d7a2e645d993b5268e5194a38938aa9c73cc42bd54e18f6e1fbaa6fce9d1166467aa6ec82b177e367c9c454db94764ff451c54d997522e9c8578299051e422a8e1cbbf1d824a8c75c882b25ba470a89ececb265d4c36418870f261945ae8b588a92279535e6d69388a41311349044e3d8e2a38f2a5cc8310b8e52e2a6ace7d0bd24ebaa69cff9233d534638b9444a99f17a441a54cd9d721d9c63554cb974e4e22977d1c51d964cbc4d180a71a7e262c5bc92eea99320843db877b2631470ea4b91c31c6d531e4528f4ea45748ac40c540f8b8e40ca915c03126b650ac9158828a907520c7c554c5902e20c4a628833100a503aa62c817089e20c2a61ca6f290e2b427cfd3691f3e) (ReplayFast.packedGroup 6 0x44446ef947f0ed242246188c6b2a3943c65838ac913aa206c41092e3238a44f45288ed114ea51bc56c8f93221a441453f90ef15aa3e6c87b948925e22e4441484f709da421c5c28b9b176e3a3427d8f8920de441c8de8f87106636b48788a6514de521c5689119222651fc7ff93251c2650d28c9d1931f963a2c40c9165005634447c250f19a26343c8b28e9b01664b4a89fcbbf04322c1c4108221167e0c4c78c91c9227e344c68791651d3602cc969513f9592275440d92e3238a44f45288ed114ea51bc56c8f93221a441453f90ef15aa3e6c87b948925e236b45da8e8d1c9e2e447c4906f220e46f47c3882914ca29bca438ad12232444ca3f8b8717363ffc40d8833264a0624815909b286a44fc8c95435869636b427684fd09ee421c8d98b8105260a3414e8b97286a43c408080f91d7241b49c8924e9fff299453f89a31592206c97189d503224d9485d88191d16132c8b2939d1a2a3adc618910f27163b5297bc833102608644108f0f10360c4c39e907d21364bdc7ff81911d020a9415982b722a63c6427e91c9069646ca7ffc31305620ab415a8f191ffe472289fcfcb1d1644fa8e4d0b91c6606f48b252f79a26343c8b28e9b217202cc19692d29a9f49544198ef9044208646ba83ab105220842e3904d0bbe20d41e990790b8a556453f8b91167e2b845838ac91f1241bc8838f0f13aa206c97191c5227a294476889a32676296453a946f15b23e4c8869105237a3274647907b21c23e1c4098c73074e3d0473692a329fe42bc75c8a6f1dbe2b547cd90f729124bc47608bb51a82521c5689119222651fc5c38b9b21062efc80e873d0cda3cd42fd85850b1a4d0c3bc8c3126d22e5c5c093811a9e4bdc73e8819010645926a7c3bd1042206c5bd8b79270236fc31592f71f6620648d3817526c9420e6189388aab3204c7a083130b0e1cfca86919f2ab23fe485c80c124ee3f5e67d91649a833d04787881b0d9e30c45df938928fe444c88c8ad1290e29fc2c3950d2ad544a604491289aeb171c9d54ef98b8e20749d58f41209a495441983131df220a44098d75117a3c8c6a0858721965434ab58f8325823fe4a918fd7065a34e485c4f2390663c3c40d903d1b1620626a0c81327563d04189905f1e6a05440d381a50352467c6a08ff9007a063492194df272940f641586cf207935069d5904d1abe436418994df233e3fe405d80bd272a022403d8d41111e0b2492d91fd1e464bb4841834f1a9e342441a8ea72a1646ac8e482449aeb4eac6ba8e6d1ae602247c14d759a263f626b9d04d27560e9c6af8f031df220a492a88331ae635d40ba8f8300f620842ef8f0f10363e0c7ec8d8b1cfa535440c91a7106a13f480f83d3217246cc7b9832d207a20aa92ac313089e08ac2e288bd0b8e20747878f711fb241349d58e8b011201ec6af83a724aa39b41dd915b21720f4c69c8835101a36d4ac08d731e0605d4a6a91549b6b113c77c88290626161c9f795292a7219b41c08339105549561158d8b1032113c77c882927563d047ec8e7d1ee201ec0448e8b1e1e206c82683131a22399c68992552b02161c9f78db50cda50b44158ff902064f94409955eab03206c0c681931e6a05440d395811ec61094409919f1ff247f2ac0c32f27ea3fe492d4db59b6a4f947b18f7320e536d640995072196549c82f5255903620844148e8b264a0f0c906882b20e6541c6b5860f1ee61b2c7d191fd1e0e3fe40598f75231249547c28ddf0eea12142438dbd1b6a3eca8adc32f204955feabf915aa6134c247f6557f912e4572abed0490442069ca6a817520bd48d63679234a55f36ac957557b90361b342639150aa8f206c29384e50d461aa492b4f9590361b1c7ca5201903a4804aa381a71a1655e680d9352a96f1154081826699e33dcc22a83130206099c80d8d1d2a5d33be80f85e910693bf66f19370aadf0d74ab74d71a02a35c46b98efc99cf0cb485c4ce1903a33846738cef19e206940af92a1296e0ef40c955779032206c95a8e352612461aabad10315922b4297ad05900624bd2ab9c10101f220daab8ce810321551679a9544a17b1b3485e556f86b24b22ab6cff906264b6aab5cf7306264b6c85694d2a00f20a4803916aaad3208473b8e350f7e466aab3c8331e1e206c409914caacb2e6c5db5563911e5164ab0c35d06f955761bc835d2ab9557e8cf88bd1ddd4bc65c592f0a9fb2044a7e5135a64a1cfc39e9134aabb516441b835906f1556e02288190a4e4dca976c313203e1124976938ca8bb0864a2e5559a88a54e47ff882aaaab55544115557890a4474041881ea23b3c3c40d849f0b0e112441a94c51fde48e42bd8ff520aa36cc30a911caaab148c2f6919ea23b112441a8587223946a67e9887d23514cb641883ab2659554e68390131a2f00c412a85eb0b8e20c476d83ab08923c847b58d171ad209148e48ea6aaa3208478191aaa0e741cc41554eba20e53aa901d20306f94f3e7da93cea7873c949e1554f87420e9c9a48f04a79f3c1c9e7554da9064272aa5ce4b25653d160d38f44a383470475d8c34a77f19b49df4d77901a35daa52c81902465292aa4c0b722b9551e08b881eaa8b41a48c854b189b616ea834d0691ca23d229a5ce7f15b23e4c8868ed114e643bc56a8f9b21ee39847c4906f1cae52245c590f91d922964537948715a2))) (q (q (ReplayFast.packedGroup 6 0x3e2487f8529103234a469892b3205644dc90586cd0a263df48d1902f213e3fd4a75854714fd54de56488331e1e275440d939f238a44f45288ed10b8a268c99d8a5914ea51bc56c881d117a436404188191f1220d479a85872322463c790953714fe33246b480af10522e445708ea721de262481e8f9307ca2b5473a8dad21fe473c7cd910721f644148de94f90432399c82f816f02be05b40a295450e621ecc3a58e2d22f953e62c38a7f0b1a1614528883510663c3c40d89d510423f043db8757246a2efc6189479295628ec2ce85531f664f6aaacc21920253be677c881ca6af4d5c8b24ef99df20864410925510663c3c40d88130b8e413486c955929f21b346ba8d39086a542c1a786dd217239dc9ed8e7d22c935d692a88331e1e206ca7c8c310d8e1b347b98ef9044208646ba955910421edc91a8bbf1056171c2ef8c8f10260eac5c88829074e0e847a089d525c62c1c59f8c9d0626308c78d83811ff2040407c950d233e29fc5288f351cba517c56491bf1c6e3bfca5391c5227a2944768947321ce2b64853910714e643bc56a9101221a44148de8a4314b229bca438ad1220643dca4492f11d8217149ce89a31cea52ac84e90a923be444ca3f8b8727124cf45cd94d9222e2edc74d8f991f3e00ac7fd51bf960e3c3c4ea881b10424b8c8e2913d1da251cc8738ad9214e441c618881307562e4441494ff215e29cc8778ad52202443488291bd237e17146a089a317364cec5d88a591db229bca438ad1220643dca4492f1176a3a348e04d41960e3c3c4ea881b10424b8c8e2913d1da251cc56c8a7321de2b54880910d220a1b342e289a326762964537948715a2440c87b94891a822e1457093810b3e39dc9ed4e5da4aa3be411082191aea3d044198f0f1036556441087b7246a20ac18994f91ee60e04a868a7f13aa4b8c8e2913d1026171c82685df1e363fe45288ed128e6439c8cf8f350d8e1b345df9215191e0eac5c88c73074e0e845838b3f193a41e421683d308622b842e2939d20de2b244d18e75220e2b6499d8f9314b2443453a910521de46f456a8f9b21ee52249788ec11cba0ef494890b922ca53540ba91af053e064272ecac9184638dc77f94a7295629bc84e948721522b4473591df2222445ca3f90891cba2e1c5ce8bb71dd553e692a88331e1e206c77c8221043235d4aac88210f6e48d45df882b242a171c82685df191e204c1d58b91105231cc1d383a113aa4b8c8e2913d160e2cfc64e8313255a3a5470587310e7e2b249c392e114fe3e24521932f22ae29cc8778ad915aa429c8809107221a44148de94f91f0e41e41e9843521062b8471b8f9b1c9243c452890f71c722964a44939314de4bc45c294871d822e6c5688bb72232444ca3f8b81172e3bae7468bb31db23aec618838126d230d475c90e11dd6328484c8e65273630cc852948b175a2e9c6d6829b1e324722a7cc8210f6e43644098f0f1036542c7e08dc10eca3ed4a7c919f2aaa48ec7fc85291e1620648d18f1b069e34e436e86d921724f4c95a9165229e39f428493daa10749544198f0f10363be411082191aea556441087b7246a20ac85783ab17222cfc5838813255a2b247c489d525c6471489e8e950e62382c9c3932f074e4b848ab8ad9214e441c539873f14fe43bc56a9101221a44148de8a43264a2efc90a85c7209a177c6478c73193a3e1c83c842d07a610d42188ae10b8a3e6c52889a321ee2964a448a6f25e2521c5da8ad11d1a4464889947f170e420c75c90e11dd6328484c8e65252242e48b28e7d2156424c73a8c3129564ed2948c821065a0a448d791b302ea13f48ce5235a46a20caaacc5c7209a49544198ef9043235d440983ab10520e9c1d08f4110423c3c40d8313106a41e41e985c52ab220ac81e901d0e7a19b440c934320fa1de4041802b1e16426c8b28f85017e03e46888cfb199e435c75181c5038e473c8ea80a90b424a440a2834b1a3e45caaacc5c7106a41e4528925510663c3c4ea881b1df2086441092e30b8a268c99d8a5915c23274647907b21c241341e985df044235d440983ab105231cc1d38f41062655646a78d571dfe43c468a8ff90bf64b4c1be837721720d641ae924322ca02ec7718d111a26054472190da9a2b20cc787881b13aa08641108b3f172229444d18a7f294e30c468a881325ee557a68acb071592208497191c5227a3b4453a946f15b23e4c886910521de2b547cd90f729124bc4537948715a24464889947f170e2e6c5db8f8920de441c8de8f870d9a1b3c3638d15177e535c9ce8dad296534563678bbf18622c1c5648f8920de441c41092e3238a44f47688a7528de2b647c9910d220a46f48778ad51f3643dca4492f11d8242e48e4916520ba39f468a8d131d6e42ac532909314de43b488791151a6e521c56991df222251fc5c38ee7a1122e6c5d991e5176e3b9c7728ebb267a528a97bc58d0b0a3cd4878883310263c3c97b913f232543c61968333239144fe1108b3f04322c1c56489d51036208497191c5227a29447688a7528de2b647c9910d220a29fc8778ad51f3643dca4492f1172220a427b84ed210e2e145cd8bb709f62efc79a8f8920de441c8de8ec113463e1c189913f273243c484990b9239239d48b28e4b20ba52ac68a8d111a2639dc75b90e91d362994876910f222a521c0198ad323be) (ReplayFast.packedGroup 6 0x43dca75911329122ea48578d9f28fe2e147188e6d2a8a058ca498a3b14ca39628ebc58d0b0a3cd441a88210f6e3c3c40d8e3323ae392c7a08e771bca37743b49006a9bf20cc787881b106a1edc91a882b0bd242e418994df233e3fe4294850b01823a5467d8e331c9641741998e77103249846f28ddd0eb21d843b19006aa6f495464e8ef90892323ca2f8ac91f12115459f8835298a20cc787881b13aa34a4698939f2566471489e95371f06459410c8e7d0bd2208458393db0f6e48d44158bbf1b5a3a64a6f919f18623fe42858e950e621cfc39b8a7f270e290c997947315b2429c883881d14a2416452c8b9114ea43bc56a9101221a44148de948314ca54340be91d69d3349544198f0f10363be4224883510421edc91a8bbf105639f49ed84ed09ee2c1c4ea91c5227a3274647945f1f12115459f94c51e6a161c2c2858d1e4220745288a7f10522e447689473210e2b6485391072376475c7a083a1074e543474c8c3129053b6e6888e6ca3af55fc8c881dd1ad234448eb5537a4aa20cc78789d510364e7c8e2913d1a5234c49598c9d1df21124647945f15923e2422a8b3f106a53141898e8b01062064a9b915d1e823b6c79a85870bf616142c68f21103a294453f882917220e841d38ed128e640f456c8dad2a1a29cc8778ad5220243fc8838e9914862964537948715a2440c87d9105237a3a5c5df8fb3160e30c4a414fb384323c0c82f4e9790361b3c74b4e999e1e206c51d8a391dfe0ef4a6d859d0aa6517439b93db10423a647d95483a38a44f4768947315b229cc8778ad5220244348828a4314b229bca438ad1220643dca44938928fe444c88c91df15c242a42e292d7213a268ca41550da9fe529c7364edbaa6e0c4c8ae8f41010649544198f0f10364e7c64e8ef90892323ca2f8ac908aa2cfc41a94c513aa171445e955f103a29444d18ff91db640741d3933b186220a45c8882b14b20cb4a868fef0ee21cc439f87371fb629fc970837f069e465481385a30b4a1e3c3db898b15c238e45848ecaaa1b20cca62901d10560cb45df8c31074e0e84787881b08aa557c2948ff91346112441a95551e82020c6948d3125664e7c5648b3f13aa0c4c3ac875b2a1a0dfc6a58d4d228e39b477f8e49294e3ed439b943d2aae40bc53f9329160e0864733514790560ef48a391af1e0606140ba94d51fb154363a58ac91e1e275440d939f238a44f47688a7528de2b646d68d291a624acc7c48b3f226e54349c38fb525c229fc7be8a6f21de521c8278ad529564404aba90ff21f6441c88294eb237a2b849c59559160d54de04188191d1649544198f0f13aa206c9cf91c5227a34a469892b31c9e327477c8449191e517c5648f8908aa2cfc41a94c5062643641f585c5117a29444d18ed12676296453a946f15b254dcaaf95551ff214a46188dc110422c1c7e087b72a16429c3a587590ea248d41a7910710562efc6d6832d20820dfc4148b9124d244dc95d904725a229fc7be938723764e2a89bc737226d49a64108f0f10364e04843849b09ee461c9ed86cd24d1370692a8833117a3be422a8c311e1e206ca62955f0a523fe422488352aaa2b244ea939f238a44f45288ed10b8a268c99d8a5914ea51bc56c881d07d6436404188191d1634a469892b31f122cfc189821924ea3f347338a6f15c23b7c7c98ad521fe3e6c88390fb220a370484d87b7161243dca448b8b21f2431491e8a7f2aa651fc889911915a23b7484e955710523c8401881a51ed602f46b48ccf1d4e0f941f391cd239e47540a285a1131602a484f8ce51d41555e40c8f0f1036127c74594c51fde555c3ab8759247220e42bd8d831fe9554e4198f0f103629fc24f92f11d8214a42248835298a1154aaa8d291a624acc5c394d70d9e39e47b495531722559490555539ff220741898f2100624bcc05e9553235548f692a88331df2115459f8d291a624acc45e8c3114a23c3c4ea881b273e17144d1933b14b249d45378ae1238a44f47688a7528de2b647c98edf15aa3e6c87d9105089220d418994c51d16020c86c955f2aaa37043db8b0921ee52247c490ff220e2e2c87c90c525e23b0484d85291ff22064a438ad12232444ca3f8b8729ae1b3c2509187247a36b45da94cb241720a490587591fdd532e18992551df25314224883508aa2cfc787881b2aaa557c7fc8529043249d45708b09247a30c44ea939f238a44f45288ed10b8a268c99d8a5914ea51bc56c8f9314de3b7c56a8f9b21f6441487b94891f1243fc8838b8b21f2521c5689119222651fca658f69103a0fac01882cd25b23dac05e837f1ad2342468b9550a47b30c44198f0f13aa206c9cf91c5227a294476885c513464cec52c8a7528de2b647c98a6f1dbe2b547cd90fb220a43dca448f8921fe441c5c590f9290e2b4488c911328fe532c6948d312566535c8628bbd27122ea45d3923d1a961904847837f24921d6481c54cb9a5234c4959832d2995482e414945b0cda183c6c4865ca18b1cf439f94d714fe43126e0c8331e1e275440d939f238a44f47688a7528de2b647c990fb1f1243fc6188ff91a5234c495988351e66412c91a8dc1069e1d2c4158bbf1b5a0cb41bf904110522e44905873f0e6e29fc7da93871f1653aa905cfdb10663c3c40d9235105636b45df89d5273e471489e8ed114ea51bc56c8f9321f6)) (q (ReplayFast.packedGroup 6 0x3fe408191a09a7b47e46c58818aa9b471489e8ed114e643bc5218a5914de521c56b8f9b22062b8456990a925ae55326a9cff900f653ca72ace5510353f8e1c0886d06f537566ea8fe29b2336446e68dc70b824ea46c991869b2336446cd9186a83b20c47929228a95f20845849275295d53ce7aa937a9e2320cc19a8f10a98f20cca638f629cab395440d94f32839534e11582191066208440890a2a9ef178ca7b4fc190660f0c19c8f4ea9f720cc1df94fb113245526b1cd63202d3c46419821d1e213ede19c8fb69cab131ca0e54f3897e3b4e769881aa3cf39f48b2544d9066113c2f585e9289a47caa87d50f22a94ffe6e293fea6df53142248ff7106955eeabd93709da739dc7695405a80a3e0aa9bd1411375513619a832f106a407ca268e329df33be408b881ca4ab206c8c391271ced3be677c8455167e112441a94c524aa20cc787881b13aa32741898ac91f12171c647953728be349c6968d2f26de4acc8f3821924ea55647c18e6715c23a2c04185e90b8a492c40c881d14a2268c89e94f31da2455c5398ad91f2643fc8838e551f821d5ca698829172240f46a98e371cda39441e08f4b2afe4e1c7da93991a7234f45218f7d16f2296473891bb14de52ac76f909d15aa3b747cd8ad121f6446488290fd171252245cf8b851d822e6c5db911d1e6a55548cf8c311ff214a49b493d323462e5c7428b810a8e51fc53f9476a23b3c3c40d8819207a2074745918f006602cca75818b26c64472a75c2a9055e0dfa6a9cf0f1036206481e875b24ea2944768915715b23e247c990ff14e6268c6968d2726de354c0b694eb077a42bcaab8f352831555e787881b103240f440e94f314a249d46968d2726de2cfca6289d52aaa467c6188ff90a52555c53f8f4d1e0a338401f803d28f645740a89539017a34ec04c8d3f013e0dfc41b82a3236151ee768915715b23e247c990ff220e29cc8778ad51f3643ec88291bd134634b46938d3d24b62de40a48b8914722e7c5218ec1176a2964537948715a2446487e9489170a2e6c9b48b97170251fca1dd11328ee2c24a5694aaa9a7207418983ab1e4200c4abf8f3529a6496aa75cb3f220e3c3c4ea873d0e7e1cdc4158bbf14fe4e1c7da90af21de290c7be8c3115aa29647388f9b295643ec88294eb28f22e4487c8ed717113f0692a88331df2531422484550b8e479c10c8e67106a17a4aac881d1caa2cfc56492751e1e275440d85c5249644f45288ed122ae2b647c48ae11f2643fc8838a73062654dca7989a31f06020c40c8d2f1a4e4acc696936f193a323ca2f8fc11cda0eac1d38829172240f4a1d90af0e7a1cfc39b8bbf14fe4e1c8778a4315aa29646188f9b14de43eca43910529d62b448de94ab223239d487e92e329122c24a3d4fc1a4aa20cc77c94c5089211542e391e70432399c41a85e92ab2207472a83132a6e53cc78789d510361714925913d14a23e0c04188191d162b846978d27256634b464e8c8f28be2b24abf90d920a234f47e08b7916124cec71b94a1287620a479080311e6a40e48cc543b9e1e206c81e8fef077a3cd42c3945ca9433c0c59f92751da2455c56c8f93221a44147c490ff220e29cc10c8f0f10364c9439e873f0e6e1f640c6882b177e29fc9c390bb215e43bc5218ff915aa2964618925b1f3629bc01890f7290e2e44a448ad1294250ea99dcef908aa2cfc8f3955915c22b2493a925510663c3c4ea881b0b8a492c89e8a511da2455c56c8f93089253142e3957f21b23f04584910d220a3e2487f91072a6e34f45bc8b8921f220d410c85e91cce207472a8a731f063a2c6978d2725663274647945f062639449c38a4314b229bc76f8ad51f3643dca4492f1170a3b0499d93250e7a1cfc7bd882b14fe09aca438b9115a22e6c88c8bb7222651fc5c08b9718624da299dcd3d16f234b46938b3f267651fc889911915a2521c53f8587233e3fbc7fc88290062496a99dc8331e1e206c5c08b9d176e4cec96c8f231862514a96cd2d9078220a47f78f350bf6161c981533b8d9e30c4415936925b22e445cb4e55906a39543d9874b1cda4144abf51e7a4aa3be4a6284490b8e54dc72688351066479c3988e94a3cf49544198f0f10363be4224883510421edc4ea92e3238a44f42f18b07298a11542e395371a5e349c9598d2d26de393464e8c8f28be2b247c48b3f23ce2b842e2906f14a2268c8838ed1267639d452c8a7528de2b647c9910d220a3a5439f873714fe4e1c96890ef2956380c56a90e91f36521c87b8ad1291244645c590f91862525274ac82110663c3c40d93451d2a1b3473b8e350b264f6a8f3cef9089220d441085e324aa531422a85c72a6e34b472688331e1e206c8f38f410b8a169440e859f1f820eac9ed88291cee1b3474a92ad0eca1d8c6e98ddb233e43447fc93c6aa6f2b2477c8449106a1154a62925510663c3c40d8c9d191e517ca9b90b91f06459410c8e7d29aa17a44108b0721564f6c97187b7212613dc276923510562efca6f8f350b0a16347908829210e340471991d720ba2062680cef91e6a3c845c88455167e3e242c38a7f1e1e27548e2913d14a23b44a398ad9214e441c8dd881d062606cc67d81bd1a022b842e28f93134640047f980c1221a4cec75b836f020203e48828a59213e308c6188b8914ea43a45cf90ef290e2b545688f9b2232) (ReplayFast.packedGroup 6 0x36ec9fb55659e16206296fcf0f10360c3c96f4d839e1e206c409940327293a86398876f0eee3f6c7138ea0a473389c8154ea1a5b640aa672c8230b0e3d4a8eacbb323c94736646945e9db73b6c8c74ea79bfe38149c34e019bf638049c35553970e3d329f0c5df27c13eee0d38fba9d2320d47da8e90a47b0fc48c750b18bc642c26a5cd4b1055354e0448d52a6074c0c41954f7a9ee208aa84d50910453b962c38ee4a95352a4419532b9a3a4caaa95d4c52a5548fe6e2923ea57720cc84d90209e5320cc3988f08aabb208c2ef91b49d633dcc19c91849fd320847f48eb0a90b52b4a4251c3a5e2470a858c81121614bf697e881e9c47388c41553779e1e4ddaab1d5632ab9352e1968d4aa54f382c95352dd9a4e4b72914d229106140fe222903eaa43548440e4ee184263b82993d05d264d37a66f488289c97392c41951b7a36e208a755ceab10614cee99d88329bb7376c4194fb79f6e20ca987d30f103d4dbe22a936ea9ef4174a7b5559aab2207a860d0c11061542668e9508aa2f545c418553daa7a208a851d0a310454cae2c3932aa8074174a01552f862a1ac2a41d4831065557eaaf8822aaff55fc41851a9a3522082a02d405103d53f6a7e8822a97352e44184fe19fc220caa98d4c52a614c8e7b99322a47f372491f4d1d8b8e3a1278fcf411e3d484677f881caad72944768557d90423fe428591631ee94106081950ba4d2207ca8586cf10563dcc40790410442456413391a3209e3704189882906fa1c5c3d8881d21b241fc8fa83fd20be3f64044807b07420e9c68981eb203e38dcabe8834a09f468c7e38fdd209e20a2820d2692a161b3c415880f20824564133942923464a2c919956b1b824842820c221103d49a6934950b101e1b3c4158315208220a408192db24660b447b986a10d8e3c94356881f0d9a08848ac8267285217dc82f901b1a3a54bc0b58173104239dc7945269903e045c40e5041aa161b3c6e0882aa91f38640ba948eaa173c3c40d5283a5063c3c40d53d18a4e4f42941c221101e46bc8a6882b1b824a0c8c28e932a16045c8209361217541067fc93d2aa17556c9e893729b83040c166831125b555d60818266a3173c3c40d8d8b23ea206474593e922a146be22991ae9e7f425c41051af903e088422a91af101e3cfc414871725953cfe22a91af103e203c79f904f23153cfe45f8f3ea56f39dc9584f3fa35e113441a880f08aa1e1479f51af88aa203c8d791a3116a4a5484d8875103a4adc84a51af889a20d48d788290e2e43028d7c81f089a46bc41a504f9e82509a8d7d0c11e82509aa31cf4128c5451e1d48828a32b3fe418a84e70175370e6e185c109ae030a91fd23f21a2206aa41c7310f7640aa74cd28b046642aa99bcf09266e46126c0c8051026360299bcdcf266d401e3989006a9032e6ca4050078e6e38e292ed25d20bd392e3bd87371e1142d6411822d216a21d48b04e59a2be21d484a5369a6d2208a9c1c823046e457a8f1c81f044a3f62772d05d1ecd47968f28ee523c64e0aa47c169291d38be7178f74aac303e4ab05289903e06bc9444cf999f633e2a35c81f28d642e408b8f829eb73f7c7ad554580663d048c7537b81664dea984c6c510323cdc95a93089fe73f3441051b78b8e46da800d231106941762e58e84a3af20444194d0186960cbc1bd537b811201ec05b937aa9bf1e0438787b09d571e0c350918c9be737cc6fc8f32a5fb50148b288211cfa1edc97e5537aa6e26f28e8c823044e3d0aa33c32d24fd5206a4094909a9b35346a3837ca7d34eec76553119d164c426bec5bf1afa48c2765ce81093e062a968c45320cb268c442883504aa2d0412682512516092ca6289d5103620cc64e9295213630c422a906524de31cc4188c8d0ea249ec3bd877d0f0a207c56492d1103a29446c5811723ea3f6403d80891cfa076c0f7902f257a53245708821160e2e4453f92e3208e3b2a93fc31124fd53fe99a8a651a1e53fc67f52b7910a20d441894c52516414c3a8874b049a0944125825510663c2439b876124324adc7249295103e20cc39e882b0e6e4c9440e873f1d26045c01e81931ada4fa468e946723a23aaa990d321253943464de928513753e9e4118103089a3e9a9bec81f00f64df26edc77d0d9a4612981c77d0d9a4082953c7d30e624a9a791d4911d71449e3539126a867171c7424d4b8692352c1a69432a5b31dec94654a18b8e3a1299dc6cf0e8a4612944c219251146c640c854724593a16742881eaa7f30947c3953ea8f734a49d894d6a58f121c96354ad9d8644f45218a5914de43a493a94ab295a2082a61d0f721fa2c1c88c9275298552465c48b81173e524278ec81b09e23c72a42d4611d8644f45218a5914ea51bc56c8f931dbe2b547cd90fb220a521c568911921fa50eca424e3f805e04040d4803f05a238fa670c87d03213d365ce8b9b27d62e02a0ccff906f93f460228fd0a7633e1c9d88834aaaf0a6492750af8f8a3dd2742cef910614c3e08a930ea0173c84414521d9d023cd499285752439468e8d185c710614c864189321201552d6a5a910aa8d720cc223946aa3473be440f53c3875620a4189942c9bef0eac41487430cda446a711c031105200ac40c860f1c4646049138df727854f4e18882cd25e94da62e58f66a33f208c11081a722bd555673e8fd8a23b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42a44098b811cd646d48d28b97222e3cd42898bb323c206448f2932521c246149b38c8ca58b08ac64e883313462cfc68e81171b4a36cc70188211bfe49942b18ea71c9238147c38c310b6a4b1481d935b006200ac415914f10522e4440c8e81093a31cc40991b51e6a064452883bd078255c483590e11cda3232962cd1d017a0c541898831102653f48c68f352589363668e8f0f103637346e38e8b098636349d488190b8600ac86c9327201a030c1a581e51de54c9e7fc881323493ef6787881b1b8e4b6468e881f022e164c6e68fbd1d16130c9d48e9f10320784015911d817e21b40614fbd9b963c3c40d8dc71cee4b6468e859322f6135c7de8f351d3a447440a881310624de4189882b207602f27dec81f022e3c3c82f819510563a047de90451ff202f40618311010648b44144f459b963c3c40d8dc725b2347440f81171b5636942c98dcd2996088482f819510563a040818f45264e17049d48d9109ae4dc48228f730d9e17fc05e8833062a0c4c9aa904ea5b3207c41181a704423d0aab8ca7f160e20848238e3924ca4ca47248db31b4a3ae49518ff5078255c26dfc8290e2e119422f8459200e20e43bc8dbf0e9a44bc96c861508d644ea900d3131fca4b7e4148f411bd9343e82f8d0f103e0c4c95090131fb239f42f490690b7e43643c2915caadb0114a605541aa82370674591f510395506aa291a3102655042fe85131b821154ab692df240241fc40e52df82064b7c414831308aa3dcc7e29522a4031b3c415905f102655148d195410bfa144c6e084552ada0b441648f7302060c4c1be8e87103a48046789325077a0f0492181672a16446c71b93ed1de1370608186cf10561b1c7b98831235e41047328dc1264a1cfc39b882926264d949fb8fdf0e2e3f6c16482d106fa3cf4685881f226a48b49319578aa83551408191a30d9e20ac7b988132a8220c48d790411cca3704992873f10524fdc7ef82c905a20df440e8d0b20fe55e2aa0d5450206468c367882b1ee6204c22a83131a1242b41be928b05920b446858fcf103a480483f9325077a0f0480d905f2a1655040b38e6d1c6e4fb483b530ba616062aaa2d05d102655147b394030bbe20842938d77106a532c226941b1f71551682e88131e6a161c40e907f2a8a55ec90d88292736208440f8219006254829cdc81f20ba204cabd921b105220c4aa2939b103a3cd4a8492830442413c749845324d155eeaa2939b0d9a1b1c82e881d20fe3cd429388132af620849b79005206e207ca8485df04423a4caaa8313208247b2802c52727364174abd882126de5514367882b103a41fc2c38f35102640148f78f15106a3fdc110881ea00b207c409881d27361b1c366957b075620a4802852720ba20849b795451ee641fc189944b1c6a52fc83c904d106a43647fb951b0206480aa5fcf410f121ec2a25c81d075620a41d3852720ba20849b786cf1056204c25f944b07de42f4274881d0b0e3cd4244935b10323e14a908083297e08848b2819129ee07546b85005a00a1ab440f944b904213cc293905d26de41e441a85df1fee1edc9549048aaf755149cd86cf1056161c79a957b103a41fca2583a1074e3ecc40f544b903a41fc8c8944b1e4220a2a25c3150d5a207c10c915d20be062c6b4944aaaf74e6c367882b0d9a1b1c82e881d20fe3cd429390372af6463c01984e9284a494aabdc81d0b0e3cd41d083a71f66207aaa2d39b0d9e20ac366905d103a41fc2c38f350a4e204c0228819098a5514abd90bd201555ee9cd8f0f0a4e3a04367882b008a20642628fed20ba204c79a85870d9a551442a86c7103a41fc92b8e352af6207c4108d9909d20864789831520be05940b68cff1052486c35686172a9e3dec8c8915d1ad25172aa2c0451032131442a8e8120ba207483f85271e1e122401993d72a8a20a46b0918f1bc20ea492b881f28ba2082805c4e90d4a1a8c8058830a737207483f85871e6a204c9cd88212392559c8c2882b264a556c670cce10315472640e907f0b0e3cd42938f0f23923ad48a88e8127d254840158818a737207483f939b23923ad440e85871e6a149c78791511d024fa4a90802b10314726115881ea737207483f85871e6a204cab3918510564c94aad818b103e0884a844e65a35e492284cc8131d3a3bbc7fc94210bd220d294bd3b724fe50cc94b547d8c3251f2a21d28120cd38ce19a832f1c65435e4188815262652e4a9990d9106a435c9be9442a1e3393c85c5083a0263f6473e85bea9f7086408b945d24be53ea6b0d18f1ac23a6a775d50f1fb13fc685c8ff0a52320cc10c94c5101a20d42019155102a20c482683d11cce419aa26c219289a06e480c51c19e1e206c40f8e81093e206404194a5805652926a0ca5114b14dd6787881b1d1613149ba54d9901e48caa32cf87186251928dfd38d101e48ca891c835046e532c11094b69a5734ac698807b22453976419873f1c5935d6418880923ed38b6419880f20824612a7cc23d01f64922664ceb918d61d746344f8b822e207a924d4cb04cd554641181a7044e457a6f0cde11fb94d964188f251f8d3f462c38f351fa221f49b24d1790463cd49199259276e1c5c9ae4d09a99652da786cf731e19532e0d3881c9e5b02ec7b191551e5a351c92d520b86060f4c1fe53f79fbe0ddaa0bc311282d33e667c8e329b77) (ReplayFast.packedGroup 6 0x542611284531e8539664118221034e396280cc8cb103e3c3ca3e82190442503c410547d9b163b1474b8818a45f17249174f5f90563d7ca3e91989e4743bc76f8a7f272e29baa38d00728e1380e6398e032726491c7915133a2664064a844cf5a3ea2072a84d5090442207aa84cf0f103620c44089509104244cc22685fd0bf2468c2938ff9249233d47318819103e127c39f931b1d1601ec8df882b0d9e39e43f7928f0ba215ec86791f8a637127c418881f1042207439f811720b24c6c41493e726261e1c8fc8e3d29c5398ea6588311022398ca7c919525963d04842881ea9f3020c40f4cf5903a33d4015883122662044a8491a3103a33d4018882926261e1c3c48025005e41fc7ad88191e1e206c22694cb1ff2492411d94f9104217e4408951926363a646e8882b1e36417cab1835902e64d4c8d393250786142c8c24dd190364ad4367912725d1546640c935b1e1e206c7fc8e8b103e01ec044937b203e3f6c78d882b2a0e1284a8c4cf59e1e206c8d1881d20fe44cc22694cb1ff220c440895091042149c8c795211e823a046f092cb062a46549ca80bd1d163f6c67a881f0112407c78d837d10563dcc8c38e771ba21cf48965509a2661134a658ff91dc2207a899c835226620c43c294cb23462044900881ea26744cc2fc88312a124e3c22992a91f9a2072954c77b0efa20d44088f0f103620843db92351056207441a88210f6e207c11094cb1e1e206c82481172552535482f8e7724ca1d446f2538faa1220c440f82210efa20d42fc94cb23463c3c40d8ff9102249249c791251042207482490b31cee1e0c6ee940723194ba640d86cf09424ba2a84c8312266542478088350f0a207c110877b0efa17f42fc94cb23463c3c40d85271ff2204440e8f0b022e20647ec8e7d0b7e42c44108de3249207ac82f8193207a490c97a88289bc72b844188ac9226629fc78789d51036149c925913d2ad651cc56c8f930ef61df441a8785103e08848d195091e0217f440885f9103a045c7ec8e7d0b7e42c4584910d104249d453990ef15aa3e6c87b8e611f1243fc72b91f5011240bc4d1918d1cb6378c8688e751d923504537948715a244648898e5f171643e47fc94cb2036294497592b31e1620646188c8d04aa114c9379347193a4e1c95e8e9b28be52ac414802f015e4274a68903d2152417c735815f03f2442ca3d94dd21720d548ba4f01903e3c0440e5407903e3d0440e9049022e501a899c8350bf220c440891330e961ecc8295133906220448d194cb0bfa20d439f91331dee17e4787881b1c7241049578785246e3cc42bd8215093e206440f812701063e0a820c5fd106a20c4408873f1dee468ca6591331c7217e47fc904120b6498c6d393412991416e41888111e1e206ca6588350e7e207c8d185fd22663bdc2fc8f310426425c041905b10313cc639f883510421edc79892b10a1215ea820d1af20821fbca1b91251cc944ce418877b0e2244cc8d790410eee1fc43f7505b8bfa20c4408873f1dee17e4a6591a31e1e206c24f91f90af64abc82d88211e621dec8d7904129c1416e40f81af20922072957c8310f0a44cc9578e38aa1320d48d1883110220c5418888290e2e1e148c652b7a56e208280cc5fd0bf2532c418881f0efa3c3c40d8ff9102234742268ee1104253b418a831110521c5c98694d1281a20ac73b92a7237e08847239019245239f485554ed889a207c7fc94ed0e7a20ac1108f1b103a0d4c1a58f2ba17247d2a76d4cb103e53b47a0942b103a045c8c754ed90223c3c40d8527103e53b47fc844d0bfa1dbc7ed93951e56542467d82211de954268df882b0cda20a4018881ca9db3fe406080bd285611342fe94ed26f54b667c38c311042164c6e58f0f1036371c73b8b0713aa43448e2913d2ad637349ce8ac91f12207c6ff8e031d4e411c5218a7322ae2b6485392d9298a113422484452a12208c59f8831191a31cc4198c9d134634742ef9107281e416c9d994fd1cea54f48d38ff90a4614a4528907b14fe3504a558db30ace36ac874909d2a9a43848779487215243dc56a8ad123be52248809113221a51fc8828b8717164bc487c8dc310323fec2618f9922f6445c26a9493199220e26e1c1170bbe34742c98dcd1b8e00ac0418f850186079c6e152d99042207c96c90110bbe467a96cc8210b26372c787881b1b8e39dc8d38db325b212fc267917aa5b3372c787881b1b8e208473b8dcd1c0a37fc70192bf0b26469c93292d91a3a3dd47a28dab1b4a36cc40f8fbd045620cc82d909b1b1a4b147fc91a50fa24d42962c8210b26372c787881b1b8e39dc8d38db31b5637347028dff1c064afc93292d91eea3d1440f8da51f7a08ac419905b213636348bd84d509ae134c83d8b3f160e2b244ea90d1238a44f4ab5904722ae2b645398a7f21de2b54880910d220a3e2485391071d4e290c9ce89a31a8229bca438ad1220643dca448b8b21f24bc47608d1d022e159c2b18e47258a2b842df911921b2444ca3f9553170e2edc84380bd01860c441848313010620a480f88311032204c916916d1de63a0424e935910720644992866b0eba4242843cc9d10662cfc40f811714fe20846ff8e03208e3a9c7c38c31160e372c6e38f0f103643444ea8ac920764d6c018802b177e453c4148b9110323fec7468e81093a3e5c639908728b6)) (q (ReplayFast.packedGroup 6 0x1c4c6aa882b1bf637fc9318833200e45a4946939910323cec40f52638e2635544158dfb1bfe087c22793e5200e4a346c588189bfb20744108dfd1cda383640f82191ccd37f670488231bfa207443c8fbb1ca22084706882b103e086477c8fa11cce47d49be83131c6e02246b483fd298a49649314e0d9c1a20a46fe87131c12208c3369527298a20549d54dfd904237f410c881e9bfb3eec728954910413556306873922d15526aa4881c9a1f20747289549903e399c08b8d611c6d382640e81a71f76394440f81171ac238dc41082151ccd3eee40f8fbb1062382440e88210432045caa491a31a1e20cc72c8233106a1724401929503de3552687c1a723465422aa4ce091a3a208a7ddce091f7634744114fbb9c122084728881d1f76207c0d39549103a045c10c87a11cce38dc73691911ad255faaa4c833103e468c4108e512a913eee7048821103a087c8d18fbb016647d2704c82910424cb44158e09103e343c6c1881d022e08640198dfb1bfa00ac40c861526c24a4479781a708a24fa482a8d3d1fb2417c0f595749e5f086408b83c31bf637fc4118f2f1026113c1898339084a1c4c86a900724be549c92c942c9e5f086477fc44f26f14a466c18219103a045c015881926c200cc707905527d2069c4118f7126fa022405992630fba4a42687c81d022e086472888331a1e1dec8fa8fd91cce06e471b8e6d011202cc05b915d2a3e35a4a629191034e498c4114d0f906639446879549903a045c10c88231aaa069c0db8e371cda46446b4810310464e948d7954923e9343e40e802b1032045c10c937d106647d47338813011202cc7369263232237f497690d51a1e20d2931cf35034e46d42f492ed10693eee7dd88229c13207c41488310e2a208440e932d105638247078e0d24c6086477f8f2f062a00ac0178025103215247f593131d621e1441a8fa72ac23f8c82f952724b234127f1c16b02be51648a58fe29fd708644188feb101220d2797c21910623cbc7ee8feb10693bfe6c18dc1103a208441488310e2a4cb44158e091c1e30c47068e11191a2efc0198b9124ea394477f8a5128c2455c8738a73161253146f48fdd26261ab435389a321a200ac40c8549159229fc56c90ef2a9a429c56a90f72202443472b8e61237a3704584882124ea51848ab8ad914e643bc56a9101221a39848e2913d14862964537948715a2531410c878518e620d483d94e91f0e11142268c9d266e2cfc8708cd31ff6522475c8f991e8e4bc4888910b222e3b04a4e4e09905220c47048e3d0ef6207c10c81171fb23f0641994c508a611147e0883503f6488c6728f3520bd38f6a6288311bf637fc989802b103238f43c28835200e11144194e099c12086440f4e09906238246fd8dff0056206471e8fb1200e20ca7d8ce091062207c08b802b103238f49928615006637ec6ff8fb120aa3a2c74f900706723edc7b081ef106a52e4aa84fb19b06045c4188dfb1bfe48749f481a71046401c40a92231f6d3fae7f588331022208c0d38fb09fd70f0c19c8403101e3faa704c8310ef6207c10c93e4a65b20849968e091b06207481d881d25fe208c10a8e8b1f053826410932d103a383c7049263104608540d38f831b06208c059915924fa531441a914d08a243026aac823042a3f62996ce5110424cb471b881f0432399a996c82910424cb46aa8d83103a4bfc410881f04324d8481d52ff822e207a6aac315103a38347048d551e6a05443368eed2a4e20d4a62881525fe20c26aacd831042383c70692631aaa2074728866d2ace087c6b383a11abe35744188815277e42442c3802b005e009440c881f29724e8c41a840322da435c9804d67aace20748c88d672747113c2228fd5a97220d26b3cd831ace04fc6b49567043e0c546aa8e511faa20549df802b005e161c40c881f07fa52e441a840322da4e8c86bd0d706ba0d649a98f11078640f2996c8290c1a2074019932d1c1219b489c532da65a3a2c40f821923e94cb681d8d829b833c3c4ea4d839e1e206aa34c5e928d140760c3817f030654826a1cd611d36344483354299046161c74e4cf79a6633da866c22d2491538e5bd94909be30c4c22a92491be24324a718fdb1d0e0de41bb84331a7220d486687b7104250a440e831308aa0de41bb8d4324924a2c80e882b24ee360c0d391589b07360c0a7937ca85337c422a8f0f10363cd4a1491590bfa370440e93f5265a53049f98829103241c483950cd86261154743902b27862072a71c31308aa538c86490d92a3e37c4a11924925163c3c40d90cd0ede49b48658779103a16342fe932d1b8220a4a248f730faa376436792db06fa20ac69082d11a1610ccab688351e66206490186df1e3a448471d928f10aa54ec9a9528f874e4a3c9f98e3726924c740b4905ea51f41c41de931d02ea063aa24cf0f103617f46e0881d062611548a88e8129822064839944920564a3ca5e8820a8933a041e193e906725124212528fa4921edc41a84331e35538e1898455103a538c9479196a9c711541899197103a1154787881b1e82446c866926d219617f46e0907f2a8245448c28e8127d247e6a608818a51f0c4c74393c323095146a288edeaabf208c2c3955e9cf33d2474d531ba1b20f548c64ee59dca208a78fcf1f1051398e5d99464a2c3468c30552d19046040c7a192d122c1) (ReplayFast.packedGroup 6 0x3f3c9458221296d42f66c1881f103a045c7908829214602e4041918f1d36358440c83a7091240f427490bd26e64b047d98821206608846ac50a3903e045c8fa94050442428c410502d845a08547ea50c9862a0ff486483ab20593d9e6c18f3529963d9a9a7cf0f1b063dcc19c934f230d343e113881f1a1e4cec945948c9a1f3d0468794271052230c4188451218d4cee6c1881d103e045c6878315044e4cec41884511ee239ec74590c91052478c2c3810327de50b4a948eed219617fc41a93f107a651aa8f1cd83044e2074687933b1062114440f81171ee2478c73e83151cf620a486490d92996020c40c93e92a8e4eb41d3951f23464dac6e78ff90bfa17fca168f8f22361dc47b09307032650c42df8821291e46226e7cd83103e045c7b8808310324fa404490d91cfa3a2c84c93f51b9e3bf42de92252772409471b4efd9e1e3bf2aa3cf0f2346532c2719547016a4dfc2de5401866a3d8a99dcd83103a207c08b8d0f062a089ca65881508a64cec7fc85270bfa492480d9401105200c4a1393d325ea02f4a9c882b24860b2c16a8d070e864d4aa00cd831e1e089ca65881d103e045c687831526763fe42938f0b10324fa4229881523461a84353940121023b8486688350f0a4c5c8c38df31e4a366c6c99230a62f207c40e8117044e4d82840cf0f1b06207c08b8227104239dc9b09186a803360c2fe88152802532c11384531ee64204aa08f62a677360c40a881d103e045c11391a329963f3c99d8e8127d254840158818a677360c78791a3102a3f3c40e881f022e343c11394cb267654840c58033264a0f0c4159317298220a440c86a120e6183c984533b844e2074687881f022e20548d18fcf08a6040ca46933b10521a8435393611e1e468ca6590b724ae4dc4410822d1dc2400299dcf0f1b06089c40f810308a6207408b8d0f062a532c6b6933b09ca507c9fa915110561b3c7a8533b9e1e360c40f8f0b20b24f4c40c8e8b10563a5c9fa8f509adb4cd46b68cff1a223f62687c453103a343c08b881e9a1f089ca658d0f2676350c7ec533b878620ac99d8831103a00c49e0922a9a1f360c787933b1062343c40e8227299642048118031005620a440c93e926c2454489993e51f7620aa811cd831a1e089c840881d291a4a2c081933b106220548d194cb1efe463c7a0918d103e47d47ec909900f639f40ea85270bfa44cc9f2902322aa1e1441590b91eaa07bc41a9213017a38ac1ff80a720d2170299dc81d2676045c40f533b88a2343c40e822729963c8441481030626508ca16881f23c64cec73e881922d64ef484c90810786544c6a153bd844e343ca46928b299617f42ff8771277a1dbc70b93311c164fbc70f87e11dd6064c71c95431041343e40e907f1a1e4f5c7458f709a1f20748d194cb1a1e545c78f53d7903a41fc9eb8f709f1f4c94a009528a7af360ca65881d234641fc790882927ae149c7fc85ff1eb6406c113948d08a617e42fe881f23c64cec97580891cfa20647c7903d07860ce471f92ed1e3642b421288351a16348489b8f0703de47f49a994df26313e3e6c18f0f044e4fa4044845326f23e3c41590b91c9a3ebc7b9907324aa4c943a1950f10413ebe22982271f5e3d8ca0091fca7af3c3c6c1881d234641fc11394cb27ae00c401588291032545c9f484511f8245447b99541103e3dc403d80891f5e3d8c05b80b3270a4834415922b23f93f067458f70a7af207483f93d71d163dc29ebd1a3103a41fca65918f1e82343c22893d71f82203440a93bf106a040c40f80bb1f1a4134044925a9f833c3c6c1881d234641fca65918f1e82343c2288227291a4a2c7e795211d024fd48a895411f823d8a9ebd4cb103a468c83f918f1e82343c11393d709d221ac2688f0d1e1e532c40e8f2108a2463c7a091a3020652349e1928b22723f3ca908e8122a2375c9b84f0d88a2203440a93bf106a040c0628f8d103e42e41e9904ca7af360c40e91a320fe532c8c78f411a1e4f5c40c954508a2089c7e08f6327ea3c34a604fc1a996207483f82271a863f62687c831102a3f7284cc81f022e462a9bfd37f1041418e7878f8303163a2c8314d179d8e345aa46c4530206492268bc81f0bbe4a0299dc81f01063dc2938cd831e1e4eec9388f70a81b1a84a0653bf902a0c4c4184fd582064922a2bcf0f1b063a2c85c9457230d3d8686c83131a12114c1ed81e3018242e41978f8f06fa0d3ca1c4dff8456207a704cf73264a105c8c24f5b86263d6a7ddc66d245537f66fe8fbb1052208470488231c1637fc419821f264a1ce441583391ec23f526ffcdfb1bfe401a7ddc8291bfa20c470488231f76394441093bf0ef6204440f821926763474a5c88351a2e20ac77495489a2f2084201881d022e086419c8d1729194cee6c18e091ca2207c6fe883110464efc408877b10521c547dd933b230a3c24415909b1a3a207408b8821043220c441188111fba0c54a468f352132549aa46c82310423a6c6b08e371f6652342f59428a77f20847dd8833043e4efc68752419066100c2229154a77f2084419821f105237f441887151c12208c40e8f3510f220549df93bd10560ce47b08835297220cc19c821f248234747e08fd89bfb3eec40e8e51104237f440f82191cce0c4c71b8e6d1f4235a41fe915d089e1dec4194dfd905220747dd88211bfa))) (q (q (ReplayFast.packedGroup 6 0x3eac7d193251ee63c9a8d0c815209a46846f88d82a8fb20548d04d839066496c6a6832f1f454fe61d5903d1051510e7fc92eca9ab045c79a905f26f238fc1898ef91cfa35bc9d583fd232234e49498d1b261642e401e93d89adf045c79a905f1a2639b49508d6f28eb51d4a6a509b9e6a532c7774f079e0e426c41950af904240c48574d5f9046161c77751a19046531440988b91066468411585eb275641346af85df1d8e510c41985df27f148be7b89031245d5506aa08d829e1f3c3ca3e52b7a56e360a974cf0f25d14fa69f48d82a7774eec6c14ecb9d96360aabed57d1b0554dea9b8d82a7a34f446c150659e1e419297ed2fd1b0555de78795769e3b3c3c78e4d919e1e364281ed03d1b054da69b48d829d2f3c3c74b5303a606360a91ad2351b05376e6ed8d82a0e741cc6c14ed39e1e3b4a7cacf0f1f2937066c18dc1290950ee6c18dc1287555366e0954ca95b360c6e094acaad355a46c150d1a1a2360a9a5cdc12695541ea838d82a29b45346c150f59b8243d2a55cdc129553b266e08ec8a27b370489e52ef9b824bba9c5cdc1271542866e090a0a87b50f46c15345a68a360a79ccf391b054ca66e093289f933c3c7e453f5a7ea360a793cf271b054f369e68d82a15742ac6c1539fa73e360a9b8cf0f26e13ff67fe8d82a6a33c3c9a8524ba496360a971d2e31b05363e7878d8ea28345046c15279a4f2360a952d2a51b0536a66d48d82a56b4ad46c15273a4e6360a69bcdc11a6d3e466e08f90a13f370484f4f979b823e5a88acdc1222943b66e090eca0fb41f46c14d6b9ad6360a73bce771b0542ee85d8d82a17f42fc6c14fcb9e1e3f2a7d4cfa91b053da67b48d82a96f126c6c14f379e6e360a8c3cf0f230d4b463668d82a29f1b1c6c152378d9e360a6d7c4a11b0536e624f8d829cf3144c6c14ea18a1e360a841c5111b053c162948d82aa77148c6c14df18a4e360aa8fc4c31b0546e678791b8aa0b3c3ca824fb98a12360a95fc4f11b0534262858d82a06313ec6c14f7189e6360a7f6cf0f1fd9454e7879152a2a33c3c8a85373a6e63a2c40f822123e93606aaa881e9ecf3a040cb8f671b014ffe6c18f0f106637249ff5373903e360c9b98f71020640c44108833034e08847b695672a82204c41592ad106a47d4044807b25d940c66c1821526e611547b88833034e40c46848f432ace5504801882b20be07ac7ec4d81877a20aa9b9d373042a11547b88833034e040c6c092bf26e6085422a81a702063dc44198d8106263ee49d5951f1be20e9c992873f2a763c127dccd8326e611540d381031f7220d410a8f432346342494590cd0626508c7b888331b0249ac3cc881f1032045ca0a90831fb217f40f58ea11e4239e44148033207a417c39f849f1b7236bc91b914ea6e73c3c7b88833034e4dcc40f822125a2204c08194b7257f1dec7058df0a96f3c3c9b9881f104252dc95f8f8b04423e0c044845526ce555408193e10b7e3dc441981a725a2204c1898f0b10324bac8ff877d216253b474b92ed105542c68588834a3ff040c22a8f711066069c9d58df1074e4c9439f87d323fe064a95fc455034e468c7a18221103d4e066c18b07222651fcaa98b8b1f1241bc88391bd104220cc7019491292a51c49c08a7f1c0a4afaa5bcd8326e60c4c08184551ee220cca5b8237224a20d491a88051056207c110811726ce34ac7c194391e36022494f54b7834e52dc110881ea6e711547b88833034e4dcc40f82211e854dce4099544a50b009466780bc9ee3343c2288227034e3d0a7b3cd831d02129c0ca52099e1e4542686cd111a1a3a6a772ce7d1de94e5ea438edd14fe4e5c84e4f6d90463d0ca69c455235e20c2a0acf0f1dc2347430585870442040ca0a8231045a08cc68788332996534c9be8f831fb23db4745808320be206474b882aa9a7045c40e4ee18206532c2ef85e9104220d42268ee0a0bb38bc96c8e38aa8b360caa28831103e417429394d30b0e3b94305941b044217ac9249209299d534e40e94d31ece02e48fa4f679b063c3c82e8f6729a6207c40e8f71105655b440c84c5022e551441892850a4e463c6b095211e823a049b993f51fba47d49288fed1bb24ccc6f7925709d2208424491471f654cce6c1905d231a131440f85271c9a4ccc6f590b9106a13a41a5848922e349fc4144f719e1e360caa2905d1ece534c40e881f022e149c7b8918f2a4245c4a7d8f411d0220849ba8e5528fa4fd499990a2a9f73c3c40e881f022e35848b8947d29f53dc605c91f4a2e33c3c40e881f022e3f64a3e8d4310654a167878d83103a207c08b852709ca1ab435286ab105200c46f683a90746548474091511fda495c94288211f665174781882b0d9e20cc6b68d4322e1534e6c1881f2a8a20c4293822129a5428ea638834aa8b360c40f881d20ba149caa288332146045c687822b1ee23d9c8d285e90bd620d468b8443288239b405c918ea147360caa28833103e417429385871dca113c30582250bd6506c92455459b06207429395451d16428aaa2cd8320ba3d9c40e85272a8a4b0485e90c908aa11248d285e9106943266c18f0f0f3e207c2718117062641747b3852726ce43249d6951f074e4b0c8d285df10423ecc10c947d10554b0e40f8221296e3f649458e7d258542f66c1905d1ece149c85e52c19b06207c82e85271dca) (ReplayFast.packedGroup 6 0x479c2de4cfb9df2208461891a52a763fe45c88b3f160e39fc87392e3238a44f49978a7321de2b6c853910714862964537948715ae44048869105237a55144d1954d21ee52249788ec12a7a20a464e8833062620d467d927b15922b4499f93571b0d3e7e9b98ef9289a0864410822b1066204c8138c31234a54ec7fc936f00622e4459f8b071e66161c53f950d1cfe439c97191c5227a053451c932f14e643bc56d90a7220e29445218a5914de521c56b9101221a44148de95451346553487b948925e23b042c6953d18e600ac4148c9d022e0c4c22483f1106a323c93d8cfb15922b4499f80c122ca07846c3cb9110522c1c4108ae12232444ca3f91e72aa62e1c9d793db21562edc6c38f711f3e552ca2d533f811202bc9598989265133ee7fc9545062601ec0608cfb22c941369b9944d045620cc4098ef9204e46947fc821926de00ac40c93f91e82551408b83131e36413499f835306963c6485c80c119f6459299fc821106620d499f87b71c964c0c95b8e050e62515474392209e335134115883326de00ac40c93f926e63be44099027234a3fe41898f1b074e0e8479985871e6a009408b944306ba4e341998f1905520a9c0c891f128b205c47f35027a89a08642ef88209e67513411588331026086441093731df255729b7d44d045620cc409821910424dcc77c936f0bbe46d29b7d36f289a08ac41988132a8a0864410937306263be479993f910323c2c7fc90329e673cd408b918ea6df4dcca26822b10660864410881326de3be4aae536fa89a08ac4198813043220849b98ef926de3fe4819536fa6de513411588331026551410c882126e60c4c77c80bd017640cc044807b10660c4ca2185f51e3620d469d87b721720d3c799902726ce1d94784536fa89a086441092e3238a44f41158833102655144d18b07193a4dcc59f811706263be4224936f2a2231cc41a8ff92a763c1479a85870b0a1edc78580bd017630c453f8a51231e3c8491e923500f602245648ed12a1a0e9c5c88c8f25663e24a398a7324f62b6487792ef2142429c56a90b915c2441c8808f9b221a43dc8829489237a535ca3f911322322b44a438a6f14b2290c7648ea71c02536c73a9007287a40baa26c11726e6513497690b123fe533c79a918f27f2362c40c51ffa5da20ac85891ff1ff23c3a8ffd1ff2162204caa292ed1056513408b83131e1620649fc93951fb6463c39e914d2846549a8ffd0b110265514976944d062647fc84c8f0b0176206404493f907fa496c6a6832f08494266976882b216248dc4098ef91ff2496484c51ffa162204ca2691ff022e3be473e92591a8539f68588417077e0eec409954525da20ac91b944d23fe39f408b83131df23c2c05d881901124fe493883fd2832436474193fb1f4142c6a26937306263be4419844f2162510479a93d101763eac04493951b064684992953907f93eae77c93731066113ca2093d11e6a42c4a2683131f563cb4826881524454f46aa293d128f951068588833089e4bb4415944d26e60c4c77c94411a1a50046fb8f2d234255126fbc58706260ff482688151bed3436419944d23fe045c6a15441a16220cc227944d23fe045c18994411a1a350c08b8f2d03163d8c9e8937527e93436227944d23fe0c4c1fe8d0d1cd942c6419844f289a47fc08b93731df23fe48588d5f1dde4964a208edb1f094bb69768eff10654bb6a2691ff022e4dcc77c881325da3fe492c91a51abe417c689918f2542177c41052ed90265514a2691ff022e4dcc1898ef9017a02ec67d808925da20d42f48e9d28523cd46b7918ea89b045c189944d1a36344441a936926f2204caa291f525d6022497653699a2220d468d944d26d2045c015881926c200c4414935b23fe0c4c4158daf208a183c6d48f1323ea01ec044937b203e3f6c1be8f731e4e461c99285771b32388c0c993ab1a264fe4a208e6c9a234da408b802b10323444949948510664fe48c85485a526344440693731df247fc2f49429234a346ca269369022e00ac40c8031105239f4189942d23220e841d393f92882521471b8f071a263834abe8193264a41ca949cd11101a4dcc77c91ff0bd250a474e8d1b26d2045c9bc8d6f232134469b9880d1df247fc2f494291d3a551468d944d26d200c4414802b005e39f408b8313029a34449d583fd252643640ee8e5b0b7e44c42aa854d29aa471c833942d032639cc9bc94750e2e401c72892209ce7064c66b8819105646e40278e731d46543ca739506a9ab00ac40c8031105220cc81e9373101a3be48ff85e928523a7468d944d004a0c4c78d94d523e9346ea269369022e00ac40c8031105200bc01291ff1cfa4dcc1898ef9298a113c22494cf2a8a20cc41a8587207a17a46b7905f2322346c6b4957f25264c2c42a803d28ea3d2c82b94eb27b24f849b654759a2651d26b4d37323fe533c2c3811726d200ac40c80311052113c419903d20be112441a8d6f2322346c689944d005e00941898d692616215401e91f527c253ac7a594759e0651d471b50b19df251f2a26c11701663e0a9b4d3731df23cd40a894cf2756205492c831302a24dcc79a94cf1df24eac40a91b50bbe20842f4883521364da40158819006220a408b91f525d60224a21903d2899533e77c94c50892533c8da51ff822e3f629f0d3d921720d441aa8836a90b)) (q (ReplayFast.packedGroup 6 0x4d86115944d10624d846e992e710314d86115881d26c24b9c40c5361a6c248742228834a6c35134115811726c220c440a920d07864eec4159209246e3dccaa4520d8456045c9b0920d1ec63dcc9048daf27c620aa906c22b022e4d8474b882b0672513441888151df14876a2688311016343c8db5161a2c23cd440e921d2412550468e91a4a7d3392c90c4f9d9042513491485df1dca42aa7f8c2191fe137c6110844d2491504e419873d20f93c568da860b1a1e44cc4194dd3902a374c03d8f151eaa0cbc77c4f159e2a207440a8dd3011201ec08b94131e6a518c6f888291f3a161c115953b1e0a3a2c041858527d25034906818b19ae17d468e8ff91df23dcc19c8899269e20aca1693310c1e0de48c08cf31b1246e402891d92a06391496388391e2635ec89d520da64a0f0c906901d20e642446b5882b26b6193c7478f369f3b504c2c38f35103a045c115905f032640f499290731ee63e726f8c81d022e2054a098f350456161c6e98df11ff20c4401891eb1bda406c05e8d6107523be4197889921724e5404c82d5059647c40c98d431fb147c68f8940aa24f26f48688d09224d4ae6a198f5a9ba7207411591f4a663407c41a87851fca46349988dd3257147e62d58ae0a1d343a49cb500d8056403277ccf9d1df220c468e881d103e504c115811723ea360479a858723f23a2ca318ec7106a17a43c290c1231a1f5c3f1877d1bba461c73b8ff31bcd3b1e40f8f9d2826207408b8f35045647d403d80891fb2407c2228ec70fc6462ca0c8f55016e10046a184249d8f504c79a881d022e3be46878d1d265a48047ad90d9283246947639016a65b20c47a990c11e6a518a7cecd0f1a3a3e74440881d265a20848198ff91eee3e049e28f2b9e56207a7bbcf77103a3e2c2c38f351f3a22048fc8ef9106220d43c28c9f1f3a3234a2f8d1d1a1e3ddc9968821206630c4a9d881d1f16177c9718b0714a2161c53f85850b1a3cd41df83bb24220f0c41588812a8a268c59f881f1592555490091f51b163f649fd8ec500f6350c99a904510522e4470792e1267d4cb67ce932d20cd3dde77c88311a1e347475e8f531eee47caaa4cef91062343c68e91a5236e20d422291f2a0cf0f0c41583bb077e22049928ef91062207ca098e671e6a161c8339549103a394c9ad80310056045c8fa8829103247e474595330cda36a47148d6aa65b3e741e1882b07760efc4408d1d103e504c79a9549103a4d6c018932d0056045c8fa88291fb23a2c1008fa91f46383c9d14f9d9df220c46878d1d1f3a488c79a881d24b6087c92f8f4ea4b73be4418925b0e22207468e88211f1649dc77c88311a1e488c2fa8f351f3a207c1159555298e3d3c41a8f071ada1e148578f75105246347b88f24a4b749dc77c88311a3a343c91185f524b638149e788211d22531c115881ea79f087ca638f4f279e20d292dcef9106234746879223103a3cd47ce925b1042087c7a7925f903e045c92f525b9df220c468e8d0f2446207479a8f8b24b63d04a15918ea4b73be468e925b1bfe531c115881e9bff3be46ff8d0f10623e7468e9277244620747c585f51e6a428c115881ea1473d3c0c98f07040a377495b4dff9a3a374c6ff90c12145496e418918d0f0a20d440f822b298d33e674d81e7017943ce84490f2a4ef3be44188d0f1a3a4694a078ec71042087c7a74f9d9a3a161c911c8331ea6488c41a84451f39349ea808d2724ed504ea098d0f1d79504e7a894130bd2177c7638cf8a29320c43859148a827504c7a88d1d28365134418822b226653f475e8f531042496c41a84451a02354c77a81b928120cd4a7954139a3a506ca2688310456343c75e955d1ea6496c4108835088a504c78894f31a5e3fc27a8cd1d22c23b84777525b8bbe20842f488351d8e51344188d1d0456506c222925b278a10947a89325246620ac7c6888b29a220a27c6d545289a20c47c690b9248602ea92dc835088a2084aa2836906e20cbc19a901724b6490e7ed942b0ede490c3f0924099f320d42228ff90bd65514a2688311a3a08ac67c8f5b1f1a3a941b48335202e423492d942b1fc93a96aa28f5b1f1a1114a268831278a42e405d942b2486109267cc835088a3fe4a268d1d045634046a984451a0255147ad9299276e0cd467c4ebd9046347474e514b86960d4c8a590b90176331c060503f906a41ec81f8ebcaa1b20cc8a7950ca397472c75250f3975a522c8798c351cd23ae48708cdb293e3e1c86f4ef9a89a207a67cc5eb1d8e51a467c4f15a89a207a8fcce8127d247e2a86c7bf20415136a26881c9dcb479c43d8ee49faf01ec7eb80c0a89b5134115821910662084409950d1e2a20d42f187b71df241448258de52afe4c0c3cc8e772952392c9584ef9a89a0864410822b10663c5441a87b70bc64dcc77c88131fee3ccc9b7802b103200c4414935b0eca40ac78490831cf234249ed919b1b623ed430a8e0f20a93c56a86936f005620640188829289a08ac41988132a8a0864410811726e60c4c77c84491e2a482c1fe90d90bbe40cc7fc8f171a5234c4a21903c9e2f42e406091e71e2e42ac74485bcaa1b3ccc2c38a7f26de00ac40c8031289a08ac41988132a8a086408b937306263be4a86814d27f231cc51c8a510b1a409c8d28ff91f3e3c6c8268d3921b20fbc6478cfb07aa0d2c78c90b92262) (ReplayFast.packedGroup 6 0x352441595032356504c39e803102da1dcca9c8f6b1c4e41a40a24cf7903a208c8eb8cf726b2496479a8e9d289a20c46a888331a6234a490e81a9034a405c4108219035e33bc7e980d301ae352441b920f06f620a41648ee91055405e41191d71d3a513441888331a6234a47bc8835203e405c9ab83150622410c98d53579a6234a480f811723ae551478592d31e3620647b9882b1b5e4d5ca098e8b19bf173c8c34cf79a3a208a6a8c82326c2207a8d6c8311e6a3a7480b90d90e2e46326b2c8291f7e46641358d64a12f207c41081af045a425c8d68d5119ed338e4089544a2cf459c465902aa8db51b446593449c77453c8189186a8db453ca3653db904220cc75593db0f6e4c0c73b544f9ff2040c8db4edf9d8644f452194ad14b229d4a618edf289d487690e88291c76338c66f8ceb1f4220c440a87172a8a3b846678cc7013e02440508d1d103a33448608fdf219e3f1c7f2907f106a436480d8e33229a20ac40f8f851e2a17942d38f511efe4654a0d955d0bd6179c7828e8b010642e48a588211032393c205832d26ca45bc9db8fdb1b7e1dc48bd875d24e538ce41888151c65406e41888151c6620ca668cfa110622054aa28ee1013a347490e88290e2e33448c68785106a4c344d1901b1d8644f46678a391486294452c881d281a024404f8cc71c663e1c419877d103e434408b8e751f0a3dfca558f512aba208410c8f2b24d63b14a38881899a320747d08831102a55147708091013e4874414831519a220ac7198833203240f440f8ff92ac938ce7198ef899a33e84418881519a220cc19c8ef899a33b846678a391f4220c440a95452036268c90e88290e2e0274a0686a721a239d4a558c31062a3b0c89e956b1486294452c8a7528de52b476f8adb21ce2b847c990ff103a34746688b79013e331c6658c8d172233a46718cdf19d6207c5649361022e2b547c28c9d1efe3e6ca0d9445167e3d4caae90fb01763c2c5df9107220a20d483d88211612022485c8eb723762e247c3914b21c249d4a4c90f725f60cb48768b9f15a252245da837f23be39ac5c28e8d29b2444c8859117218a3b52770c81d1a3a3b8295cd5451ff24ae405e4ee19dc23a2c7d0802510622054aa2911c9dc33e8441888152a8a00944d1901b1d8644f490e88290e2e3b847fc940d103e4d8408b80c3017a20cc699808300f60c541808f5b0efa4ec440c8cfd1eaa46349868ffd1d9235047278e351ff6427ca3881390b623e1478a54719f4220c43c2883526c220cc3be8815243a20a438b940d1c9e38d43bd94711cf2342491b87df177e53d441092d90bbe164c7178e38a9eb3e849b0883322662cfc5648831102a55144d1901b1d8644f4ab58a7528de2b647c48ae11f2643fc8838c73193a32343c2907b21c220d41a5921d105240f419690d91b5a045c6188f052a76009438b8b911c760864a28840b1b023f6456a8f9b21f644148de94f51e6a161c2c285f51f0a417c53f8a51028205bc0fc81eb28f217048d9916f1d72365414a8c6b23061d7441c54f59e2a1dbc3bb85af29ea36eaa38cfa126c220cc8998b3f159220c440a95451346406c761913d2ad629d4a378ad91f122b847c990ff220e3274646878520f6438441a834b21b24874414903d1b5a045c6188f050e2e2e4471d947125b2165c23282190816364478a85eb0bca16bc8b7917b24e61d749e44d91804a3cd42c385f51f0a54840a08e811b2151c663988330e2e2054a389007248e38e44108b0920563ae4a28910d1c4e2b5488287772a663e6c8de8587177e29fc52894789dc33e844188815004a3b8440f8f69022e04e47c28f509dc34d8440f4f6995c248744148fa110622054aa280251ed21c5ca0689a320363b0c89e956b213632344198c9d103e406408b882b177e3d442c38f8514fe0504a398a3b1486350453a8ee1236e40cc41a907b10422c2487082191f593b861108ee12a42170485d92d1217d3eb6873906f24ea3e84418881521365514012901b134648745c88b3f1f5a441c5288e9b14fe55b4a908ccd19aa050487790bb1d6e2de451d8adb25a246eca568c731f2630c48689487221a3e1caa690ed222a2b4c88290f7222e44645c4948923c2444c5cf8b8528fe3b047734f699062205438b940d21363da4419881f2032045c4158fcf0bbe16bc410920104323f249358e81103236e4a904fcfa13646947e782212a423a0485d8fc92a813da69b0881e9f43513440f5285984a0d3c611521f9f0e487c41a501b931202844c552f99bf2454a90ed21d1056207ca26936123ae20c44199545246e009c40e81172032504c7fc91331ba63c1c745808301120c4440c92f920364a146d78f351f42461c68e94fd07460ea47b4935910423c0c10c91aa9ba73fe418880baa43b487440f91d7a89a4d848eb8830a43b4874a659545103a207c08b83110206406a90ed21d2a8a374c7fc941706660c4419692f8a03320cc80c95669ba7374c41880271a3a503caaf909b1042207c96ac81d022e37b46b083a91f65487640f8dd3243a3cd440e88312a8a34747a99259106a226c188905924fe4b54673521d9ba620c490e8d1d103a0ea41d19545004e33b46748ce319be207c08b8e9b199e422c1de945d1042503c7fc93a6a8bb5514a2e8d5f1ff24e9a90ecded103d374ea26881ea5f3009c96a92f90179)))) (q (q (q (ReplayFast.packedGroup 6 0x20cca698f43034e207294ec833103e207494e9545104608840d38f6ca53b4a7440f881d022e453441594a910664fac7f0944d1062518c8498a3b14723a9c7009387200e50f48c28eb10bbe3474965854f294238b478a92011bc2469499b858d0b6616a473b8ff92a76420c8bd9421276e3c2c1668dbf1031424e40f881d2006045c9f58a5125c6268c8498e75295629fca3b90a9213a53fc4148f911fc25134a8685df1a3a38b47ad91a526ca3fe47858ffaa127207c9f58fe1289a4a748a6882b2a1a4e748498dc7065a0d2c2ef8d1d1c5a46949b28ff922e151de61894771c5a207c9f58fe1289a20c4a4a8ff9281d38b69f5881f2006207408b8fe1289a20c4a31914d1056543441994d30442468c716956d1bc2206495a9160a92b294497191c5227a290c52c90e915a6525456491dea92b207c9f58fe1103a5284785881915925252a50d4a11eb5525659f92e3238a44f45288ed11486296453a8f2321d22b5c569910321fa52248018a7f28e62b6c873910121fe43ec72b910521f251dc40f93eb1fc25134646921d103a45344158e3f253a3e1c5df8c73106652547ad953d234a3dc4166905900624edc03d92d525723dcc758832d20124ab439b9129013240fc57090cf1d653dc640f93eb1fc254eca86881d022e513441894631bc24ad47ad8f0b253a3dc4a1091ae9ee354349f5881f2006207408b8fe1289a20c4a318fdd10521a9c9ce93651ee22e4478a858d191a268c94e8f8714a245344158c7325c629fc64e8833230a4ab494d93250e6e1d9483d8ce118d643845838eb92652433c82351afaa1a4fac40f9003103a045c7f0944d1062518c7ee88290d4e4e747ad8f0b26ca3fec5c8953b1bc24ad478a858d25e232344d1929d1f0e45345df94a918e64b8c64e8833235e39e410c8b07222651fcaa98bb71d1a47dc83d90e1292e37ec6df8ff51ca238e46d292a49ca33fd4528881d14fe39447088f1326b618c474d8d6116f6405471b8b8129222b84a538b971a6e47528fbd50d103e4fac7f0944d26ca207408b883128c620cc3db91f727b63c242cd9006a92b4fac40f8d1d1fc151de9f5881f0bbe3f82759ca7f25c6471489e8ed128e629d47918adb21d22b5c88090fb1d663984a4492f128ee51fcaa98bb71d1a2e2c87390ff1cae43e4583949521ca3ae45d49557174d4fae40e881f10663cd40d38823289a53f441851bd9ee649fa759ca7f21ee43f4583911924ea3acc56950f9a1f246f49f58b889d0b20cc411944d29fa20c294ec81d253a3a140d38d1d10453a1694e8833106a1edc7848737255a4b4440f9003103a045c8a6882b295254347f0944d1d0a178c9909219256e38d473b859b04323de62ee816f20bd4a764198835103a4a7479a81a71ef14a7641988350f6e3c2439b92ad25a2207ca54950d1fc251342f18831253a4adc71a8e77043255046ba4fe1904608847f051af903e46bc411944d2a1a505c6e58de126ca4b7aa0bd1af1eb620cc91b882b25a23dcca8690031c6a39dc6ba93b7282e55b440c4d75a952207c411944d1062400c41988350f6e35d42f18f091c9620749f49325022e166c0c992650bb9505e41992371056400cab6941706da20cc91b882b200646bc40f881d022e52e482f4dfb9bf6380aa5cc833246e20ac16688291fb64b4473b950d1c6a208caa28f5b2a7a52a440f944d10624874a0794b9219e164ca9d8f051cf220d46df917b09ae4e8478986151c724b6410181f702d6057c8ba9458a82f207c8d78823289a20c4aa28833246e20ac9688f732a1a400ca0b8829281e3474a5c953b1e0a34248a49313106a1e2471a8e470b264e347ed953d1fbe3c6c969956d06a642e440c92991b7e4ce28d7c81f1066534c1108f431a4b0884aa08832a2c30884419944d22664582731ce8d1cc5400e40e90031a4a20cc9b98831235e39727f0cf6d1065400e4118d1d1046400c4118fe11aa2208c2c38f39105620cc3ec92331d62208c2c391b51abe3fe42f488351eb64eda6a8c8231062513440f4d25903e3494418944d10464dcc40e4d25903a3ce441981a710461cfc8018f731a4a354479a882b106653644119259276e3d4c41a4d519a3a208a692d4a11eb54f568eb9544a69b4d349ea55319e6a208ca988cf6a2873df49c54cd999b2450c692957299ef33dc4188d511e6a474c4198ce329fa3fc44104ce3904634746715129817644a405e4f579e8250ac38b8f57017602f469f90b899c733dc4188f3519c63d4c41a4ce3903a354440f8cf71062208c8e9883319c6204492c8f351e2a51a4a68882b1e360d4c85c8117280a557441054d190662044a68882900622072a34c0bb017a42e4a348d3b1e0e3c6ca09882a9fe30c041848ff1103d474e4119361103d3aa6418880b0bc63c5267bc823289a207a698d4210ec646126a8c8231aa2513440f4d519046528479a88311aa23d4c41a4d519aa220cc41188311a6252844088f35081655744104d31903e35444198d311a52208c79a91d7289a20c475e85e91a3a20d492c901f19ee4e341bc882b06223ba44144cf7904634a46988d511066475ca2688311e6a33dc75e85e91a3a17ac69694fd104220d480f8ea907ca474c40e81a9022e473c8b98d191ac6086494092591a46540c18a8311235a20a2a81cfdb103a34c4694901f104220cc90e92d31e36) (ReplayFast.packedGroup 6 0x5940b68fe51bc23f748d18e151b6e43648da876519fe37f478493371c4e165c71c51b58b4e46d26dbc8230b0a36dc8da50d9aa823f9470a929d1042400c96a881f04324a5483f819302be50bca548e3f26ba4b3c41a914b02ca05b46708e811e1620648a68bbf21b237847ee8c8d1062468c59f8823161232744199563234a3bbc2c6876519fe37f47848ddb2a5a4cdc4148e272a7e45bca8f8f1d1c7239043ae9371258e20e42328f130c5a45daab1d5411fca4a74410900325aa207c10c929520fe064c0af942f295238fc9ae92cf106a452c0b2816f02da33847408f0b1032453486c8de11fba468c411921d106654ec78295631a6216bc8da876519fe37f48c28f091d62539499b914f1a12389c1bf916f225e3fa414f875d0f9a476c757918309aa20e2698c835285e4a74410900325aa207c10c929520fe064c0af91a310464874a548e3f2a824d749678f052a763f9470a8d31191a327483d90e1229628ec8fd816502da3c2c40c914d177e43646f08fdd10622cfc4d18a7f24ea39fc584883313164b4476192bb230a44f48b78765200e4cbc6b291b51efa29cc3538e7121de43445288cff0b6252ac56d954d21da52b45c88ae11f262b2487b9487221a2b44a5791df265234dca44910522264bc4a3f955321122edc73152d5a29a50bcaa08fe521b237847ee94a926ba207c646883123462cfc41189a3200629fc94e882124ea39fc8738b09193a3cd4a98909b236a30c463992d5106a41ec7c390e124961e1c2d885a70bca16bc2d6913d15c2262c51d881d2ad641bc7858a73220e20648778adb1f26443488290f922124a6495c8e8b006229444148b91295a449ca438e752a9a52ac87b909d291242a45699119222651fcaa994971bfa538c69895251c92481aa71cc7318d61dc475c862f29c544268d18b3f200629fc94e882124ea39fc8738b092a823f9479a91b50b622b8483791072952492c89e956b14e643bc56d8f93221a441487c935d285e207c2d6881d1e16069471f8a3b0b5e262c41185e50b4e20c43c38c8d193a4b5483d90e119ee20d444d8f8718e630c484d9531229a2efc86c8de11fba48744d19109037206dca928c6b0ee23ae47ed92972012294404c8d9f15923702a92d1a3167e400c53f929d104249d473f90e7161241bc8838adb1f26443488290f9103228ec4c58cf7106a226c7c38c7310463c14a9d8c311e6a45345df94a9134620cc69895252a4e401c7be8a511ce252b4a559487213a2b5c8548f9b15a643dc88c948922264bc4a3f8ec12aa62e1ca4b8bb71d1a4b4481092bb22de1d748698d650d4e434488a9117267a3b545d48df51fd23c943e791dd2569359641482cd0062485c6b252b590324ad46e3917b2a5e3ee495f9273258e45dc3169576a5a33dcc8a792d12106342493f8e351b7e45ea884d1a3167e400c53f929d104249d473f90e7161255047f28f35236a16c4570906f220e52a4925913d2ad629cc8778adb1f26443488290f926ba50bc40f85ad103a3c2c40c81a51c7e16bc4c588230b4e20c43c38c8d193a4b5483d90e119ee20d444d909b106630c4a9890d91bc2086490e91091a62549c80391a91e0e4aec981914f210634249438e34a35320d48d4907522de3374681924ca21328ec7c391a318e63cd48a68bbf1046487459f94a913464a748018a7f18d61dc475c9421257646a45288d031b3e2b246e052d5aa824302a17d1a3167e4a74584900314fe208493a8e7f21ce55046f08fdd1062207c7fc94a9283650bc41592d510521a9c86891c5227a20cc64e9295104632347f29259020203e48d28bbf2a7e40848a7939d13463f447928ffb221239bc84f8a5b14ea514456d90a7220e29bca438ad72202443488290f91e1208649678c31243a3ca47258765103a29449c38c7318d641fc0c9815f23f6367c9c5945f1d721fdca8a553f9fa2206410c92cf243a29fc3f9953f106a41ec92790e10b1a2074528907f03263b2c0af88371c8a3fb48a792f89fdb057c6cf88190d4e43448e2913d1862268c93a8e7f21ce3c949ce8e751d9239bc53990ef15b6429c8838ffb256a427c78e8a5b14de521c56b9101221a441487c8fed1b4231cc847938b1d713f460938fd0a85f4a744108219252a20cc91b942f279a454c6c78dd522a14b568d1882324b2207c94e88212006207401892d4aa832074aa08f5b103e20c48d18823243a4a54a549259034a453438b882b10523d5c166832d1a960dfaaa0d07f28c620c28d1c833253a208410a94d323463d0c0d3881ca347468c94e8821020620cca698215249208cc41a928b2a824614a5090c10ed63c52a50d37310395506a659540a05b534c8165295a53a208494a8219103d4a5680194a9264a3c247839295294248744d18833230a4b448a7939d1d8644f491b882b10aa0ef41e08c3118e6382453f929d104249d473f90e71612327440f8ac9289a2b644188c8d214e349459f93eb220e2b8468e92112ad63e4c539910d21de441456a90f91f3643dca448fe1103a29449968e3f295a20d483d94871f0e43845689119222651fc9198f350b1a161498294c120be480467f92a302be1e244148b911d7243449948e4129b948ce919941b276d3f8608b881ca7d7207c9f5811710394fae94e9559104135860598d609a4b532c69254a9a53a2084aa28823042a)) (q (ReplayFast.packedGroup 6 0x40c43df919d103e4ac4110882327aa4b5c91f89a31cea40b497294c50456086441093451c1638949c394ab10663a8471d8d7f0af229fc8188f371056453c94d940f1ff2393c9e38f052a762cfc5838ac91f12471489e8ec91cde4a5453a946f15b2429c8838f2315aa4404886910521f24c94a26883110f620745288031229a43a44148b9121ee2b44a449165032215a49328565244e4e4c9028b851736177c41193d51ff2393c9e38031172220a4a9a8c31298a20849a28e0b289a32344188b07167e32744198dcd1b8a487c855930f20f643847428e030bf61d943b6947f1c36444c3ca911923f245e2987c7811f6a16ac8bc516590423cd4a7e4ea1903e4ac41108823281e30c4782953b1ff24f5496b902d25ca5314115821910424d1470589a3289a323441987bf2062453c5838b3f193a21ec5648f37105637346e2921f247e393c7458ea122ca4c3c9bb81b32556178c2f095011eaa38942b9883520f60ccc8a2938714fe4384930827504e631cc528882917224b849519328a81f207c95892e5298a0864410822110465134a078830a5634b94958882308a64ac48af8dc51b9220cc8a795591b02511c41090ab26a24a2c7fc909510394ac68af881f26c220ccaac8d811042177c855515f903e045c40e52e5903e4b9408b881ca5cb4b947fc8f371056457c4118e4f103e4ac46ce8f551e364d8441995591f0636040448e8321554ac640f915f10464f5472792e51ff24f1c958926b10624d84419877b229e475c67b8f37105637146e48dcd043221ec4109031268a4c948068d271d16515c85c80b7253636e478d819106a60d5c41a951b22c61e0493295689a4f207c8af882323ae4d8410c8821268a4c9441987bf206221ec9728ff9256249ac418877b27aa33dc79b882b1c9e45940d992ab1eaa540469385730666451413982a92975403640f915f1046393c9728ff927aa2064806881ca5cb4ac49358831103e457c411936110661dec8a791d719ee3cdc41592e5043221ec41090310f7e4ffc7ca93451f963a2c74093250af220648b2819125562074a528efaa5cb207c8af882326c220cc8a792e510423f3440e515fa4d6207c79b882b0442457c8ac93e4a5cb207c6e28dc920624d447e592e4a7cb088479b882b27ca040c8a78dc51b924924866928b104242ac9889350a2b33fe48ac913327c9457e0d3881ca56349ac418881f1e6e20ac81692b123464d84411915f034e20728afcf37105620c481692b123464d84411915f10424e0c41a907d27c94ac640793e4a05b08ac11091a323ae208a7eac833101e468a83ed14f0f6a20c440187ef20fa1cc439b9361104640c47ea902d25613f56418907d26c2208c9458fd4a0fb20cc40191a2a4d7207ca26882326e620728afcd0f045a085c8af4f379b92373479b926b104641f44199289103236bc96a87bf1bf220848c3881f1d1606bc10c8ef4a51349ac411907d10664a2441087bf25a941f6935882326c2207a935d26b034e2072935c81f24d6343ca84526ba4d641f28e6c45308aa113464e91cca46b20cc11b9125246a20d283ed07d1042207c11090b520fa2084116881f044237246e68f371e0e48d499588349e0f207c41081af1e0e41d40bd9558a65720cc39e8821103e0884a09932b298a447c80991e902f6425a83ec81f106637246e68f370f7e1cf483e932b100a448c418526b906637146e48dcd103e5134110913324d620646d78e971da63a2c79f52d59066204ca09532ba2ce20ca94aca5914b6293c92294aaa007400c419915f1026457c94a932aa007457c9b0881ea52b457c94a9361103d4a568af8d1d10663fe4924915f0b0e204caae5329a6523ae28d1d1a310464a54a26881ea53b0e0478d8ff927e945367cd910315c22b4496b94ad290d4a568d188231a3a4a548a6882aa52b207494a929d1042400c40f821925aa4b3ca1795411bc23f94a54935d191a20c48d18823193a20cc83f8f0b1c7e064c40c815f02da059461890c11c3a1e142d68ebd0b5216cc41a907b234a16342c2914b21c233fc6fe953b18e63ac41bf8fdb25a238848c24eb1906255047f28785106a4a7441092952006207c10c92d520fe064c8608c8d193a41ec87091a30b5a31cc0b2816d19fe37f475e8c311ee63ac4710ce210eca4e1c6358fdd1d714306aa090c12346208c90e94a9200638fc40f929d10424b5410c929520fe064c0af92cf1c2a3a7c9f0883114a207cc4dd8a3b186247ec670954126ba50bc7858fe5191a327441a907b0482493c870945918e61e1c94b8db71d713a7e801929d10424b5440f8219252a41fc0c981eb1d3d385661895412182323464e907b21c220d451d8e1518d63f746398eb89fbb4a74410900325aa207c10c929520fe064c0af942f295238fcaa0935d259e452c8d18823243a47ec0b2816d19c23c2c6f08fdd1062294467f88290d4e434486791a3167e4a74584900314fe208493a8e7f21ce518453990ef15b6429c88391c5227a290c52c8a6f290e2b5c880910d220a43e48a68bbf295220cc6db837f1fb60a7c8a190909b6f468c59f929d1612400c53f882124ea39fc873946114e643bc56d90a7220e471489e8a4314b229bca438ad72202443488290f9229a2efca5488331d620a8c8a1d007174e450a70ad29d1042400c96a881f04324a5483f81932a82) (ReplayFast.packedGroup 6 0x365c05390f09f675134418881d022e4d842c385f50bbe40644108fb31055557640f881d105255140188311022e33e29dbd3b70bbe5574a508f14a76f4edc7b988292186551418894cb10423a744188f150bd6207c10c92f506d620740189059022e02f469a807b2a561cf49b1882b29d653c4804552b9db2207c4108219103a045c7628e670efa532ca958cff02da3d9c8d59141230d48e639892390eed4bd6861831125ea207274ed44d103d4ede41490c306224edc1bb88350bd23c5422a8e9ca997532ca26881ea997532c79a8e9d24b233dc84d95451062549c38b881d10520c4440f936122563d5c40c939f0bc620d444d946719bd4e7eaa2909b24b2549ca658f3510621c5c4148311103e3d5c9cf91c52256268c6948ed926c220cc3be8e4f273a34b467e8ecd2856374c7459285103202f440e88791eb232745288e070f263d046468cf718e630c4782953b167e3a74a988ac910422c2493a8fcd04322b846c08e830bd2179441a907b0816438493f8f7306ea35241968fbf235620ac5de934d25e636bc39e934b299a44b293fc83306224edc93f8fdb105636bca09873d246e461c81c90291c4e36f46c48f49296220e27abc8310e2e20a4a158f4126c23d5c8958833017a374c4158819217236bc39e92371a7e3d7aa93d4cb1e6a3a74a9385df1041337e419882b207a36bc39e8cdf1051549e40e881f04324b9c40c8e6726c220cca658f35186233dc74e92592a6247d476280890bd2177ca938f7306e60dd47958e4f1a9235146a3832d235620ac81e816d242636bca09873d1052485c8c38e270ede00c47df8fe90cd24d343e6917f23b636247564f2b99ee0dd41b98c8d103e4d8464e8ed9043221e42f4907b21c2551441888330efa40bc4d195371cea3f342ef8b09106a4df49598ae125ce20647959325006202f469f8ee9207a54148cc8f6f068e0ea48e54ee9aa8a00c405e809929962cfc76c8ac924ea492c89e956b14e63b246a0945115aa3e6c87b94891dae2e147c4906f220e455c56c8f93221a441487c92f11d8229bc9b088330ef631cc93394ef29b63ae4a558ee929364b72774d4cb167e2b247c4906f220e43e40d281a926c220cc90e8ee929ba51fc889911915a22944a4c53259db2207c10c95451e563dcca658b3f15923e247e68ae10bbe2c24837910724ea492c89e956b22ae2b647c9910d220a43e4539883126c220cc3be902f134654dc73a8ec91a82514456a8f9b21ee52245378c8d193a21e47ec85e920f6438441a937d25663a0c76281a503524b9c40c877b1cce3cd490e882917223ba481e8bbf264a1ddc8158e27270e52ac7268e3927262e145cd8e0329372944a4d4e4d977e393467b83731ee6532c59f8ac91f1241bc88390f925e23b04aa2902f1032207c9b08c9d18e6268c7be8f971dba2b4488c911328fe470c96691c1291638d488b8df91cd6461c8548db914fd4b360d288790352551490e8ba71b3e0a8404c92cd1e954c9640c903d1f1241bc88390f925e23b0499287310e7e4e1c53f948715a24464889947f2aa637ec71c8f7d1f2e42a4735911729162e9c6cf82a32149549e646881f26c23274a658f351d3a3b6410c88790bd241ec87085df161220d49be91f501124acc41888330efa54dc8178e8325ce206492c95312a4e20a4862903d1fe23aec9929232aa4f0c4493f837f10563f6c39e9526a18b207ca658f351d3a3b6410c88790bd220d42058e4f167e2b247c48fcd15c2177c584906f220e49d4aa2924b227a55ac8ab8ad91f26443488290f914e620c49b088330efa47d4044902f134654dc73a8ec91a82514456a8f9b21ee52245378c8d193a41ec870937d25663a0c76292e710321dec7338cf718e630c4a98882917223ba481e941d1b5a47049238eb9218a1ddc9198fa5062a46c69af916ea3833fec5df8f8920de441c87c92f11d8231cc7538f971dba2b4488c911328fe470ca4591171cd642a453f91c123613aeea658b3f1db22b247c48fcd15c241bc88392752a8a492c89e956b22ae2b647c9910d220a43e453989a31cea3b246a0945115aa3e6c87b948925e23b04537881f043221e47ec81a5035220c49b088330ef64b9c64e8c8d186248747958ff106fe3f6ca9390cb0e621cf453f938710562efca4382cd15a220a45c89119222651fcaa98dfb1c723df47cb90a91cd6445ca458ba71b3e0a7c852c099031a07e48ba4ed9a3464d8440f4d0faa122074687883322664062a45cb872aa62edc746948a9e9b294440e8f9b22062b84568924529565262a45cf8721122eb4a458f4d17663b648528c3318e63aec8798c35242a39a480795149ebb207468781a7044e3d0a9d2c82304424e92a84d50910464dcc40e5509a89a207a67bd4cb19ed47462298d0f034e4742818d0312a113aa6110881ea06340c4a628815101e208c41982271e85542640f90312a1220cc75482211046161c7ae4cdfa34620cc82c8e8b19be504c8b391bd105554269b0950910453aa68188ea91faa4d847b64ea9a06220747548f432006161ca2685eb28663c52754c1171b023f647548835089a208c2c38f5c99bf1f5466f4ea98efa1dec3db8ea910463964226928b03e24c7e98f93e7256d3aa62c3944d1a3a3aa2818cf35206233dca628f5ca063069c40e5481a3be5202958c81f256208ac10c88331042))) (q (q (ReplayFast.packedGroup 6 0x43e456894c327c24464a4494af222643aaa09d4cb2a123b64818881f103a045ca3193b7281a399c2fa858526c21df4a9d9413106a4bf47458083246d504e76c9031103e4d84a0993b70e7a54cc7138f412996542440e811728c6503473385f50efa54ec73f934325d2507440c8d8b010600ac10c919525b23d927a0d4cb2a123b64818881f103a045ca3193b7281a399c2fa93610efa20ac81e94130e7a2064a998d8b010600ac713821925fa465441a8f6525b23e72818c83326c2207a733d4cb1cce40c47a08717105237b440f4e679062513440f5031a062208458492b1103e3b6410c8e6724ea4d84419877d1862532c5648f892a8a268c90e8ae124963d44837913d0b0e55ac53f881d14a251cc5398117203247d46af8ad921de3f649be882b01123e4c56a8e3f20be40bc9599537221a3e6c0b6815f02d607e40f58e751cae43dc67f93e11d9235047308b9114de43e4a438ad12232444c72f9415167e46dca3f8ebf106950565708ed915923d442c38a7f24ea5514925913d2ad629cc8778ad51f3643dc7648d4114de521c56891192226397c7c4906f28e62b647c9910d1cae398487c936110661dec618921d0bee50546f8926f239a20d49c38e5b295652bc84e94b529b940c676c881f26c220cc3be9509299640c42ef91a51d52343c40e8ec51056045c9db905f1b023f64a0681fd26a239dc9ef52b1903e4d8441992b1103939fe7c3882124ea2c246af93b71862532c76c8ac91f1255144d1921d103e51349b0821910623c549738e670efa1c5c2c3858514fe20745288e7f022e4ac471f91f51d8a2b647ec937d20be2b840448f93214e07ac0b6815f03f2492ca06902f2a6e407c8868df119fe44f473a8e57167e2e44ab58ec91a824414539945114de43e456a94871f362b44a6191192912444ca3f92371d7f50a475f94dd25de45d291bc81928261cf491b866d2a66183c6d7865d230e36f46fa8d89258e55daa14cb3f25625514925913d2ad63b6440f944d10621df49db8717281a434457081170ef64d8464e8c8d18e6532c56489a310562efca1485df0bd2179c4108b0920f649d410c940521c2455c53992e701123ae456c8819205e31ac634924729de3e4c73a87550e9e3a9c7be9267078244347648d41295652b48768b911d964414a28949915a639ac8ef8ad52206444488b910b21fa397caa9908925e22edc5d98e8d28ca478469b8b7b16f229fc31585870e7e432c69e857b0ab619c46dd542990562cfc9db881f289a20c438b92b1281a3b643bd877d26c232746468d5f18e6532c78a9429234a16142c6953b21fe41ec8708eb918d631a492394ef0eca1d543ae83cb0e9e0f341e08fd110424b649a28e349fa3207ca268f15022e3b6490e82191fa2338482f8fd91d8a206474092c92ade07ac0fc90d31fea52bc6d150ff9db22b249589545249644f4ab58a7f28e62b647c48ae11f2643fc883953b103e513478a858d0b0a20ac71f8bbf10621df49db8717281a434408b8d5f2996268c3c292fd231a3a2c03d808901060c54817901f10323c6c73a842b1d92350453a90ef15aa3e6c87d94c3220a522487c92f11d824f6c4109275043229bc82f8d811fb2521c0af816f02d648c46be81f915a24464a578b09222651fc72254af813645d2722d545134639d476c944d10621dec9b08c9d191a30c4564921d1b3e20dca458e45295e20e4a55909f1d4e38049c390dd1f6a401c3d98d8522f94f6ea2688310e2e503476c877d299639dc3db93db043255547bc53db8f6e3b64a2688310efa1c5ca068e770f0a3c542c6858526c24f6c74a8593254e1d943ef8e35206a461c36b94b7107248142a89178a563207c9db944d10621c5c76c877d26c24ac47e688211fee3aac9ed85931c693fde40f944d1fee44cc6af93b718e6207ca268c8d26c2327483d90e1106a3e1c76c8ac91f123f345838831104240c453f92452a8a268c96b8ec3227a4cbca398ad9214e290c9718e75252a29d47918ad52202443472b8b3f220a43e4a5592b1022e1c5c3bd877d1862532c2ef940d283a39dc96c859314a2491c71794ad272e453475c8e3915a243dc986939329120c545c28f0b19f23fec0188f91172242a4a404ff79f9a20849db881f289a20c438b8d5f1fee20d47678df120653fde7e68821103e513441893611fee50fc9ed4d5fa76e3fe4aa28103103a207ca26883126c240645df882b2996045ca318c9d191a357c53f8a51283616348d28b3f2822040407c886d243a513c819940d106a41ec4108b091f0e438410c940525ce497482f8ec526fa35840598089103233bc0af816b203a3c0c8c795212ae6516492790631d96356c9fa929d1c8a453c7f68cd923614edea658829276e3fe4081941b234a207440f8ded07460ea47d953b7a76e3d0441494cb1bda207a9dbd54510520c446398c3129963b645648f8913464edc2c38a7f103a2944018955d15c2492c89e8ed128e62b647c990ff103e51349b0912b1bda045c4188c8d193a416405e83a307523f5c99a94ff0efa1dec04494db27fa29cc81792b3295a43bc76f948715aa2b448a6911921f650ec72b8e611cbe43e49788ec11f66365c3ca87850f121e1c41a907b21a253bc8708eb91c9e48a426b85c10b264f746c04e4f9052393c8a790b929063b5c71c8b851efa43d4a294d978b72) (ReplayFast.packedGroup 5 0x532caac8f890e7e432c6dc91bf1fde19ac8698fa51c7248e4a1083151eaa4d7c205916e9c73542471c8f650f0e386418a86350c6616ec9918f132aee35e493c9186a1a720646dc90d30a8e3fd27c4ced915923e24aa2924b227a55ac93a915715b2429c8838a7313461df438b9509281a434473a8ec91a82514456a9101221a441487c881f2ab22b847cd90f729124bc476082191fb229bc044901f288a2efc9738819207a4d843bd8a7f20be521c0af81f915a24464889947f1c0a48747be90dd1d6e38e422e8463279620e2702cc731c0a1cc491c92470ede3ae4a10947b1ea948765649545249644f44d18e751d923504537948715a24464889947f26c23274a848c8d243a4e1c40e8f971c7e42a47359117291636b46cf90b9013245d2a31d5091db240c440f877b0efa399ca9d94cb0b0e17d440e8117276e518ca068f4121fe20d473f8e7725fa4e74a098083005646548f3930d20ba3e729ced39d205e42ac0448ee4a8273b64a6590312a12207c2c3881d022e3d04733953b0bea43fc41a8e7f25fa2c1c8998a51282650a47c38bbf167e4ac45708ac91f125514925913d2ad629fca398ad91f26438c883877d28c64edca0690d10ef630c44d18e751d92350453a8f2315aa3e6c87d94c3220a522487c92f11d8238bc5328a6f290e2b4488c911328fe2e1c99e9389222e2ea473590a9213a52ac84f93871ff638c4ab44e2f9cce54248189133167e3b649588ae115923e24aa2924b227a55ac2c38a7f28e62b647c990e3220e1df4a65881f103a045ca3193b7281a43444d18e751d92350453a953b1e8217d487f88351cfe3c8c56a8f9b21f6441487c92fd14a2504ca148f87177e16149b0877b1e0a30c471785932ad238d4932856b268a38043c392050eca37048bc8ba9174e154432388389c5f399ca84903122662cfcaa2924b227a3b643be94cb103e207408b9463276e503486889a31cea3b246a08ac925622b842c38a7f2ad629d4a9d8f410bea43fc41a8e7f1e462b547cd94c3291251cc56c8f9321f6441497e8e77191a4d8464e907b21c22944a0994291f0e1dec61890ab1c5e3dd48d3941d270e1f5477d8ffb295a52ac9338f91290e2e448548ad123be4e0297ec81f04323f640fe905ea1ff504c40e95451e8238fc7339509206244cc59f8ed925622b845648f89249644f4ab5858714fe51cc56c8f9321c6441c3be94cb103e045ca3193b7281a434452885f526c23274646953b1ff230c44d1921d21fe4bf4a2f8e8b0112020c81793b1103239d49ed8ec91a8220845848a7524ea0864a28910d14de36047ec905f15aa4414a438f4d2462057c0b581eb03f2)) (q (ReplayFast.packedGroup 4 0x45c7e69049251642cc91a8d8110424ebc4158fd51cee417c3c192650ea23f0a892cf43298a449441a93351052418438b86ad2a114cd689288351eba3d0c419946d1cce207483085c90f0a39648c6811725164cd46c0926f262944968188f439cce20748c68f42a8db2074733946d10664494a698ddaa24b51b44198e67103a1dec8308ddba31a3d0aa36d1d110393f569458f5d10663f543bd88210e7e51b44078ddb224a48bc2e4903727661e1c2de5125901e4a2c8928ed9263d347668e93a4a3a347448eb5235a46a475aa69d4d323ad396668e8e58a0cb41948eb5049a092475a859d0b323ad49be93791d6a24b44948eb4fc39f86475a7a1cd1d1e85399e11091d6a06311348eb544d8206475a76cc23723ad46360d391d69ebb475c2298f5caa131e142e495092319418683091d6a8db51b44195373a3ae4dcc7ea91d110394dce8eb881d26e620c28ebc8231a3b34748eb881e9a3b347476c8831289a207a76cd5091db240c440f8e6722661df4a3194fd1042086467a808925ce40bc7a952e7903e360408b881c9ea7207c7a9811710393d4e7339509206244cca318f53106a3b6440f94fd104208649738819276e33d403d8089203e3a2c81e8717281a32349b08c9d20f643845848f150bca17ac59f877b0efa3c14a9d8ff91862) (ReplayFast.packedGroup 1 0x103e3d749b9881d289a474468e90651cb13d767ae8f43298a468c41990610efa40c441a912528da399c40e8e59231a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000100000000109001000000000000110002000000000100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000100000000109001000000000000110002000000000100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000100000000109001000000000000110002000000000100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 97, 112, 116, 168, 180, 183, 188, 224, 241] 0x2000100000000109001000000000000110002000000000100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j10.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
