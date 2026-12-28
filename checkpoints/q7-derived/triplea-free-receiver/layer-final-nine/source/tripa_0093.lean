import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fa3c4768cd)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc357f2fc)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x7f07e)) (.fork (leaf 0x1ba2744a81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xefdd8256)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1a626c4b893) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x12581a)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x1da2c45682d) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x105603404)) (leaf 0x1c237c6c861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x12e23c44887) (leaf 0x126645274))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xd159b244)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c629c51883) (leaf 0x150870))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf95eb3d4)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3ec778df)) (.fork (leaf 0x16e25c49817) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe3dc024e)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xb8569236)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x10e615266)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 2 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 24 3 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 20 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 26 7 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1e23bc768e9)) (.fork (leaf 0x14624c42883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd212414809)) (.fork (leaf 0x1c22844e899) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xf4de2258)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1161fb)) (.fork (leaf 0x16a2644a885) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa213424811) (leaf 0xdedb624c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x108175) (leaf 0x109e0c416)) (leaf 0x400708de1b8360680a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13623c4688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1921a424845) (leaf 0xd5da4246)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ce2dc53827) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd219424829) (leaf 0xfe5f525e)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1762744d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe95cb252)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x11462126a)) (leaf 0x1de3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 19 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(inc h 10 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 22 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(inc h 28 5 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1021fc3e861) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc6d8630a)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x3205404805)) (.fork (leaf 0x14227c4d88f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xf25dd3b8)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x13225449885) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdc5b1360)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c237c6e8db)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x10760740c)) (leaf 0x1c236468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x19224444885) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x123896)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x19231c24847)) (.fork (leaf 0x16a2b452885) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xfbdf03de)) (leaf 0x1fa3846e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x14226444819) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe6dc6250)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xbad6e238)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x111e1c268)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 6 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 18 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 12 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 24 7 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 21 5 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 3 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 27 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1e23b4688b1)) (.fork (leaf 0x18a2944a885) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xcdd94242)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3205c0a813)) (.fork (leaf 0x1c230450821) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xf75e725a)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x13e2644b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xe0dba24c)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb55632c4)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x10c611266)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1f23dc748b9)) (.fork (leaf 0x19a27446885) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15787e))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1025fd260)) (leaf 0x3bc3f86f8da1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xc3)) (.fork (leaf 0x1422744d88d) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xecdd2254)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc057923a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x116e2626c)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 20 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 1 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 26 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 23 4 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 17 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1e23b45686d)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc4581300)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xf0dda3b2)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1a62cc4d893) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdb5af35c)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1da2b44682d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x106605408)) (leaf 0x1c23746c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14e25c47887) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xd259d338)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x15a2ac1682b)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xda19431825) (leaf 0xfadee3da)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1422644b895) (leaf 0x143856))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe55c3250)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xb9d6c2d6)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x10fe18268)) (leaf 0x1f23c4748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 18 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 12 3 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 24 5 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 21 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 15 2 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 2 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 27 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1e23bc748b1)) (.fork (leaf 0x12a23444885) (leaf 0x12163b272))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x12223c0880f)) (.fork (leaf 0x1c22844e821) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xf5de4258)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1aa2744a885) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdfdb824c)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb3d60234)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x10ae0e41a)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1161f7)) (.fork (leaf 0x19a23445885) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x124898)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x19231444885)) (.fork (leaf 0x1762ac5182b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1005f925e)) (leaf 0x1c237c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x5b036)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeb5cf252)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbe57523a)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x11562326a)) (leaf 0x1d638c658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 19 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 1 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 22 7 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 4 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 28 7 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fe3c47786f)) (.fork (leaf 0x12621c42883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x120810)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x9a11406805)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xf3de0258)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x16a25449885) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdd5b3364)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xb0d5a2b2)) (leaf 0x360300588ae1582a048030)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x108e0a412)) (leaf 0x400708de1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3102a04c09011221842008) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xce12423807) (leaf 0xd4da2246)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1ca2d452885) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xfcdf23e2)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc216424819) (leaf 0xe7dc838e)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbbd702de)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x11361f26a)) (leaf 0x1de3b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 19 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 0 2 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 25 3 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 10 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 21 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(inc h 28 3 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x3105209411021441004) (leaf 0x124e42274))) (.fork (.fork (leaf 0xca13424845) (leaf 0x122814)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x13a2540e815)) (.fork (leaf 0x1c62ac528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xf85e925a)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xea15429845) (leaf 0xe1dbc24e)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x11b806)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x10d613266)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x340580a012223044010) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd95ab248)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1622b45288d) (leaf 0x158900))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x131832)) (leaf 0x1c237c6e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x73)) (.fork (leaf 0x1422744a81d) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xee5d5254)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x11e88c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x118e2a26c)) (leaf 0x1da3ac5686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 20 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 14 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 29 7 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fa3c47686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc3d802fe)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xf05d93b0)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1a62cc4b893) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdadae24a)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x15a2944682d) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x105e04406)) (leaf 0x1c237c50861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1f23d4728d5)) (.fork (leaf 0x18e23c44887) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x10218420821)) (.fork (leaf 0x1c62ac51883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd219431825) (leaf 0xfa5ed25c)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x16e25c43817) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x128820)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb8d6a2d2)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x10617b) (leaf 0x134838)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 18 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 12 2 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 21 2 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 2 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(bitC h 60 0 2 (by decide)),(pinD h 27 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e23bc768b1)) (.fork (leaf 0x14621441803) (leaf 0x139842))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xba1340e80d)) (.fork (leaf 0x1c23045089d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0xf55e3258)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xdf5b724c)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11a804)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x10a60d418)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x112a23)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd65a5246)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xff5f725e)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x4e01c)) (.fork (leaf 0x1762744d81b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xea5cd252)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d80a)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x114e2226a)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(inc h 19 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 22 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(inc h 28 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1021fc30841) (leaf 0x11e635270))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xc7d8830e)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x11221404805)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12c8a8)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13a25449885) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xdcdb2362)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x119882)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x108a0f) (leaf 0x108609264)) (leaf 0x1c234450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13222442809) (leaf 0x12964b494))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd45a1246)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xfa1b42e84d)) (.fork (leaf 0x16a2b452825) (leaf 0x153876))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfc5f13e0)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe75c738c)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xbb56f2dc)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x1358ba)) (leaf 0x1f23c4748c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 12 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 25 2 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 21 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 3 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x3105209411822042804) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xced96242)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x420740c815)) (.fork (leaf 0x1151a1) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf7de825a)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x16e2644b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12781e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb65652c8)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x10ce12266)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1f23d4748d9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xd8daa248)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1722d44c895)) (.fork (leaf 0x1da2b45588d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1035ff260)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x6604c)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xed5d3254)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xc157b2f4)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x117e2826c)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 20 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 1 6 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 17 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 29 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1388c0))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xc5d84306)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xf15db3b4)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdbdb035e)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23b4688cd)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x106e0640a)) (leaf 0x1c237468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19222443885) (leaf 0x128649490))) (.fork (.fork (leaf 0x107145) (leaf 0xd2d9e33a)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1021fc2083f)) (.fork (leaf 0x15a29451885) (leaf 0x152874))) (.fork (.fork (leaf 0xea19431825) (leaf 0xfb5ef3dc)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1b22844c895) (leaf 0x145683286))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe5dc4386)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x11c808)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1021f43d85d) (leaf 0x110e1a268)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 6 2 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 18 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 24 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 21 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 15 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 64, 46] (by decide)),(inc h 27 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1e23b4748d1)) (.fork (leaf 0x18a29446885) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xccd92242)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15e23c1780f)) (.fork (leaf 0x1c230450899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1c220430851) (leaf 0x12d8aa)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe05b924c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb45612c0)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1338b6)) (leaf 0x1d638c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x15a2744888d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xd7da8248)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x19a31446885)) (.fork (leaf 0x1622b45588d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1015fb260)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x60040)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12a8a4)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x13683c)) (leaf 0x1fa3c4768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 8 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 1 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 23 2 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1121ef)) (.fork (leaf 0x12622c42883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc958b240)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xb21240c809)) (.fork (leaf 0x1c23045089f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xf45e1258)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x10ea1b)) (.fork (leaf 0x16a2744c895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12689c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x10960b414)) (leaf 0x400708de1b836050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x110189) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x19214424845) (leaf 0xd55a3246)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1021f43085d)) (.fork (leaf 0x16e29c51887) (leaf 0x154878))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12f8ae)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1762744d893) (leaf 0x14585a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1298a2)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x113e2026a)) (leaf 0x1da3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 7 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 19 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(prev h 25 4 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 100] (by decide)),(inc h 10 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x125643274))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xd0599244)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xc216410819)) (.fork (leaf 0x1c629451883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xf8dea25a)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe2dbe24e)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xb7567236)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14266)) (leaf 0x1ee3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1a626c4a893) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd9dac248)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1da2c45688d) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x104e02262)) (leaf 0x1c237c6c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x7c078)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12b826)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc257d23c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1fe2043f83f) (leaf 0x1378be)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 9 2 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 20 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 2 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 26 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 2 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 5 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fa3c4768ad)) (.fork (leaf 0xfe1dc3783f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc3d8023c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf05d9256)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1a625c49883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12589a)) (leaf 0x38c3986b0ce18e30843046))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1da2b45288d) (leaf 0x2b9))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x105e04262)) (leaf 0x1c237c68861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x14e23c44887) (leaf 0x126e46274))) (.fork (.fork (leaf 0xca12422805) (leaf 0xd1d9c244)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1422741081d)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd219431845) (leaf 0x12e8ac)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x16e27c4b817) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xe45c124e)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb85692d0)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x102a03) (leaf 0x10e615428)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 5 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 2 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 26 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1e23bc768d1)) (.fork (leaf 0x12621441803) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x11e22c0780b)) (.fork (leaf 0x1c22844e891) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xf4de23c2)) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1aa2644a885) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdedb636a)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb355f2bc)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x10a60d264)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x13623c45883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd216428849) (leaf 0xd5da4346)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d638c35863)) (.fork (leaf 0x1762b4558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d21a424829) (leaf 0xfedf625e)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x42004)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe9dcc252)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbdd742e6)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x114621440)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 19 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 13 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(inc h 22 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(prev h 28 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1021fc3e841) (leaf 0x11de34466))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xc758730c)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x9211404805)) (.fork (leaf 0x14227c4b88f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x12c828)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16a2644a893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdcdb224a)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x119802)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x132834)) (leaf 0x1c236450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x19226444885) (leaf 0x12964b276))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xd3da0246)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xfc5f125c)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x1b22844c819) (leaf 0x144858))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xe75c7250)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xbb56f238)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x13583a)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 12 6 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 10 2 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 21 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 3 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1e23a4688b1)) (.fork (leaf 0x18a29442805) (leaf 0x13a844))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xce595242)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a624c29813)) (.fork (leaf 0x3403005089e13826048020) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xf75e73cc)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x13225c49887) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe0dba372)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb5d642c6)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x10c611420)) (leaf 0x1ea3b4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x13a2344280d) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd85a9350)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1422744c895)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x102dfe260)) (leaf 0x1151df)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x64048)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xecdd23a2)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x11762726c)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 66 [82, 98, 2] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 96, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 20 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 13 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 1 5 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 26 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 11 4 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 23 5 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 17 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 29 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x138840))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xc4d82302)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xf15db256)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1a62cc49883) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdbdb024a)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1c2374688cd)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x63e))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x106e06262)) (leaf 0x1c23746c861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1f23d45a875)) (.fork (leaf 0x13222443885) (leaf 0x128649276))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xd2d9e244)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xfe1dc1f837)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xea19431845) (leaf 0xfb5ef25c)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1b22644b819) (leaf 0x1438d6))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xe5dc4250)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xba56d2d8)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x110619268)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 18 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 24 6 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 9 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 21 4 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 2 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 27 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1e23bc688b1)) (.fork (leaf 0x14a23444885) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x121892)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1c22844c891) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1c220430859) (leaf 0x12d82a)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x13a25442815) (leaf 0x140850))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xdfdb836e)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb4561234)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x106a0b) (leaf 0x133836)) (leaf 0x1ce38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1181f7)) (.fork (leaf 0x15a2744688b) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xd75a7248)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x13a25446885)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x130830)) (leaf 0x1fe3846f89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x5d03a)) (.fork (leaf 0x17626c4981b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12a824)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xbed7623a)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x115623444)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 11 2 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 4 2 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(prev h 28 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x14621c42883) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x120890)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x11e21c07807)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xf3de03be)) (leaf 0x1c236464859)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x13a2644a885) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12681c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb155b2b4)) (leaf 0x1161b1)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x10960b264)) (leaf 0x400708de1b834050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10e189) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xd4da2342)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1b634c2d853)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12f82e)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x13a26c4988b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x129822)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xbc571238)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x11361f43c)) (leaf 0x1f63b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(prev h 19 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 4 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 3 1 0 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 10 4 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(prev h 28 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x124e42482))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x122894)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13225c0c817)) (.fork (leaf 0x1c62cc528a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xf85e93d0)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1ae2644b887) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xea15429815) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x11b886)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x10d613424)) (leaf 0x1de3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1a625c4a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd95ab354)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1622b45282d) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1318b2)) (leaf 0x1c237c6e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xf3)) (.fork (leaf 0x1422744681d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xeedd63aa)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc1d7c23c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x13783e)) (leaf 0x1fa3c4768e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 20 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(pinD h 2 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(prev h 26 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 11 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 17 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 5 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc458123c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xf0dda256)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1a626c49883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdb5af24a)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c2364688c9)) (.fork (leaf 0x1da2b45282d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x106605262)) (leaf 0x1c23746c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x18e23c43883) (leaf 0x13b846))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xd259d244)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1c628c31823)) (.fork (leaf 0x1c62cc51883) (leaf 0x151872))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xfadee25c)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1288a0)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xb956b2d4)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x10a17b) (leaf 0x10f617268)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 5 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 18 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 24 5 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 9 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 21 3 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 2 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(bitC h 60 0 4 (by decide)),(inc h 27 2 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1e23bc748d1)) (.fork (leaf 0x11a22442883) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x18220420821) (leaf 0xcbd90240)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xda1341680d)) (.fork (leaf 0x1822844e821) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xf55e33c4)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x16a2744a885) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdf5b736c)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11a884)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x10ae0e264)) (leaf 0x1ca38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1141f7)) (.fork (leaf 0x13a23445885) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xd65a5348)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xffdf825e)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x54028)) (.fork (leaf 0x1b62744d81b) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xeadce252)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11d88a)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x114e22442)) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 19 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 25 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 22 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(prev h 28 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1021f430841) (leaf 0x11e635468))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xc8589310)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x5a09406805)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14b866))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xf35df258)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2744a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdd5b324a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb0559232)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x108e0a264)) (leaf 0x400708dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3103205409812022443008) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xd45a1340)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1ca2b452885) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xfcdf225c)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb215424819) (leaf 0xe7dc8250)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xbbd70238)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x112e1e26a)) (leaf 0x1f23c474869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 19 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 0 1 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 68 [67, 72, 76, 84, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 10 3 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 21 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(inc h 28 2 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x3105209411821441004) (leaf 0x124641274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcf597242)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1322540c815)) (.fork (leaf 0x1c629c528a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xf7de83ce)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16e27c4c897) (leaf 0x13be704de))) (.fork (.fork (leaf 0xba15429815) (leaf 0x12789e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xb6d662ca)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x10ce12422)) (leaf 0x1ea394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1622844888f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd8daa352)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23745089d)) (.fork (leaf 0x1da2b45582d) (leaf 0x18c711620))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x103e00260)) (leaf 0x1c237c6e8d9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x78070)) (.fork (leaf 0x13a26c4a81d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xeddd4254)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x11e80c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x11862926c)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 20 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(prev h 1 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 26 4 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 11 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 29 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x11d633270))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc6585308)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x10a20c02803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xf1ddc3b6)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a2644a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdc5b124a)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3b46e8cd)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x107607262)) (leaf 0x1c2364688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19226444887) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x123816)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xa213424845)) (.fork (leaf 0x16a29451885) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfbdf025c)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1b22644a819) (leaf 0x145e84286))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe65c5250)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x11c888)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x11161b268)) (leaf 0x1f23c4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 6 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 18 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 12 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 24 7 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 27 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1e23b4748b1)) (.fork (leaf 0x14a23442805) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xcd593242)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x19e23c2780f)) (.fork (leaf 0x1c230450891) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1c220430821) (leaf 0xf6de625a)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1aa2d44a885) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xe05b9370)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb4d622c2)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x10be10266)) (leaf 0x1da3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x15a27446885) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xd7da834e)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x16a2944a885)) (.fork (leaf 0x1622b45582d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x101dfc260)) (leaf 0x1c237c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x43)) (.fork (leaf 0x1422744d895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xec5d1254)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xbfd7823a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x11662526c)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 66 [70, 82, 2] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(inc h 20 2 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 1 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 26 2 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 11 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 23 3 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 2 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 4 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 29 2 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x114a27)) (.fork (leaf 0x14622c42883) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xc9d8c240)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e899) (leaf 0x14c868))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf45e13c0)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744c895) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xde5b524c)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x102175) (leaf 0x109e0c264)) (leaf 0x400708de1b836068060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1f23dc5b877)) (.fork (leaf 0x11e23445883) (leaf 0x13c848))) (.fork (.fork (leaf 0xd216424845) (leaf 0xd55a3344)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1ca38c32863)) (.fork (leaf 0x16e29c51827) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd219c24829) (leaf 0xfddf425e)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x13a26c4981b) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe8dca252)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbcd722e2)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x113e2043e)) (leaf 0x1f63bc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 19 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 13 2 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(inc h 25 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(prev h 10 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 22 2 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 16 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(prev h 28 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x11e22443883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd0d9a244)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x14226410819)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xf8dea3d2)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x16e25c49887) (leaf 0x142854))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xe35bf24e)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xb7d68236)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x10de14426)) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1a62cc4a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xd9dac356)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1622b44682d) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x105603262)) (leaf 0x1c237c6c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x7e07c)) (.fork (leaf 0x13a2544681d) (leaf 0x148860))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12b8a6)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc2d7e23c)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x119e2c26e)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 20 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 26 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 11 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 24 3 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 30 2 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d547a38d951532363c53c8a9715062a045008a13144628cc5248a631486291451c8a3b1462288450889ff13ee27e407084f511c9363e7aa8f491e963d347a88d951e8e3d3c6c78f53148e275c53089ed14f6280452e8a131486288c5194f559eaa3d1c51a4f559eaa36545124f559ea23d5450a4f519e9a3d445024f4d9e9a3d2c4f74f4d9e923d344ee4f499eb23d244e04f5993723c644dd4f539ea629a27abcf571e8e36547aa8f511e963d3453e8a7f14d23d3c5308d8f148e28d45128a15140a27bc4ed8f53939a247c4e74d8f94d228e449b8a3a9e9f29a4527893b14a13d5e7ab8f511eaa3d1c6ca8f4b1e9229945338a4f14a23d3c4f78a05142a289451a8a47149228e45198a23142628044f68d8f1382275c05989cc9b1f26e46c789ba9e9f3d347a489db13ba273c4e08e5113753d5e7ab8f471b2a3d547a88f4b1e9a3d247a28a4b149a28e451a8a25142a280c50289f713de276c4ee89cd138600544d289aa9ea33d2c7a889f09e97279478d89e69eaf3d1c7ab8a369e8f28a47928a2a9eaf36547ab8a269b2b286478e8a1a9eaf3d547ab8a169eab3d547a88a07141227dc4f889e51b2a279a7abcf571eaa282a7abcf571e8e27d27abcf571e96278a7abcf571e9e272a7abcf571ea626da7abcd891b0e268a7aacf471ea227ca7a3cf4b1e8e27827a5cf4f1e9627227a7cf531e9e26d27a9cd871b0a26827a8cf471e9a277a7a3cf4b1e8e271a7a5cf4f1e9626ca7a7cd851b06267a7a6cf471e9227127a3cf4b1e8e26c27a5cd831b0226727a4cf471e8a26ba7a3cd811afe266a7a2cd7f1afa26627a0cf411a953d0e6a48f4191f2351a79acf3518613cfe79a8c2e9e7b3cd46164f3b9e6a30aa79ccf3518513cde6138f3591de3092799c00912c6002a798c00912c2002a797c00912be002a796c00512b6001a795c00512b2001a794c00512ae001a793c009128e002a792c0051266001a791c001125e000a790c001125a000a78fc0011256000a78ec0011252000a78dc0011246000a78cc0011236000a78bc8fb11e2243278ac8f911de242a789c8f111f62422788c8ef11f2241a787c7e900153c363f3800a9e171f940054f098fc6002a783c7e100153c163ef800a9e071f740054f018fb6002a77fc7d900153bf63e3800a9df71f140054ef98f86002a77bc7c100153bd63df800a9de71ef40054ef18f76002a777c7b700153bb63da800a9dd71ecc0054ee98f62002a773c7af00153b9600587ad00113b8e00587ab00113b8600587a900113b7e00587a700113b7600587a500113b6e00587a300113b6639b80069daf1cd40034ed58e66001a769c731000d3b4639780069d9f1cb40034ecd8e56001a765c729000d3b2639380069d8f1c940034ec58e0a001a761c703000d3b0638080069d7f1bfc0034ebd8dfa001a75dc6fb000d3ae637c80069d6f1bdc0034eb58de6001a759c6f1000d3ac637780069d5f1bb40034ead8dd6001a755c6e9000d3aa637380069d4f1b940034ea5800e1b8c0024ea3800e1b840024ea1800e1b7c0024e9f800e1b740024e9d800e1b6c0024e9b800e1b640024e998d8a000a74bc6c300053a5636080029d271afc0014e918d7a000a747c58d00053a362a3800a9d1715140054e898a86002a743c54100153a1629f800a9d0714f40054e818a76002a73fc539001539f629b800a9cf7145c0014e798a2a000a73bc513000539d628880029ce7122c0034e718912001a737c487000d39b624280069cd7120c0034e698902001a733c47f000d399623e80069cc711ec0034e6188ee000a72fc4630005397623080029cb7117c0014e598892000a72bc4470005395622280029ca7110c0014e518882000a727c43f000539361ba80089c970dcc0044e4986e20022723c36f001139161b680089c870dac0044e4186d2002271fc367001138f61b280089c770d740044e3986b6002271bc359001138d61ab80089c670d540044e3186a60022717c351001138b61a680089c570d2c0044e2986920022713c347001138961a280089c470d0c0044e218682002270fc33f00113876004833d0015386e004833b0015386600483390015385e00483370015385600483350015384e00483330015384617180049c1f0b840024e0d85be0012705c2dd0009382616780049c0f0b340024e0585960012701c2c90009380616380049bff0b140024dfd858600126fdc2c1000937e615f80049bef0aec0024df5857200126f9c2b7000937c615a80049bdf0acc0024ded800a0ac40034deb800a0abc0034de9800a0ab40034de7800a0aac0034de5800a0aa40034de3800a0a9c0034de1853600026efc2990001377614b80009bb70a540004dd9852600026ebc2910001375614780009ba706840004dd1825e00226e7c12d0011373609580089b9704a40044dc9824e00226e3c1250011371609180089b8704840044dc1823e00226dfc11d001136f608080009b7703fc0004db980fa00126dbc07b000936d603c80049b6701dc0024db180ea00126d7c073000936b603880049b5701bc0024da980d600026d3c00100d2000a6d2c00100ce000a6d1c00100ca000a6d0c00100c6000a6cfc00100c2000a6cec00100be000a6cdc0430001366602080009b2f00fc0004d95807a00026c9c03b0001364601c80009b1f00940004d8d8046) (ReplayFast.packedGroup 6 0x42f647290b31e26137428250bb88263df448050b99e5e0d3a85bc8e509ce1d0428350b58c4623aa859c497095a3c4a858c1e711d142be3ad875911fe0c1447a50ad8dae1b4c855c26f11e542a61d581bca14f05b447350a589ca035c47550a391da147c32c50a19086212c84fc3ef11fd42761d883f2a13723b42928658a13309b447950978a4a1d343668796a12b13ac2768f12a12709ac479509185ae0b4c788508f8c56197a846c2d911e5422e3eb816ca1133f8c43d8ef3210f1f3c78b508585aa0b447884dfd91da18e432f4df9920237e46fe840a9eff3dfc47e508387ea23fa840c843109641fe1f888fea0fb1cec3a38f12a0f733747968cdea0f305fc4754fef8ad23fba83bc213046941d64768119045138f671e8e47033541ce71f8e4b033539162038e45081541c60d281caa0df21fc47e506d906e20d477a8eff1e2d41ae4718091028a005a834c8ff0e96419e40588aea0cb04f40e385caa0c71d9478950618e821d4c789505f91ce04d40a68f80a0bb181c2e84e8f9202237446d8e8f1d32241282dc8db120141662b18f16a0af1674475820b1f1941562ce85d2a0a73da4250849d20a303cc827c05311c541362ce85d2a0971c7443f503b9e5e1ff481d50299202235c76888dca047082c104820d2042408c814504991ce05a40b58dbf208f38dc78a504588e21aca821c7150e1a3c4a81dc6750f71408e480884311d2215443f88810e12408c77488e90b4240ec2f85041806a05a2814d021041a08241059028a04724043899022a07f119c286503d906e23da81dce630bad40e676090379cc63c4a81ac8e90be617b42d0902f9d823c4a814c901108623a442a887f110240a481750338b3e3a142f9502f920223a442a88dd205e239a818c75f1e2540be4c488f3006a262447983631de223a442a816b205a3c5c40688f6a05b23a42cf855f0be540a64748855108621fc440898911e6221c81482db11ce0d8c01a902d021605a4472813d0e261c2478985a1092e175a816c8430176239c0b4902b9ed204f40e285caa05323a438b870f204f3c4c2d084b50be1409626085f0a0473c4c3af888711b5408630285fb11da0824474501f841208747c8501d8876238a80dc75f0e7a1e7280cc85f10ae23a41d38900a02f0c241818797202b1b3447a5013860a1d3c1f7501185f20bd4472847511e9403e2a9854b1e2d403647f88431169402e01580910175402645a88fea00f051c0ca50058a4a239402a9003811203ca800c3b3113224027ffc19b1ffb05e40bf8f149ff71c7c38e871901763fe601a88f29fef3da404585ce9feb23943a8874b01ee3fce02d88f49fe310344804fef8ad605ec78b8f311e293fb647b88110f9220ea7f5c40b12013fa6474815903c93f9e476810f0cb13f9632c88ec9fc721fc47e4fe19af6362a7b6cf6d19513f7e7b68ca69fbb3db46524fdb9eda328a6c7cd8f16d13f666c78b669faf363c5b24fd59b1e2d8a7e9cd8f16c13f466c78b5e9eaf3d5c57d4f5b9eb62b9a7e7cf5b15c93f367ad8ae29f973d6c5704fc99eb62b7a78fcf1f15813f1e78f8abe9f8b3c7c55e4fc39e3e2aea7e0cf1f15713d567aa8aae9f7f3d545564f519ea22a427decf51151d3d367a68a5a9f773d3452c4f6b9ed628fa7dccf6b14793d1e7a38a2e9f6f3d1c5164d959b2a287a7dacd9514393d267a48a0e9ecb3d944fe4fb39eca27ea7a5cf4b13d53ec67a589e89eb33d644df4faf9eb226f27a2cf4513593eb67a289aa9f5735f44cb4fa991f6226a7d3c8fb10c53e9647886829f4723c433d4fa191f616c27cfc8f907813e7647c839c9f3723bc1254f9991f206e27cbc8ef00213e5675887391e253e4e3cb87991d6226447894f918cbe23b27c7c02111c53e3647583b102f206dc1024f8b8b3a16a47c4c1e511d13e1e10481e49f0b23f4302884311013e0e47b86d3106d3e060b988e69eff210c43d4f7d91fa18047bdc85510f93de6479823b053e099a7bbc8ff0e9e22ba7bac8f70da2201c41a4f73911222c27b8c803100a3dbe09b81949edb327c7918ca09b1f2d6c7908b5c9eab3d4454a8f551b1d3d9e05680af11d23c442638f291e253d467a68f511ecd3d567a88f5514c53d367b58f4d14813d467a68f5114893dae51c8a3b1ed3023c47284ab012a238a7b3ca5f14ea29dc7a78a589e9b3d347a38a309e9b3d346ca8a209e9b3d247a68a109e933d947a489fe9ecb27dc4fc8f5f80ba2394239805911c53d5e7ad8f5715d13d6e56d8f2715b93d5e7ab8f551ea22b5c5628f631eb629e45308a63149e290c0588a389eb73c7c7ab8f491e9a36547a88f4715ae3d8c56c8ac11ec22ab45498f5b13fe28447af8a21146229127b1cac7158a24fc5344f61958e2b1454d894315393d7e7a48f4d1b2a3d1c5638ac515262a545408a8314ea297c7ad89ff142228845188a41147228ec06e84ef11c93d6e5418a81158e2b144fb89f901be13c44724f579e3e3d5c5614f1f956a3c7c55b4f579eae3d447aa8ab115662a6c54e8f5b1486298c6c78a931ebb2a044a08a829b1f363c53c4f5b953a2a6c51c893914753d567a88f5514913d467a88f4714653d467a88d9514453d467a68f5114253d5e7a48f569e9b3d247a68a009e933d247a589ec9e933d247ac8f4513ae27644e689cf137e26ac4d28915134d3d5e7ab8f4d1ea2)) (q (ReplayFast.packedGroup 6 0x23948ea80f91ec3034c7884f539ea629c27abcf571eb73d6c7b08f4d1ed63d1c6ca8f491eca3d2c7ac89d3139a3c7c5698ac51f7602d45274f619ec23d4478f8ad31ec629c27b0cf1f15aa3f1c5698f6115513d4e7a98f4f1f7629ca7a9cf531eb2274c7a58f651e9236547a38f6b1e9e29527accf591e8a3eac4ca89931f5a269448789a69e3f3c7c7aa8fbd15062a047df8a9b12822a7292cd25911d6496c4768bfd041a2fea92cd25912022ff43228bfaa4b72ff48d38bfaa4b32ff48d08bfaa4ab32fc7948cc0a4af495c47a925511fe1d2c6745255a4aa2394673830919d1495e92a88e519d20c1c673525599d242bc67352539a1e3cbc68852519a4223dc9008d1ea49f349c7998d28a497492c475924f11fe35948008d62a49f358c6b2924b249b2244475524b9aca45a46b152499aaa45746ab524789223c4a90ec05b243948ce89a9232a48b23dc3ea883ca033406442a8feaa48705740aa8902a48330cc3348c34a47f00ac0b4523d8146029c48151f390aa41ba6f5cded1bd6379c8f9523b8102024c8e25239805645aa91bc5f111d148d647584eb0b4e42d2919c8ab07dd48c611688eca45323ac3159228a45f3cb4789522d8b4606d4474522b9ae635d2914c59d2169489e6a691351a9d48964809139240a23b4324822ca44716748da5221840a23aa6dccdb91e21482e045920aa43f053c0a58902a43b0e140cb521b84b2240a90cc8eb043606d410252178ba210c42e952158ba2174c7b4896f20a1484e0a881611e2948461c08f14a40b4814480520f833a249c0cd51cba396066a8fbc05b23ed483616c920b806a02ea904c43511c5481e1058209041a2404474920590aa47ea901c86d23f548063eb88fca3ff3d2c7b251fd907623da8f5c8e500a647aa8fdc8dd120147e66198677186947de47a8f5f00a61adc8fac66711c547ce47291bb1e22021c07c51e3a3c647628f8c4b5097a3c4a8f7c85511c147b67af805b23b147ae04c912aa3d3237c48051e7846e0af28f2c85320dd478e47a896d0d7547862b5818111d5477e480885511bd477641c88f6a3b722c447f51d98d6a23d28ebc8d9120147564728087233f033407c51a7a34e467a8e9c8ff05ce0fba8e8c8b311fd473e3698796a39b23d414489190519472e48b8196a39318c431c88eb034a23a28e3c59304614716185830d1e21470e2b485630335470689a887aa37f04648ded19b210a45ae8b580ab017946ee06580cf1e2146e647e871d203221fa8dbc8070da220e28dac8e90c5617dc2f951b391d608046dc8204a36305640a68f14a35f200c40491ad87e623fa8b5d14d017624c48b551ab834a06d42ea51a98d321a8448251a7843a18cc47551a591ea3b1c76786baa3471ce43b0879aa343085c10f88ed233f18ec474519d80b603ca8cdc09f010203128ccc8ff111240328cbc8ed082a084c115519591fa214c4415193910623f2889c67f0d02444a8c8c803115d463e06a90a51e2146363cd8eb70f2d462e0a9815712054626318865ca30f23a48a581e5014e054c48151858932169c2e6518391ca03d449a80f6a303238c21e8969086d45fe41e8979106d45f647481b503c945ee47b9119106e20e43e491798fe23c5a8bbc6d10dae45d614288f49feb1d3c7fa51738a1a23928b8c05305f203ca8b7c389070a44f441a516d810245ae0498f10a2d345a41df8900a2d3222c44c88ff077623aa8b3c8ff0fda22d28b2c28711e9458e4808631112a23728add15b12263e3a8b0d15d22bf220447e515da03223f28adc8e31b5a36dc00c515981f623928abced91e25382e6f98e0b1b5a3c428aac8e9229616a40da88eaa2a723f4391912ca2a321ec47e514fa23243fc7f8514d817a2444060514b83c623a28a4c6390c6223a447581b503c5451e2ce85a3228b080c4755143827206528a0c59311ce04e40ca513f86120be41818797227b1b4447a513b8b26198289cc90110aa18e446e513785f20fba89ac84b11f944ce38887071e2544c6472850912d6141a897c195033a371c7218f14a25b23f43ea887aa25703cc472512991ea1fcc78586baa24f023403f8f10a24b153c2d285d6a24723a42ce86430be544861098209042a2404475888911b9447e13388f2a23b239428489710a19446e1058234a23320444068f16a22f1e5c3cc87490ec63c4a88ac1e111d1444e26c84e11209444647290b31e261374284510f91da44362c98658a21714a4292822ea2133da404885d4a20f238c23886670869441647f84130762440e1fb895507e944067b481c50aaa175287fc813101e3c5a87ec8ff05ce0ebc20883f4a1f71f5c87950f9827a239a87bc13721e143d610b820b216a167447550f382d6239a878c139027a238c25385caa1df071c42585caa1db23f4421887aa1d723fc0c983f6a1d31c8c873c2db11e543960ef88e8a117422c4734f7b9ef623f2871c8e31232438600d88e2a1bf23943a685250a05435686a8ccca1a7434c68d50dda1aa333a86dd0d519a143668698d1ca1af239439e84e30a0d43566648f2b1995434e68b8f311a3143468598f13219f16842ea50598aca4162866c21311d2084c105821711d616742f8507ba0f63382865d07b19c5432683d8ce4a18f33c41898cf2a18b23f4421887aa1870bcc15e50c191ca140c2838eb51cca3c4a85fc3af07e5) (q (ReplayFast.packedGroup 6 0x4bd697a92f0a5ef4bdc92c52efa5de2f5c97952f9975e4be26c7cd8f25953f667ec92ea9faf3f5c9764fd59faa4bfa7e9cfd326014c0e9818b451fa13f265648fc89f832a7c7e04f499e923daa7dacfb51f713d267a48f469f6b3ed47db4f499e9236527dacfb5141a3ecc4e88fb09f5f3ebc7d589a8a2d345a492653ab9aee35e47f050f180b643c2944d28911c94abe0e792aea573155c95c506da0da23da88bd01b222d422684488fca02f0be480b52a3893a4a8a941c20b25053fce4018ff2a26f44dc47f53a98faa23da8c4d18911d9470690091c0a36f46dc47b5149a34e4522861cf292185412e82588fc9ee73dcc47f50058a6240128bfd17f11ed4e9e32f88eca1c7438c7c74e459c8a24029d2cf3306ed4e8e10388eaa7430804475539f8c4e23aa9cec65d11d93c86790858ea73720f447b53998cb623b29cbc61d11d54e5630f88eaa7271884475539184d223ca9c7c8d712014e3628488e4a717007447153898032238a9c3c17111cd4e160b788e6a70705a447353818bda23a29bfc87d11f94df644188fca6f7189447553798bea23a29bbc5f311d14dd62f788e8a6e714144725371915e23fa78dcf1b08c94dbe35c88f4a6db3ccc3f5536b9e4e15229b4cf2509193d9e0508f66a6cf1024480536583fe23aa9b1c40512014d862078900a6bf1adc47a535d8d7623d29adc69711e54d6679787b8a6af10dc4714fa7a2ba3e9a78ecf1d00d94d5611588eca6a708cc4765351846223b29a7c87b11f94d3611488eca69708bc476534987ee23fa9a3c50711c94d1628188e4a687142c4725341887a238a99fc0f711c94cf607c88e4a6770a2447a53399e520af299bc28d11e94cd614588f4a66703d44725331803e238a997c01711c54cb678e8478a6571a5447953298d2223ca993c69311e54c9634788f2a5033c24940532391ca1d3c29285089fdf06147f75321835616b4474531f828a0652712c197032a05fc0bc8e251e294c76472830323054c6e47685250cb94c6647e88470f9e457a98bc6b311e94c56048802d01754c4e209890111fa214443e5001a2d24004475531191fe210c457530f813e02ac788530d9e521bd2985c209042623ac4448900a613205440b8904a5033be4940528b8a0645cc7538ecd25154c1e79081a29eb33d644ea53059eb2274a981cb6b16d94c065b58b6ea5ff2dac5b852fd978a2f2297dcbc517954be65e28bc6a5ef2fb45f852f597da2fca979cbed17dd496692c8c00a5e3496460152efa4b22ffa92ad2551985495e92b8ceaa4a7494c6895251a4a2348a927d24f1a55489e9138d50a49349246ac524ba496359a976cb6b16e54bae5b58b74a5d32f145e652e7978a2f3a972cbc517a14b8e5f68bf4a5c32fb45fb52df97da2fe296ed25918094b6e92c8c06a5b3495466252d7a4aa331a96ad25719d94b4e92b8ceea5a3494c68a52cfa4a23492966d24f1a594b2e5b58b76a593496460452c7a49635a27adcf5b15f14b169138d52a58749246ad4f579eae2c42960d2930b9612bc78952bf91fa1c74300887ea57b0e3c1c88f14a577240c7018e09072610127f9c80510023fcc0ca52b98cda1ffc3dc52b7883e106c48252b5806a00dc34752b380b64ac61c28194a553239c05a92a8a55f23ac05581d1255b46ec10152ab91ce0314954c1cf02e54a9e89a887aa54b239417780cf01f14a8e7b484a701764a8601588e2a53f240475b8ebb11b54a762ac854f1e2d4a6e8e588e2a403480447b5297811202ea885c8fd0e3a442c472929705b6042c90588e6a53321548af529791fa1c7488588e511fa210c1ed83cf252e042c90a82db11ce042c4218035046a02ec05e9023205623ac2ce88e903a205ca94bc10b23cd4a5641a88f6a527174c73385caa3cf181411452778216154447188e7005e022405d50f19ebe3efc8b987432515477e42a8900a50b1d5c942510b91fa1d3c47b83cf07b2259c8858843116e200440188f523be129c47380351ec63efc0ca819721e204ec0988e4b0bf63c54474835f02b205aa7dfcf5f00b6140a8efc8f507b2238c02b914311cd442e47e871d0e3e1c243a7871311ee259c88588eb24ca477c471802d012202ec7df810b0a0e3d7c0a288e31086005c45b823b24fd477e47e87090e26442c47592650e3e1c743a783cf1ec644c4085920b11cd4a46898850711c63d7c933510b91fa1c7c38988f707aa259c1ed83b907622404885877d0da24a0c47a92911046477c93b88e9034a078c04f80ab1e22025c8f3529192ce23f43a78843116d4a3e7af846f24ce238a946c0971e21442e47e87090e9e23dc1e789671086408c45b910b11ce200447a8f71046a3d7c02d811925113e1e7c388e8a51739c478952898f36140c2838ed321654a1e1048230a50b200445b52838412083448088e910aa236a940ce851e2d49fe40088f4a4fb3c2478b527b920249e61d888eaa4ef45741ff88dea4eb399c85a52739cd239b485a5271821649be04580baa4db1b4447a805524cd49ae2ce85d4a4d336cc78852678da245dc11d88f4a4cb13742718f12a4c7051447152618872238a92fc2150c9223a292ec84311f9496e138827912053efe089852911c93d562ea897f0b993eb62fd85d50b96167c42391189e8b1154473813702d13d8e292852904513c7e36888f69e9748040b488e69ecb) (ReplayFast.packedGroup 6 0x2e6c96e92e725d24f7496592db25924bdc9d89408a077211c3e7903aa8134bcc92c8f39188230fc61e8c5718a6313c6368c6918ca3f446428c8128113c86743841f1d16106c95b93091e4150c68c09341006e447aa17c98d207950b689688f2a85708fc99c54258822105ca128900a8531b3c47a5427848642e2a12c6311f21508e88c91dca84344648eb53f391e61c849f9541f90b63c5a9f9c8f30cce1f5422993f2a487487c9218f14a83b41b48af541b90a21f349bf53f991d64004a0293f8a83323aca0bcfef26f550562598f12a82731dc34f8c74a817316462a93b52815504690093849e373c6c482540f8f9221448af540d80a6016c47a88e30fde4a72a05cc6d18d2320c63f9409a602501e97f8cb319624ee47db8d031f715016315863924f5500e47b87c923fa3bd49bf5401875a0edc9ffc9010c6223aa9fec58503294fee31e862d24f54fe62ce937a9d933b2478953f78762240488c91faa7eb00bc47153f38d9e4c929f8c8e71f0224849c353ef91d24de49c0859d10aa49ea9f6c3b112014fae042809b1e21395e479844d2656395c93053e9a6de3c0c98b53e78f323afc7c953e58e3e23f29f1cc6318f94f866318c78a7bf30e46254fb59f6a314279dcc3918a1435686a8f3aa5df4bbc79d4f37a1aa3cda97dd2ef1e6d432686492faa7bb2e5c97d52f9a1924be29edcb9725f1436686c8b7ea6074c0c5bf53d9a1b22e12967d2cf16614f5e58c8b309e934b3c59b53bb96322cda927caf116053f265788b08a58b4b147e44fc19f823f22975d2eb1f6b3ed4978d2f121ab4354865d0cb2193432492bd25721b34364928d251259f3f2c9675215a42a23927e5cfcb249d4a268c692889f973f2c966d2c525994ae63e892b8a58b3d4c9625287a50e23b28c8d19111fd3d667ac93baa60b4c147a44fbba60a3eea7a6d3051e994f5698293baa5d74c149754fb5a60a3ed2978d30525e1435698290d4a1974c1486550c9a60a432292bd30524ad436698290d8a4a34c1492852cfa60a4b3a927d305249d3f2e9828fcaa59b4c1496652c5a60a4b128ffd30523fd492698292489ea74c147a953d38ca221aa9e8c7750ee54f3e3ba868aa79b1dd429a53cb903e1a229e4c8650d0d4f1e44f867ca78b227c2d953c3863e036a9e0c39500254efe1ca824ca77b22743424f51878606ea7a6cf4d1ea14eee7a68a8a9f773eec9dd51ffa3fe2a1a924d249150d3d267a48a86a7773d245464f539e923d4a963d2c71add3d0669f8f409b2b34f47a052d1a5a234d27dccfb91a694b5e96b8d949ed73dac6ca53b9a5ae33ea9dbcf6b19f53db66448f6c9fa332247e853b5990e3f429d9cc5d18e14ec662d8c70a75f31746394f359e6a311296fcf3518854b2e9658c42a5cb4b9496f50dda1ba4b7a96ed2e525b94eb686e92dca49b2e445d35227971e2e9a7e3cb8f1751363e5a08d8ea5ab2d0496a4f579eae2ca27decfbd1f8d3d467a892269f573ef491351ffa3fe29b27a4cf4914d949267a492489f6335c46ba4faf934a3eba7d9c9a71f5d4b0e4d292c29e8f269c9615253a4a634ca96cd2d91e8d365696c8cfc9f6f4b6467b5255a4aa33d27a3d25519f13d267a48a549e9b3d247a651ff9e9247fa963cd61258d492e6af924a9e8335147a04f439a863d0a968cd0925a13ee668392d0a5af32dc96b4f6b996a4b5a7b6cc9d1ed93f4664d8f6c9fbf32647ef5301992e3f7a7eecc951fb94bfe6498fdc9fb732447ed52ed991e3f6a975d2eb18993ed67da8c3aa5d73ed461b4f3598463cd2965cc211e693cfe60f8f3ea5e7307479f4f3d98363cf292ccc191e793cee60b8f3a9e73305479d52f1a5e23ce279bcc111e713ed67da8f36a5e33ed460952df97d64b7a96ecbe925bd4b865f392e0a5b72f9497052e397c64b8a964cbe125c54bd65ef92f4a5ef2f7497a50d5a1aa4bda977cbd925ed3ed67da92eea1ab3ed45ed52e597864b9286ecbc125c94b9e5df92e6a1b72ef497352e997764ba283dcbb925d14bee5db92faa5fb2ed497d50cba1964bf297ccbb125f93ed67da92f8a1972ecc7dacfb5172943265cc8fb59f6a2df292bcfb51701363e5ab8d8ea5ab2d646c74fd996aa3f62969cb531fb13f5e5a88fd6a1a72d3c7eb4fd5969a3f527e9cb4b1fa9436686c8fd2a6072d1c7e94fb59f6a4c0a86ccb491f6b3ed4597525196663ed67da8b16a59f2c6c7dacfb51601493e5828fb59f6a2bba7e5cfb515e53f3e5688fce9f9b2b3c7e652cda59a3f2a7e4cacb1f953ed67da8fc8a59b3ed45664fc795563f1a913caa91f8d3f165538fc49f872a947e252c5a58a3f0a7e0caa11f853ed67da8fc0a58b2a8c7dacfb515093d4e7da8a889e9b3d347a94fbb9f763d4a7dacfb514d549265378fb59f6a294a8ffcfb514ad3d667ac91fea60b4c148ff4fe19af23f827d7c9931f5d4b0e4ca8fae9e833d049614f439e8649227a0cf4125893d0e7a19226a5a34b449665253a4a6493a968d2d1259d494e9299250a5a34b4486c5253a4a6434a968cd0d25a1494e6859252a5af4b5c96952d9a5b24b5292ad25524ad4b5e96b90c8a5b34b648655255a4aa41ea96bd2d719b54b6696c8cd8a4ab495466b52d7a5ae436a96cd2d921b9495692a90d4a5af32f496b52d999764b6292accb924a93cde6078f36a5bf4b7c96452e1a5c24b6a971d2e325b9)))) (q (q (ReplayFast.packedGroup 6 0x33c99a88f2aaaf45444c0937ca47f04fc91f55558cd64c32aa9c035212202eaaa8c04900a2240aaa7c8ff11124022aa6ccf10eda33ca99ad091241539067209334aa9723fc401810b1eee2392aa4c8ff26164022aa3c0af1e2155164728f6901224d1423788e2aa5b4164a968f16aa87214c9325541a062416aa8ed18f2289537643994dcaa4321449be5539a4be2402a79c8fd11da23fca79811b11ce4d349a9894d1202497c47b8843204623aca9c88e52a4254748cc88e91fe6167409b9214a45f131c9178f10aa4f1584a93553f9b1a3e02a9cc90111fe23ac4449538aa7b157c88c553b826e1f547fc8f4aaa7323fc8e8900922ce13cc3fd8e88a8bb238c333945d220d542ea8588feaa6f31dc13d8c74aa6b0b5ca4f53d38c9e4f4c7d355339ebe016c9b95531892a12a4789552d91d64994a968f12aa5f23d492d8dd5129e4592a96c5af273d448621091809d13240485a93931d1250caa89c90109ba544c93254f5aa263c4aa79c8fd11da23fca7988e711ee5484a7a9353021604643a794e511e600d489088430bf64c4447491d1100a2004a7d94a52a2a23d409e813911c6129c7df8f55032e41e630c9078a24323fc3a788fd026e53ec98854f5aa4223b447e88ff108617ec81088e911d64c2c10a821329da53d480489010e861d544028f71032a450c09e88e3230a4484789552b95fe484c57e502f9da640baa94c03524ae4e0aa93c55f1e2d54963339316aa471b447fd8796a9eb23fc10488eb2616240492f88fd29da4a1480488f529ea4486429950d10424482a90c8ed11fa2394085934d26a62534480951d0bf623a2a8fc2d924155476472810b11fe4c2c10488eb108646648b388010ff63fcc47a8137027a016c8958f691eaa169478b911910a24482a8dc667256954667378f12aa2f125c256950521655456898934711c63d7c8a15513a062214c82d55118d9a1c643cb550fa9321c247894dd591ea4cec8ba823724b5366e8b291751b363754481550d92024a7c8ca550b91124742a76d4ed11fd5426384871324c9541e78995058e12524aa81c38311e954060d581a52169496e05380a324b64c3aa7fcd39257a34daa79c8fd11da23fc473884329fa4d349a9894d20462404475925f11124664a7991d1131e23d41c594f5032a40ac87b912aa9eb3d7c02d805729ea2392a7ec8fd11fe210c08588e50e9e4dc487b88f729f7200440288f5032a015ca7ccfbf29ef129c47154f58e861d54a7888e2a9e7240447e8853253e41baa78c8e51e26499424a9172a9df0304a71915311e553b698591d0a9cf042c47288ff02321d3c09b88fd29ca23cc01a8f4b22a2457ca6f871310aa539ca75c90129d3082c47554e791ca23fc9329371268e3d7c7b854e58e32473aa71c0c1123a0312a70c0ab05a60302a6fc8fd0e124dfc75f879ca9b72394389870929b5537645d879ca9b73c4c85985d129b339c49c654d78162452aa6ac4712685534e93288eb1e26069426f9144a9a3139c26f8f12a99f00a4481505189324142a66c8e3005a08ec02b906aa99723ac0d694c982f24882a5dc4d72975531e7e98b82a98b4e047369376a9874d4c4a6934ca983365496354bf986608f461a54bd965a060459554bb89b62412a5cc23b00ae4cbaa5bc10b26a552ce73394b2a96b3b4c78954b39cc648daa58c8e910ba3b049c054af91d223ac9fc859d250246d2a56d2ff1a0632c47db54ab9f1645f447554a991ca46ec99e5053a0a6127447254a78c624724475821d1f11529609d81312362495c87954a3847242e2a50c56b0ad23c5a775ceeb22a1527e11b9338a93b1c7489f549b90921d14339930ca93340c4a32549791ca11bca4ac49b2689524e818879ca92300bc7bc548f9d823e4aa46d1a11201522e6d58e091e21522601b90f2a90f23949329172a90b2394932911ca9071b449f3504f893a128482788e4a903273401b89cea8ff2de49168b7aa8fb31dc63a947b0d3e12c425c8f12a8f731dc63a946b0d362412a3ccd3921fe34daa3bd2010faa4e0c01a88f2a4f718bc31f927aa8eb2bfc0ad8afca8e704dc09e81390b9612844715471872e08fc85c542b872e50aa90dc251243540c63b19030a8df02dc8a5546d95060344540546b98ee1a9463a54699892096c6235467a29638e485854658f3a262c3cc5463920223f442a91391052457aa30ce811cfe4deaa2fce811cfa4ddaa17d42f23f95176741901ca05f39a4817545b90060e1c84f5459a7e6238aa2bd1b1222951568d890e4a8a7238c930896d2681514642a9236a7fb3d7c9fe544f91e6114ca26c6672649512e3e687d31e2d491e2519246a893211c3e9866526b1506ea0d88fca88f44649cd52039052480a779c9010fde1ff478b9119207a3bcc8fd54458fde3c5aa1dcf5f00b6014ca1d5443a36223a2a20cf170b4a158c9bd543f826e0652a1ed1511de641baa1dd2090cce23d2a1cc847120223ac2df813726f6066c2b5856928673c5c88c9432a86f202c45b543591fa1c84896543390a247eaa04ce0921614f6609b81caa4af0d841af8f14a8634d5c33b9430a49b34e440c8d369f571f2478b52cd91ce3c548d8835f27093d667e58f591f863f3457a92cd1f922c749dd8fd31f563f3c57b8b0b16463d6c7ab8b0f164a363c59e92d3249a495c59c90d3171a2e249ec8ba3173e) (ReplayFast.packedGroup 6 0x57cc473925f011623f447b8593100e1fc433088f50606516c8d79135073640049f7912d254e4224479882124160b4c90388eb1ec6158c7b29392a7df23f40458ffaa26f548cafb83892be6239c77588f511ee57f44c687fd011623f47fd88fd2a7604dc0cd82352a72022c8a892a726fe21242df81cb269244dc0f590010f3e23ac9bd90b5287240bca5090771dfa4fbaa91d5f72be6239c92f808b0826105c48088fd11ee3fecafe9523100e23d4181931329c223a431c95e6a9c3201c47a83030ffe1fc447e808b1ff624041c494e120fe400409b81cb23920694a20531391ee23f43e49312a9c323f4480913507364a9c8968fe3105a23cc3cf879729c222ec466852529523d9474455ffabfe23aaa91d5f711fa239c04584171ff623dc20989012be6497c775953b11ea4dfca9186572bb5580602d819eabff41649bd55fd826e3fcaafdd52726ed57e68af898920dd57de47f88e7026e3fcc47b55f391fa181492f55798aee016cabc93929dd704dc9595539a34254e2773cee71dd5497e47e88e726a64d344a6890124be022ca7988f71ff657cc401880711ea0c0cafb820911d217ecaf355f7a9e623dcaf988e701164d347fd9353129a240492f95f5900e23d418187ff0fe2200c1c4808b0aee54ec02d95791d124e7c800907f0b6e4a9aaf9c8e701164d34a7984171ff623dc1c49353129a240492f81372a764acc47a898d0ffa1e7caf9820911d240847bd55f3826e066c48088eb2be225fc2db937d10a222eca50937aabe324049bf9151117650e2af7d26d11e557b611e88f2abd71aa463b55e985de0c0498755e791fe0e2447e890110aa3dec7f18821226a4814800907eabcb48043ea88f329c600d4af1c1d121e5578647187ef0ffa514c2108f16abbf0c0c8ce55dd8efa4e3aaedc8f7131a50bcaecc8c70f3d575e0278f1cabab027c06c55d390b64dfaae8cf5f265d573e2d385d0aa07239425393451ebe11c40ca9503225d57361be817f032d572e737901cab93486cac750359da222ec4629034ab8f1e6c4c3879cab8b4d147329346ab873d7c712531f80ae4c7aae0c8e508de129c9a255bf9d523af493255bda57a3fc29dcd4cd11e9532647581b32991568e62c8c6d1fa2553467f8c552b4631a463b8c75190a09f49808f15196651a49dc55bb8f3623049cd55a399fe568aadcc17f244156de7908647256d53a689194e8ab6b31244a88c46ab6730cc1248c34ab6349949b955af84264d2aa56c20926954ee662793b918ca3ee464094acab5b2a0c2728a80a98f4bdc59a94c725f956ae5c18b9aa98f531c5cd55a9965a3fbc59555a799e233ccad2c319062e3c42ad1d54d2815568652780ad14a1567e01480a90179567663b895318e9566e818879aab3305f40248196a53f4a7cacbd1d710461e7aacad2c308463ebaac9c8bb0f3d5646619866f1869563e9c8894f2125563681891330f3d562e63b8c7504fe09d44815441a88223aaac4c21311d1561e77a9122ab0b312412b8c469bab1b5c3698dd511e5560eabb91bb267d505e47585a7282d4c5698a88f2ab0323fc98591d0aaff4bdc6588f3925fe30f46408c4f18c93d9e2608f66aafb4b0c2128faeaaf738bc7238f14aaf344ac4a080fca0f34564492933caaeb44648fe54fd8ea21d2c3a794fba33a23d2abbc2ed05fe3c42ab8c88d110a53aaab0c20b120153ce47688ff11fa53cc3a895612ae2210c47393530236042c08c88e523a24dc478095770f3a3b44a7d906f287a3afca7e900f2ae953ee47688fd11fe210c9a98119023647449b895770f2e17ec47494fb26fa20b447b54fb91da4d4c08c811b2aee1e74768810b11ca3afc859938d268a3d7c47b8803100a5394a7d819711e604f401a8f5520f25292abbc8ed26a6042c472811b0e121c4c47b8803100a53eca8a813d1db242cc7898e711ea955d685985ca9c0f381c7885573848a4cbaaaec0a11e21533e01994ceaae323fc47e884311ce23fca79875111da55c408d810b11ca4dc4aae813729f623daab8d56126a555be767876118ee33c4a05556d98ee09f463a556b8c8255a642a9376aacf293c2608a50aacb2394a849130a9cf23a4987914b074a3c42aacc4e72ab1558647f94f30ea223f447695610426253410588e911d6539c42185fb0b3a41542e891d112de223c47188e7027a00ac9a693830236042c90094db22a1539eab088ff29e623f442194e6aac7447c7198f14a9cf23fc3a8937111ce539c40188f6a9cf23b410588eb11fe25349b8934d0216239408d821311d223f447b880529ce54eca8a89812a124df2ab0c8ff29e61d4447e88ed1202210c81188eb11124742aafc03527063e041b0835f225e249c7ff552591ea1b34a92554980a64c7aa03cf3b18d6321498093df18ce3204a0354f391fa23fca799549108623dc4018f76aabb23fc40188f6aa0b54c42549504aa93552447688e502164d4aaadc55111c555668c784df1e563c4a6f5c7c92735552647e88ff108655228c9cc5318d139467288456aa971134482554991da239ca7988ff11ee200caa48f772a954ae679792b8aa9323fc401954911d223f481185fb201223ac82a888d201e553e3e4885b22bd552e47b88ed2a962394045933d11fe200caa488e911fa3fecaa78901129a4d32aa7c8e511fe200c47e88552a9e464c47587d51bd6)) (q (ReplayFast.packedGroup 6 0x4fbca03540ba54e4fbca05556fa7de4a9cab75591ab224fbca4092a71eb14b669f792d8a5d75644a4092eaa5e35644a4092f0a1975644a4090caa4a35204ac892509f975644a408fca9eaf3d5c6c752d59eae4b52982d48126093eeea408fbaa3ff52048ff5249a90249227a9d4811ea53d26a4095911e913f26ac88fc8a58b52049624f4d9e9a3f3a9ead48127a93dae9f78f6aa1ab5644a4090d49f6b5644a408fb4a1935644a4090c8a5af4fbc96b52d1a54e4b42927d591249d3ee69538fb8a4a74a9c92953b7a7de4eda7dbd3ef1f6d49569f79254a59f5204ac892cea5f35644a4092f89e6f5204ac88f36a1b35204ac890d8aca7564457a5331ab222bda7adcf5b161d49fe17b927f2ca137166e29330aca30bec17c9370ac9f39a47668f12ac9b200cacb8194ac9745749bf56498f2e46343cd87132969591e01b88e6a03f468448086390c6223a480f88eaac8b4a947885643a26a22948009082ac8340c4789889720b5409681288e8ac7f457442a90e4ac7b2394932938cac77015c8a1563991fa1c3c300885d1fc558de36888f6ac6b0154181912aac67457442a8ff09b7b36f4a675631a61e02fab17c90110aa4e3a823ce47208d4076475939312fa4e527a2cdf91c0a424ab16cf5f08ea0652aa4d1f11e26217486655f1848a19a447955ef98ee1a8c63a536f9d9e4dba923c8f31f1e4e2401b866926495826098813b1e29579e331930caaf34bb47ed93e1ab3a4f8280ac30320293ef63a18f5d911e476a990c1b1264223aa7abcf5b162a3d5a7a6d4811e9a2a7454d8f5d1f795676645959d19194fbe66993e519a94a9e47b8d312b2e34ba7adcf5b2b232bac87c8aeca90352044734fbda7aa3ef2a5fd4bf2b2223ca996d62911ee200c47f880711ea565c996960b226e0c24b0c953911fa022c95388e927de20849039578a7df4fbc2ff934ca54f44dcb1488f7100623fc184808b100e23d4acb932d2c3254e41049578a65b23dc47e932d2a76239aafacecb1e2553861cc94e0a65b58a447b87ff0fe244dc4bc88fd2a72200c47f8413265a3c5c18495970116239c7fd95f5254e579c83f88e920025822afac8f711fa022c4738ffb204258a4a9c880311fe104cafa532d92023b8c408885122f61de49c7552daa5a23aa9f7d3ef11cd58767568f12abe723ac48095f323f558a6b14961d11ee565c9a6932d248e522447e95ef2be24a9ab14d61d11ee565c89b9629115a0c2447e88e7026e3bacaa488f511c61abc3f787fd27e61d1439c962b2a7604dc0cd8dc72a92238c77588f511fa4fcc0ca8f5f0e3a104c480962d254e4c4c250937f20fe3c5c42990731e26495c2108f45203958b630388fcac574e1c4908f80ac5323dc47f880111ea016c7b888e6ab5352f4ad488eaac4f446481e561d91ee565c89b961d11ce57f49a688ff0612427c47e953b0c0a4fbe47e93ef254d58964638798ac3b587447f88fd0826240489b8309011623dcacb954911ce54ec7758ffb11ea1ac435786ad0fde1ff43a287392c4a23a42fd8f7aac4b04dc47f88fd1ff654ecb12907f27b241cc95581a72a524ad4479562591fa3feca9d88e30826240489a92a726fa46544288f131e2e10842e185c126ad588e3188660ac433c4cb0fc85326fd587604594fd226d366e05380a3261e37d46cd561b90aa4afab03c1a92c0d586647f9001060646b2b0bc98d11e9585601a82d9018d584e47f9001269158463fa87f72c1623d2b07cc33048a30d2b06c243029242e2956d2ad11d536468958d912679582e47f8303213d5826771953904125102b03c09f229558163158660ac0702ec0628dff2bb736d478854e18282528e1b094a29ecb23d4788957704ee4cea8d7c8e328b708ec9974e8fa2ca253c99d5137a26e3a3c47e95ef11ee4cb4acb9247269a08d4a9c9489254e20bc2968660abe323f4a9d88e6abc314b43cb548991fe427c296913ea65b57f447355978712201447f52478e3a23f292fd4a1033557be304934c9d1f44dc47b88e72bfa23fc2098417120223f438e8e8f12f257bc9a986090a5a1e743cb882d26fe233433055efa26e23dc47395fd11fe0e2420b8413120223f4747880711ea0c0caf788e30ffe1fc438e953924be4c4caf38f1711d23c9c923959708a623cc02d932d105a1b5c8bb92a7267608e483f8e4924ae46c4a44532d91fa1c742688796a48f23f438e88ff0712400483f9135254e412c4169592ab2f240447e880711ea57bc471854d12f21c74acb87630ed61d7c3b39247265a3d7c237808b2255497e92f9136abdf1c7404c805522561484a7295ef0f2d497e30388fc9e434df4463917ea65b238c9a0932d1e4150cea198900a65b14ac36a932c9d1f23dc47395fd11fe23f489b84170e3a104c4808eeb026e23d43f7898d0ffa1e5c3cf852d0a3614ac9a995391d1e4c4c78b925f11d221547bd9201205a4e1a92fd53912021d8cafe88ff07125524471875f248e04dc0ca8eeb11ea23f438e820924be578401b8f4b2be1497e47e871d11fe400445d904b26fe44d4900907f270e03bc0e681caabc33d7ca0695e09d1f181c47e55e191c62404a2992090ce640c4af08e6f083a106473988511d1e4e5aaf9d05b1de240c482c95f7a72639c49bd55239cde39cc85a544f91e61b34a27554192025314aa05137a26e548c11a95392bee) (q (ReplayFast.packedGroup 6 0x54e4a9e93d9297e238c09f910900564aac0e554bfa26a17142df85c7108e212442188ff02365c74473934d26a61724a9c953d27b2082447b94bf11ea5cbcb9587191ff623cc0e2962aae57210c47f841311ee239c42385bf0b8a4c4c09b972b2bfe0e14a1c572f841254e4209811b039a07440ad9459262604dcb96c8eb1202072c04588e50a4625dc28c8e5f2a760e149bf819510a64994a9954598e3243a44798035017952fe10488eb0826240420b88e70da204dca8d81cd0396022c472897708e252fc9b995090f3d546e4738f812c564e1c47992010e32546a9ecc8f711ce046c29088e5026e022caef93d911ea07347c0962b0056516272fc8eb120257fc82c8895112e4e7c78b936b1cbe39bc20d8f1320624c24429938eae57104c480962b270e23cc900965926fe22e4922553d8826240447b88e711d221549bb81372a7623dc7bd87190f1e23cc9cd953d2c5556be20995aeae53104c7bd8900ae4f13ec8955725ae0a2402b91c8ff2c86420c1d895feae3b5c74045852511c95c7632b811b0a4a210c47288ff2bbe5c72b90d20d11e55c7ea1488f2ae3b23d447b86d111ce54ec7ba962925295c6e3ea9294ae3350a494a5717870a23d2b8ac0c51bfe5abaacbd59711ed5c4e8cd9090a95f00ac47352259202489442a94ae9e832394857963c9bab1b446ea5503ab82540a948d29111c9494e9298f409eb73d6c59353319eb62c927a6cf4d26613d9e5278a512b423d9c4745711836a06942e6570f8ea20c2447f570d821e2394293811b11d9541624a9504aabf557c4734ef3931a3bcaa18d43111c55906b208900ab07560c47254a5a94a239aa53c639294d54a6a9488e6a807500c47e4e579cae238aa11d42311ed4a2e94588e4a20f00ac88356fbadf62392b7ad6f511c9556e045955aad735ae447e510da21a23b27decfbd11fd58d6b1a88e4ac231fe4b08523fa47e239aaa2c08b2a895c2e01a88e6aad755ac474549b8e26526a6c7d1351b1d5a86b5088fca9c30dfca70562bac56239a83cd07911c94ff687c93fca85f50bc47b503b8ab240eaabed57d11c55c26256884926195c1e9169220ae0b23ac10583b124415c0e7998f16ae030edc9a454458ffa5112b7fc52902165beaabfc80126e15b366328c672d9a3182b55c8fd1aba210c6b592c6aca70b9c179930ea20f591c01a910711e5411636790449f9b4f547e18fcd2ca623a45d695a120f64c149648fc124b23f24b558c3f166a314c7e98c69170632145cd930125fa55fcb3a4eb99d76457ab7ec8e90c565bf2993d3271d724c92b7ec59d1d89418e3b09062adf7129cb7cc47126895bde09c88e2a48356cc92088f4adeb147c24e9344ade74994a4293470e8242cab78c8f52ddf14943a68796a14f239c01a815906be429ab76c8e7026e4102b75d12f1c4e0652b74c13711cd5b9e472852126895b96476852d2dc723b4315939cadc3495468256dda2ba5b72b6fc7ed11ed5b768b488bd2dad5b6e476852d0c123f92b6cc8e728e64e0ab6bc90123423faab6ac8ed0bfa5b4e31c939cac37586c47e56d1a47e239a6ffc0bb1bfe0312b44c8e9034a5a22a2ad45511d137be05d80c51bde37fcb5750379d8a40dc9bc56cfa01a3b2c9b8555b9ed20224aad85caad9b317cada93dead970c3c48156c9996259d2b63c73f23b555a6ab488e8a4eb399493a56c5819a3d82b61c8bd20dd5b067ef967519625afe97f8fdd2b3a31eab5ec85926fd5aee09f88e69ebb23fc39f8f5cad73214c387906ead6f25242c55451a8a223a2b5ac8eb11124deab59d16924415ac6471813f00aa00bc11d8099265d5246a4888f2a92f239428f9496a08b23d43339044ad5f36c478856ad8ebe1d8c85e56ab963a2c7c5899475249d5aa688b8900ad4f1c2447e4eef9dde39f478b4ec5a6ee3b149bc56a58e2623f272ad3251caa4d6ab51c8ff0e9e476ab50d37d12fe4dfab4fc11b02160464b24569d9c7238dc7f850c791ca1494863569ba61e424405e569991ca44ac8ac830123755a5e3a7879cad2b1d3c47250c78e9e4d1296bd3b519064c046598c7f25fe32c496b8c7b25da32bc96c92d11a06341467f90c724a9463e5418a812b5a463c47556939e865a4668092531a755a3e52780a114a15a367e69652ad17042c08d9346ad134c3c8a556878492238ab42cb0716395a0e5968567165559d665992d71f6e59d2b40c49f1e2559fe4748119232d59f640188f6acf716947aa56798e121c4c7894fa391e623d411e8fa2a97f1d7c3b195b191ca54c4ad855b3ab6652fc4715677a5ae4b64b3acd031f7159ce57f952715f959c62aa855125424e0a94bc02b252d59a6b348f16acdf40c4480566d8f9a5482b35c74f0a4a1e5aa3fcb7916f651fc2d488eaacd3403c2d285d2a03b23ac42e885b24ca416480e5557aaae23f2b33c8e926f2260c9ba56658da623dab31c385213d59866818f411a02494ab2fc8e90b3a4de2b2ed03123d150a61c2942911ed596e1048234acb31b4c47b56578dae23da908c37b2421595624d88e4ac9f4d14b279172a91f41849a34e639cc6523c3cc50479b8e411a86bd0d711ca54c4a788749268959269a395c52c914dbe9b7879e9f9f00b4061519fa33e23926c7d20122a13d66016916aa9034684109939cab470fd447f52a791fe501484153efa7de4a9cad15407a54e) (ReplayFast.packedGroup 6 0x468447486491201375e6eb9362ae8b23a4987914aa0cf42bc17b82f911ea419c47f574382163f9aba0c26504be4cbab9fc2232e1a18148c4973b11d6192410e88e8a97f52fc909573d894e00ac471573bae1a088c9ce4fcd9ebe016c02b88e529ee431a79ad18911d559567af805b2caa4d127adcbad1e9a2c2c7ad8b21167e4b4c5c58ba321b64b6c7ab9227275a4bcc79a8c4127aa3f0cb468b07163a2cec8698b87173e41ec9649259187e31649d793051f82493c9dd8fd317062e6c97e92f71e7230f462a8c6f1fa23f32b9cc5ff10ba4dfab9bc02f11e55cd623a9344ae67147c3305731806a02fab87c7d52e3153064808fb1249a5302747c8f51c8639347475719ab2e5c62857d0af2e1e2392b95c133035a072ab97c74f239d52fe7999526ab2746c49099376a8735004a029442ab7f3d7cadf572d8c5623a2b33d405244157eeafd88e8ab7f42bc07893449ca33ff40ce5011a0220be49a2553daa7a23f2adbcc612b6a317a72bd2951de24772995c59311ce016ca1f4e5bab2e200cb0553c7a78e23faa8fd51f11fd4feeacb88a32c254f1e1c2951f85ea427a904c8ff2c862554b094fa3aa724d2aa9ec5c90b8e44d442188ff2a7a23b47d1852d2e1a1494472808b241223d4a8f908326920bbc18093c71ebe239c8fa9603031e072a9e3c8e50116456418082ef2e2a239cb238ffb005600d48fa88e311e625b480a93250faa23da904c8e511fe0e14b05551fa26a210ca9e88ed0a4a239404588ff2e1a17242e388e72a3e38fc1eb912b1ebe48248fac03523ea23caa8fd51f226a210ca9e88ed1f4614b429288e50116239cb868ffb11fe14bc28e85c90b8e171484f93d92e1e0c049e38f91280a4fec474930f018a538cb2394af11e6514c471901523ea199c3cf8e5b2656395c74a8904a78f1494472830111ce5c34045813703964cd4479960323ea3d7c2bf8194aa3f44d4421953d11da3e8c296970d11fe212442385c90b8e16fc2e2852511ca0be48509083070a23d4a8f88e6a44b2404474945110aa40bc82d52b7a56e23a29ffc3af07724ffa904c8e7070204dc0e593831f02475671a8dc91e29547e472808b22563d7c99e8e112a3e475447991f5210b02ec062809f210947d6b23802b23ea48228eac8e501164cf4708900111da23a4a0291d5076248928eac8e911ca022c99e88eb245248d427691d51e26421442e80c1256f131c91b522591d2400491281f7026e072a749d1b1220e3e027d1cfa311cd50ee782905aa7b3239442188ff05de4cf470890809f4754f447685250a5a5c347d1890127b223daab4c16102b255a2955d00121014f6642188ff0b8a44d4472808b1ff604dcaef81cb11ea4f6447980352dda480495553d98da23fec3ea92ab1ca700ac72952aba5564f627d1c84311fe54f447688470b92171c2df85c5226a259447b852d0a3a149429788e52e1a022c7d185930b22239c09b95df039623d47fd86d128764a9417788eb210244ac8f5959707020dec7af88e32a3637248d892132a5246d4479886d23ee3a4c8c0543b908623fc472808b226a04dc0e588f7108e17242e385c5266a23cca1d9081225647acacb8f5f11c647dc8c087d51d274dfc9cd8ef51d263c1c95b8f16a8770f8c180819500a6238ca1d96472c054cd604594e31b6a4cd27d1c84311fe239447b896511da17147c8901f1f464f1c1f1830306020bbc47a8f750da2171480f88e5108623fc2e485c7226a56dc8ae886f11ce23940458e51026e18ac0e588eb2b7e06bc4798f111bfe52bc729d1f52569394604588e9261e452c06294e3037e591ca5788f311c650ec0ca53c7908623fc8b790809f47210c47f88e5011648043ea88e711e600d490594e305ae56fc31588e9261e0bbc840912b031e4e0aadfc8e524160b5c01a808b1bfe538c47592a523764cd46da9144ab6f022c9bf871921d223ccb8580baaa7b54f4473523f91d24c3cb4d94e31b5e452ab8ec2d7012e0bf4a4f553daa7a5c72a80c77f271d4426475905924ca4e7c4c29394ae3b046cb8e934caa7b04dca9e53a3aab208249d1553da26a17142df85c7108e212442188ff2e3a54f488484131202046cacb85c92a0248fc38e88750e321e3c3c48ffb28b223cc89b80b311ca148c28c95b71f025bb49a9819b032a38d41b095391ffa3d7ca2888eb2b7e4dcaadbc8e911c623dc403897922f645fc23788152b6e4d049ab8fa3278e117472884571ca6599a91fc8e911ee54ecb945501ae3a54f408d95010a4223949969352aa0344d42e285bf0b8e211c424884311fe5c74a9e910911c6046c47b85c92a02070491f972d28b2397e9a981d11f015cb62e2884311fe4c4c89a85bf0b8e1724423884902365c7447b953d2212238ca8081c1247e105c04588e50a3225dc29184131202565c9a98f81270654e4104815b24025cb472f937f11ea50e43689592a47f105c04588e512ee104c480811b006a02cc88388f328b223d4b2c941b0faa1e7c7bd937f2c9622ec46388cd22964454903815b2e59540620b84131202046c47b8ffb039606944759353255654e499695e5006a23949bf88f312ee214cb2c92650f3e22eca8051098826240408d813f22123fec0e5813f02364d4c99688e50a4200ac91f92ab24024f667bd88e8aa7b5c7442188ff0236211c2e385bf0b8a44d4473934d26a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3b349328f1311d63c9426f8209228a0edc1dc91b11e2250247c356b591da23f43848db30e3223cc085970d2d6a0e1498f88e3032a3d7c75390e922e6593c2eb9265203e1564b1588eb120252fc7ff885502b24dd2b5ac8ed11fa1c246d9871911e63a9c085970d29f245cc80f890111fa21548af96b511ed36ce39e90b2a1d316f494554f99ebe11bc9fad3f5235d407e7669265203d438e85388fd226a4544a9d88f6a85b23dcb868ff911ea471c47688fd038e0e6c0e4942d21c60e140ca963b29f150b689a81c7214e5d34a1650e3ae1a042c38c95c111e6238c017823b235e438c7af9345093a046487497310e1236ccb2490b3215a3cb470350a791ee471c47688fd0c0e046408a810b0bf623a447385c32e1a3fe447a81c7073607241cc90a7215e1cf43a496650e3243a438488f32e624c3c47388f52c565d440a981d106f20ed4a9794d31bc14296a8990b4a14f239c9a294e51ebe23cc8538035235e540c7c0566591fa471c4768119022a042c2fd88e911ce170c2db970d1ff223d40e181c707360e6489a90af2cca23ac81096b526fa45747c3968922963fa494391b102a60ed41ee8413228a3ffc48090a522e63d7c6ea56b591ce48043ea88f3006a4e0ab32c8fd11ce44d4b32953b26f9599647681190e9242bc47e8115021623a4473970d073244d48ae88712cca0f74209822112023e248a5919502a649948b98f5f032a37566ea93239e421e62b32c74f0e9242bc4769351250e54e41098901232a499485a9001117646b43cc83792cca5d76ba888f29ff3471c4768ff92eba239c0859322aebb3fe48e388ed021607240e391c711ee5d7447688fd269a105c3a686d123821e5cb5a9386aebb23f47fd88e6aeb35c34b4fc6d10f2d5bfe1bd83b723593fe67fc88e6a03f3c4c26f88eb04160ec48a2548d8e3223ca7fccff9238e23b447e81c70732523480f85c10b8617ec47491070e9a5bfc9a288e31ebe11d48a1837b23623e0280fd48d1ff2471c0e381c9203e5a7c88e97590e9a4d12bacd1c711da44d47af847512e211c447191432b2e0f749a881192eb1477e104820b23be23a2badc8fd0e3a4542bacc8fd2c6e1e6c8a8915f2736542446394eaad3f23b447e973d094e238c08c874d2d3e3d7c23a932f228623dcb1b9597070a53948c6879b11e642cc12291a4ad3f23b43a688fd11ee1b44b4f501f91fa23dc90081c70faa23cc01a9382a91b23f40e4913511ee4c8ca4687d511e623f40e381c91ff65d32a46c8fd1ff64542991c1c70b82170c88393231f013fe60e381c9226a5ad44738ff90b82170c8838f809ff323dcb8688fd1ff645448968ff921155abe7848f0526f55ad647388fd11ee5c340e491351ff654ec9a79323a38e23f40e486070b82170c2fd910711d203140e89352ade72394b7e96f29b5323acaac9364abcf23949b995e724c9518e47490b112964452baac17b1e29497e6d89144ae9f23ac315859d24523c36786939ea7133e3c4899388a38f23f430291c7038e5d3cba688f2ae9f23f430291c7226a45443ea88f6a38f471cba781c3038e0e6c0e48399226a23dc92f88fd0c0a1c6447997552e7e5c34389870921d223a447390a728c65d44b98803503b64c3c05193831e5a48047898da90b263dd4887974311ea089c47282eb06f242cca699323235936a6302973f2e1a44bc71e837b1ebe36a40cd8fff03060614475918b0b4e5d5c8c486312d6a089c93896af29195d5e480831526c5497e38e88fcadd740ec4714de19ebe45ca8e3d1c711ed57e6afc88fc9b773b649cf51c7a38e23cc47e8605226a1c648965755a1d25d52b19c8072c51471e8e388fd0c0a071c0e488e71ff65d328e3d74f11fa070c0e383992e7e471c47988e72c6623ac9108dbb006a4e0a6ddc35f1ff958ce0e388fd0c0a5c348e388f32e9a58ac473973f2e9e0e6489a96e30c56089c3308035270648041af915f11ee3aec80c96330b2636ec6f08e3d208e5bac92b819b1ebe36a4493921f11ea011c472948d1d4e5bcaba6c8e71b1e5d32a46c8e52e1a54249a356afa15e46b2706ce0d1c065aba8e3c8fd0c0a44d447b871922595d3eba788f311fa181489a91c711ed518e7c4938722ba48048af51c791fa1c64896574f91fa1814ba7970d038e0e6489a91c728c623a4a46866128025d42a46c8e911ee164c8399750a8c74004a02866128c623da8e3d1c711fa1814ba7970d07a2071c89a83b1291a23aca02885527f223dc330931922be164c3e4925ea38f23f4302974f2e7e5c341e483d1038e24041d883ad11d65234a0293f92dc619848e3819b02f654a28e3d1c711ed523647483ad038e0e64ba8573f8c0a5cecb9f948cae9f5d3c47b575191ce46c4b15574f91fa181489a974f11e61c64896574f91fa1814ba783d1038e0724ba897550a5a5d4cbab901f0cc15d5e2c990730336239c7c093831b8e495aba9c03511cd5d4647e8605038e5d42ba6c03527055d4647e90e9123a363c9c1574f87a60f2447e86050736072489a974f11ee5d44a77930f11d25014ba6975311e65d5405c97150a4a4cf2baac0bb006a239aba9c8fd0c0a1c648965751a7fe3844ba6852526795d3e47e8605079214b4ba69401280a23a40e18399226a239c8d891b91f115d3611a939cae97037c9b24dbda9c636f405d574991fa21548375747843a) (ReplayFast.packedGroup 6 0x4bf46588b9b25fe2e0c63f8fd318d22cd46298b2d165651a4baa55abadb251fc5c98b351fae2e1c5cf907b2592496461f940b187a3ce497b93d725fa3f54ad551f9a3f2583c47154b9a972238abb2d70d29255a4e6b6954d24964954b49517191ca02248b8576391fa1c648a85761893a172abafc5a10ba1375689a884326913786a9a91d8aa5f3afc7895231aa7218ac9185665914a584aa9acf0b1e0e47ea706c8eb0b3a499485a519d82220be4829561599e2418c679572189da23aa862cfd71c0f52f459a557198b231b46378c5f2b6a314ab6fcb9f20f55a467db92551a065a42b31d66311fd582e1c2960aa9d7223c44394ea9dd30e0c7fe4f739ee623faaded5bd12015a1e3379686ad9331fc63d8fdf1fba5b227b9d07306f64d22b9ac8e50eae5cd2b6cccad2cae32aa78fc1191e3e23f43028607269a105ca794f1f9e3e5b6442188fcadb3239c78f87912db2480487656d9adb223cc36988f6adb300d408c96d9270640ac90651c5a4024d3a7c3c84726b13df642a88fcaea7457482d50ada61e02f278fc8ff082e046478f88f505ea0e149e391ad11ee42b411a9001226a5d4c3c187912a72475c413934ea15b105c47e860520e95d4e4739753215a23fc08c88fd0bf61814ad788e8aea742b447f81192ea63df447982d9054a00d47c3911f226a37d48e28f1f11e94716479841505ea0cc48e296d9241a36ac05e4f7d8da623da7c3c415215a3e1aba9d0ad082a1e446c78f87ac6e3e1a856c8fd215a210c20a81190f221e543c697531ed23df48a8943d20de17442e58f7322ba43e47748e8111e63c5cb6f88b722d255c445f888d1fd623ac185830d2476449c47196fb0aa2557c47a4f7d8bf618148cb88e8aea70464ba985fb0c0a465c4745753908604643c88f7311e60b648a892012ea65b6405d4f738da623da856d0ad05b223cc36988f6a15b23dc08c90ad1ee63df447e8e0711fe43143c887950f1a1b4c36b86d111e623d4b8e82f506624714b90961511d2084c04f81a92339585647f971d238a0464473920d2c2a38346da95352c3a44ecb029539280a4512a9ad01f2caa5332b90cf7302321b5c70388ff0da223d417a83311efa4d2c20083852359431686295af11d223dc30086d32e42239a862c5ff20ee23a2703c8f71efa3dcc85687910da61b5c36888f511ce046470388f311fa00d4b0a920d218a23a498782f1046e54d488f8d8f0c12465a862c8f30232483447e860111fa54ec86250a5a38e072a703c2e506160cc2874d597114e584a7becf7320ea3df447f90e911d223f4480878d0232381c47586311112476c8e891370b7e210485288e49c0f3dcc08c965a9efb43a44748f730232596c7be519da296031c8ae941926fd3df67b988eb20ea3df447e8f730f2218148a8919d11ea1b4447b519d920218c43c1879505ea590c8eb8661105623da7bec8fd12021e0c7be8631233a21c49c7882711ed46763ca8661106623da7becf7320e943a68748901215a1e4408c8f7d11e61b4c47b50e9a1d223cc36988f6a1d34804b764f73a15a1e0c3ca878d0232105c20a832511fe23dc47e8f7311d643a4401884326e13df67be920d11cd43a636888f50da643a44794f738da223d47b9919d11c93dce47f890111121b4c479950b1ee62104acb913710464a44aa191e8a15b022c7b487950f1a55149a28f5f11ee1b4c479901f91ce5bb409b912f2c5543a647381372abd4ac62389716a0a323947b49050ae9323f42ff9748ad6b23a498794549c8339048ba549f85ae0bfca4f4f01a6e23c048e84ff982163fea757d3451d5e593a897ce35032a387c897574daa7a1982a0cc7d511e600d4473561d8b264d32b8ec39b2e393c8662792ff18d631fa7c3d3c711e9438e318913aa95b52b447650e78e36439aa74c21329d147ae2c98660a0ab17dc82a548b8176522c05e55e38172578a7bbc8ff2cfa3ddaa63c8eb17a65a0ca6350a791ca1d34b9a51c7839223f48e388ed214e2394473810b1ff647ac47e91c711da429c47290e30c0e042c2fd88e92b5e240447388f70b6e17040e381c9226a479c9a98f872bca0f7c20b953920424cb4790939b26fa465499e88eb0f3e3bd445c9235216a57fc276961d26b147ae47e91c711da429c47290e3021617ec47495af1202239c47b85b7038e07241cc91352c5254ecaef934d26a63e1c9be88f507be0f74a9c9021273647ac0cd88b911c640eca0c50e3a14e23948e388ed0216438aaa4c2132a9223a26ddc8eb20b236ecaff50e3838e072489a88f721c644b4ba688f2a1c723f47fd88e6a14f23f40e490a721c63fec47350e391fa239c47b90e32a765a82871c8fd238e23b485390e30bf623a4ad789010b8616dc7fc88f5038e07241cc913510a65ad49588385269a105c9a9819503364acc7c3953920423d7c47590d712ee1e7cb5688bb261a19e4a0c52b191fa471c47690a721c617ec47495af120221c40e381c9226a479c7c384171e421e644bb879e9f0f17ec474860711ce596447994e3006a397ab5ac8fd238e429c87185fb11d2239c30381c70392238c0158e5f018936ce790879ea1c744d4473934f11ee54ec47e542d912a4e4a853c8e7214e5c347fc88f5238e23b447e81c3038e0e6c0e48399226a50b4871810b0e323a9c47987091b665ad47c391731ebe53e49584f8791d2)) (q (ReplayFast.packedGroup 6 0x4f6c62a92fb2f5159866b693aaa4ab3edc92a96609b9b4e846e69144af5f5e8c62a96c0af5b5e947ea94bd27ad5eae120932eaf5331bcb604fb391c63d1c7d9800d001e240ab60cf3b18d65b346428f6d2d815e9e6e38dc92441597e97697a09dfb48dc77e965ea44f4964bcc4f5b965a5284595577595065b1454056cb86225b2abc0cb1511ce2cd47e997a517364ba4ad992c925ee496479c97992f465e02a03d2fb280e3cecadb8c6b2ee95d9e47f874b26e151fe7e997a49ebb496479c97991eb9583e9828fc0a01b51d45d554b5a4265bf2a41cf392f454636b2b9316a3333ff4b834f5daf4659d2829cb931f763f0cb468f4d16425e7c5838b1d16763f64bcd8ba325aa436c97292cb11d62f54a3694bd25b64c149798fc12f2e493c9d995aaae435c845405787a7763f4cbd28b9b25fa4b8c92c97992cea5e8c79c919da5ee4bd45e993db297a49fe9eb9302a7134e2447152539e7631acb668c7f2d7e31ecbca92ed1f6e5e8468192551a023504929504fa09e49fc8ce927f2f0e414c480820b11d623fc4008975094a124c7ae954911f9414e47f880120a623ac8cc88fca0a749fc47f9787204623f293fd04f2f0e49fc17c88ed234e25d4b9d9052a4ff5e1c47691a7209e25d447f973b20a649fc42188fcaf07067409c88e6a09f413cbc151db8e721e7c76791d8af071b44bc38975093a12942498f692f0624048d091db0416084c47588e90b3a4634b8684cd099244ac8ac9237215e1e7c75f8f1309da3b4487a518d841623ac10988e90b3a46843688975094a124c8c68f950e1612f4a41518d842623a4bc4879b231a52d487a51db91da14b49ce5483a90648dabc3d78723b60be40869052af0f23f4bc388ff22d220048065241a482583aad5d2412b555b66b6c947f2ece49047ad54c7a8fe531ab66d2412d995a36bb3968ca5af5b6496b53efadb24fbaa03d2412db2501aab7d6d92add5646bb392412db25642975d47f2ece490497552f1a8fe5d9c97850cba8fe5d9c8655251aece49427e5d7671f953d26bb38f48a58b5d9c9624fc1aece3f0296fd24125bd4f7e92093de9ed75b647b550d5a8fe5d9c86a4fb5a8fe5d9c7da4f3ba4823cea864d47f2ece43229dbd6d9276d4b3ebb392cea5f35d9ca3f92f89e6f51fcbb38f36a597490496550d9aece51fc86c5303a8fe4c0a96ad2d528fe489a7e3d47f25aa3f1abd2d47f17055e8e9208c3caf435b646575331a6622cf27a6cf4d16195e7e9988b3eaf3b51fc5c3579ba8fe2e2abccd241187d5e5e9208c40af2b5b6465851b9adb232ca8dacf4d16154d2e6a094c0a3b7413cbc388fd23b6124c252849d2f0624041d888eb075a259438e84a111c625d47b4934b29063f8cb5085bb0faa239c479802f28164d4487d9213236246d2bc1c6d11ed25e0c8dc90af2e1a44aabc9cc69189e5dd66429774a6975c34296934aa3b723fc3a588ff22d220048ed5791876248a2b90ca8328da5c828adc413120154be768952e9b6f238c6db915aaf1f373c78a92572d3a4e128dcc6d12b363e543859498af0b4fc48979382af0f124cbc390af0e963e54bc28975093a3da4827912b065e0c8cad1913523725ae47f5578589265e1c7ca870b2f0a14b436893e70942238c47e96a10faa480447988e7006a5e2e09c9382af131e6c8c68ed11e255e1ebc2852d0da225d424e84a509263da4bc3904f2f125e2c17c912b064623f438e87a120623fac8dc91351086420abc6cffd11d55e2e47f8801262223f2bc4d7850da2133caf05787af0e0cbc1929052af0f1b44af0871d11f95e16476810b26a55e0e818959b099a1e7abc0cc59275e59d2790d1c72099389e8418e272359370e017932e9b8337046e19220a817238c1218143265d4a36041928caebf210c2fd975eaceb5b6462c8c5518de320c9808f6d2cea502c65895b71e415dfe8d888e6aefb506487d577ba0523c4a8bcc7ff22f15de638c937ca81350247c457778e3244b2bbacc652d815dce5349304ad835b64b60577180b6065abb7c5250cc155e69f19578aedb3d34bb3947f24825b645858b211672434c5c38b9f20f63eec7e1968d160e2c7459a8fd317062e6c97e92e324b230fc4758bd528da4bdc9828f391f8230f49278c5527ae31a49818c8527b63db497d8f3b18ca5b0664096c0aed723ac0d791f991d6032c8a256c9a0622354a594f579e9a4b54998947f24825b6459e92d317162e8c7e392dd25962c545868b211672434c5c38b9f25ce4b6c9798c4127663f2458e8b351fa62e0c5cd92e92592496461f8c5918da239cad992f71e7230f462a8c69190a3db47ab8c4f2b3a3194b6455b3a8fe56ca7b0cf53260a3ebc5418a81231e36dc7b088e49eaf3d3499892d52db24904a3f9227167a4b4c5c58ba325ba4b2c9d88b15161a2c8459c90d3170e2e7c97392db25e6310462b8c6d1fa2239c7e48b1d166a3f4c5c18b9b25d24b2492c8c3f18a631a464293012cea32c497f8c8118ca313c61e8f3925ee56ce97e93dd17564c0ca3a924f27ad563eac788f2a5ab4cc496a95b311d63d5cb418b42ab674cc4a5e92d4a6633d3458a9330a483490447995b323f223d296acb3d25a95da642385ca9f271d8c7c9509d91fe104484e4f4d9e9a5d9e563970d1589583eb6c8c6118b231b4479947f17264ed4a058c3d19063ce498092f72cea) (q (ReplayFast.packedGroup 6 0xd490680c51ff63e4c7af91db1e26364417797bf2fc63afc95bd06f0b764ada6c8c8e71f2600d405d82d711fa3fec6ff8605267a52a4bec88eb1b2223a4b7e97392d8a549cbbe4d9191ce23f47fd86051b2248041b0915127b20dec0c797509b2323f447380352dda4e0ca77818f1e664f64bf54f93a2b244ac17797d89bb7376c2c98eb09bb74a54824d2012f155ee6bf3860511f93a666d897ed11ee239c7b488fd1d321b4447a830300b65ee489584a711c604e49fa57b98da223d418196570c0a239c01a970d0216042408197b9221e238c959921d094e0e14747931d26763664473813124ae04ec78a91a72092529487988e9248638e431c94051bb64d8a74ccdb12fda3a647c984a709323642aedd5db2559364647e904f11ce00d47b4920d1bfe02ec7fd82d71b2218e431888e92f9e23aa6c8d04f1ed2239c01a80bb05ae483447e8605234e23dc48089652c0618ac47497e305de44ac6c8865327ce5f048379477031e4f626c8c8e7006a031494a91dd2402364487956039bfe23ac95692a52c05364648097e303b6028c177912b1b22013c8c583932ead3e4e4718db100a63da482788e711c604e401a80bb2e835d04bc54e99afda239c47b8db111fa1814b86810b021a0424081910f1d3223a4315940511d63e4c24c97c31cc6126401a90e70e1259e49de805b070a4acc90e95cd2b3204c409d8ffd02ee495cae44e6391d223f49f3913f1cc65f0498c906f2efa16ec8409375070252fa7c9ceb111c53a66b8688fd0c0a23dc085910f021a5fb44738db1006a3ac447184991d323e4c31887092cf223ac9de805b25665fd6ae694a49d33413c47388f72fda36c447e86052e1a042c8878eb111c612644b7810d234e00d47b4890112ca3a64be090e70e1259e4b988f2d261e0c049de805b070a4acc90e9081294a391c8b08e8f2fe7468c9b153bd91ea3e548f18ecf0f355f0e47e87192f853a66473970d006a48043e487cf2dda53bc799837b1e2e3a6447585a50ba621d489f90809d3305fc0cb80ed01be42049d086110ba53ac60299580ab730edcadc4db1afda23dc4798db111da042cb2c8417082623f448087d50e324914b50880d1192214c42a88b9118e4d4c474879f04123ac493a8f131d9a3a2485a8edf108e16d4844524790a65a826d8cdb111e65fb447b86d311fa18143ea87192d424a54bf39247092e13e498d84172f85491e47986d31ed2577c92388e300a644ac1f19140ab03239c09c802b2f1644bc7c0524791ea23cc24c8667264a4d6c2148ec31f2a5492bc5c8e700565e2abf3d70d02164e726d8cdb111e65fb447b86d311fa1f5438c96a12fce491c20895812489491e47b8653227e165c47988fd0faa5a84302964b234e413c4738f692f861e647518499092e414446688e30212040c480802b2f66014c09c896511ea4ccc8a09783248e4cbc922837b0702373c6cc86691dea3a6495e8f15264a4d6c72a936308b20c6c22d9243277a4e147198fa4afcf1b4cbf357f180a65e0a6d8c8f70b2623cc36988fd0faa4a52bf3d2950faa23f2ac0c8c912015fb6bf6810b11da560430288fcad9f0e0c1be91b0a9df239c8799383027646c2ac0d7ed021a042cb8688ff11ee239cba1939d221e5604a77803511fa5b3c400882f106223d47bf97e91d561c24afe929320fa5f9ab67c8e7006a3da49b897670a0223d4bf4976711ea016c47e96cf20125ddc473803511fe36c4475888d2fd604dcbc24db1aece23d402d9371215e239c01a95cd2f0a4cccb048137019e032c1af85d3212243cc80497670c1e23d4475805b2b1e573471d9608a9df23dcac0977711e5560647f884311f95fbeb048e50afdb23fc47e884311ee239c7b497ed100223d4bf786050bf623b447494fd2b024d4abf7c05b11fe23f4421904f1ed25ddc47980352fde016ca778dff225641e46d89576afd75fac47e57ef9ed2129c87b91aeafdb23fc47e884326e21d2c47a8501215e3da402d912aafd74a4c2e996790b4a4222bf4cf6921f225bca5c5777aeee23f2bf3d78923a15f96857874b2256016c47a53d1a7a256943b857e3a9c6027caa957e191da18e42fb939cafbf076c05f57dd876e4202bedd76d1b29591680a97bfa15e0be43cf4eb591d6506cb50915110a63ad42dd88471b765efabe7cf692f9e3c9424b9644af9f413c7b48f9309f252a495290af261e1e7c06297cf20615b1699e96c529525d3aa1bc74b286d5f66a718db12aa55f5e8e4922d0ba55ed683e97b51e253e4e7c98798a45f293c52895672d1e48babead5a71e4a5852be6cfc12f995f4eacb909eaf935f2497d57d1a6064f6abe7c4af25415f3697d97cba49e5f2693f93daaf8f5a347e18fc5153a5f16ad69304af7f3c4c82c8e65273d4bfe97f9794af7b3f04927504f9ed2127482788f50942238c02a97bd2f7e0c0c085912aaf8723f43ea86d32f834f9cb5057bf91fa1284471904f11ea01544ba8f6911fe210c47b943511e6239c09c93f4af7b23b425088e3209e23d44ba852d2f7a5ee447b57bd9ed2413c47a84a111c6015447e897511fe210c47b943511ce23cc09c93f4af773f8c41993e6af734434bd988e6aa5f4744a97879cae0f5c1c4755167911a459abdbd5372f0d5ed644391d0a6974d2c47b57b382724aca827d04f11ed5ec68e385d2af534f5c79c93032f46) (ReplayFast.packedGroup 6 0x23f2c03c0af01853d9ebb6967528263d9ac02c7d50da645faa0fc8f70da6507aa0ac4bb2829600e4749711230d600642185caafff1ce43a28f12affb3d7c7c957fba9fe3c9ca3c5315a1ce1c6498a57f98a9659eabfbd3b32f0d587e47e870f2c3d5ea64758bd31eb64bdcbd455c99c764e428fed59723f95faebf592f6afb35f6497e53bda6624b4cbcd8ba325aa436c97292cb236a4f547e1968d160e2c8c59c90d32f3a2e7c83d92c924b25e6462c93af163a2cd47e997a517364bf497b8f392f463154b3a8c6f2d824bec9ed930327ae493c7e09305149e294426184c528f55f3698297cca80f501c6ca4e63a2d20f3c80457579d9e478abd7d2fd26064bdc9ed8f3925f65eba8f2c8fd1e2659e48f24f959f823ce492797a327ae31547ca53e7ae3a23cabe7cffd1e2a0ef491050c9a6624b4cbcd91b527aa3f0cb468b0716462ce4869979d174a29a48ff8fc1249e2c7c59a8fd32f4a2e8497392db25e65e5c9eb9303173a4ba496492592f3259d4bd18f3925ee4bf486495a117555f2e7e097caacef23fcbf29370a7a74f4c3254fdfa6023f7cace8c7e9f6b46e49758fb518ce3204b5f95792f2a5e84b3b545b805a516ab7ec74b2d3d581eb0388e89bb723dc47e86d30faa4c8aba0d353039a58aa74cc8f711fa00d4a0c8f1b91e63a1e3698db2ac2f554c4794eb5911222da94bc1cd11d14ade3a586d12bc15e0657f94bf15f9507e3e5903cadb33f0cb4655d391fa1f34ae9532981724ce29add35b12d24ca2862d5372ce95ee6ad38f292c295d9e47f88012ecd5fd676a8f129bbb0904ad29362a6573994733939eab1f439c38c958e9f2b5f44b6057c1a00250caa73c8eb043645148fc80cf29cd580e9529552afdb259483f544da89a238a6d8c5ff2dc5513601a964728325134479560fac1e493a6c8cd911b62565cbf688f711ce3da447e96032e1a042c0868109020623b46f78605234e164c417883126de238c4b784a709325f0cbe088f321ce00d47ca830300b64acc90e932b266604ec6cc8ddd120218e431888e92fea23aa6eec8fd12ca42042e9915f22ba177446894ab11d2411c0b2918b26c63774ac74f9591ee5fb46d88d912c063da4827970d11fa042c6f78831021a20bcacb88ed0c0a4dbc47184992f82439c47397c311e65cc401a96791e5a1c2463084af2c2a129c54e896f104a34e46a08593168633fc6058d5d1fc229a458a88f5191620043f787fd1f2a504c6b597890f36566c769890124562a0c4b292c71b2a5ee45c990c511d22eb4ad09475261e414c180942b210256a42e9915f0c2216945e98f172db23bec62450c597262c5454193d51f865a347a68b212f3e4b4cbcd8fc7234e23f4302862b2ce648a45ea8b07297a2c7459c90c5166a5e747e98ba52f4a4b745d092cb25ce4b6c9799797283e5e048408fc106024c14aed80af14a15ee62c991c7026e41fc0769784afd74bf49eccb352fb351fc5cd536f80a645026f7c8ed0c0a3f92be8d7d125f5580e6c88db12b2e5fb447b88e71ed2580c471802b00a604e49978def082654e47c089012f16067c9a986311c4638d4bc64def91c604e47b4904f0056014c99788fd2b2e23b430291411fca13e4895915905de37bab01d7ed1b2236c4acb88f711ce3da425395df11ea20043f7898d2c0654e49b79352ac0723b46d888f71ed25fb425395df11ea26343f788011b22565c473936f894e25bc8278f6926de580c1e693ff2fb24cf29b7c8fd1ed23fec47a84af093223cc3ea86672d424ad4992935b017610a4761936f1e25580e8d388fd0c0a00d405d82d72c0618ac47497e31e5a0bbc9ec907f238e5faaa8bc8ed0c0a3e426c8cd9102165f9c476860511f93646bf68db111ee413c4738f6911fa36444768417082624049a98ffb2a2e577c47a8807131a3ac44718499095e40c43cf8f9510a65ee4b5094190189364647e97ed1b62565c47b904f11ce3da43028d9111e61f5495b88e30056014c8a08f910cc2104c8a184f9252e37fc48090e72d323ad295bc8fd11ee364447987d52fda36c482788e71ed2129c24c84af2bbe23d44c686671ff64c949ad96a1256a10a476180bb1e264dbe47a8f9506564dba6c8d7ed1b6223dc4738f691b22129c95b95df2c2d3646acb88e300a604e49fa88f5100e450a95bd04f11ce00d447e97ed1b6223dc7b4896f094e126425795df11ea40ec90680bb21ce4adc209890120621e7cbdf8f950e72364295bcf69209e3e4c7af80350176439c06288fd0c0a565c7c8939d0b2e1644417851d2d4245442dd93d92fc65f64aa988e9256e4cf4050885b1e265efc9bc94451d9e3b4c3ae855d1d0e3a1478d522f949e2944057922ea83f23f42e9915f0b3e507a6d8d7ed11ee36c474c88ed0216105c20997412a724d4aba0d7411201545e28084f92036545aba0d04f1ed2239c01a88ed021602ec87380c526a65ee4ba084a71bb6577c89e574191ce238c02981392e81376e8278f69006a02ec87384a7093212bc7c995df1e263d7c8edd1db11e95ee647e88e71ed2214cb5095e511d217ec95b4e999b625fb447b8f691d325ee46ed86d111ea0c0c02d83852bbe499ca7b4ddbafda3da46d888f71d325ee447e8ddb11c625bc2538499095e577c47a903b2df95b1642a905aa56f23a447e885d256d5bf67b495df11ea413c47388fd0c0a)))) (q (q (ReplayFast.packedGroup 6 0x60fcb6d88f51be24f9416986d12cd652a2956d02304695b6e47e884329fa1814b6d984ca0f323f442194fd116e1814b35912b242a47b42cf8f0b211160fe02d983eaee30fa447e86051086223444790512cf25dc447b5051a0a2573abb8c8fd0c0a210c84485a50ba2174c90a896f24da59aab6dc8fd2db614b4bad871d10661e5ac26c0350175612e01a80bab09323f4c2494fb11ed612647e860530924f947738843287a41bc7bf8df129fa565cc1d88f307d63c048e88f1722d2612c47588f7100220b4c2688f50f3e59ac8119771117641e46fc81f3255961363028801105e23d484d82ed20f2032c848584b91fa60dc42194fd07d63c04acb86050b4a174c94e88e300a6450ac1fd83f2255612647e86053076210c47b9847b08a51cc7f9584591e600d405d54fb8c0a210c7f9880121ee53eac1dd83b2699610e2ce85d0b08342bc1f59370b07f43dc0ca583990ba16847894e739ce660e2c1ecf07253960ee47e88430c0a5ddc47b58399d863c4ac1bc8fd238e071c42194fd26e23fcc47b5835a1fe4d82c19cfbb260a3f145838b1d166a51fc5cd92fd25ee520c6278c6518f64f8ca0993df1e264becaca927eafef6094bfb58319b2a4b1c9155333808e06746cc93329fc345749bf53efa7de3f829a5d34b1fc15306a608fe0a45748ac7f04fb19f623f82930ce7324c149fe9ed92c524fd4f2e9e588669ecf23dc78b91191bd5496609b88e6a5e72ce4bcf4f39960e3d32bd2c2ef075e420a7b5d3e31ed5418e9f29062a2df45bc47b4fd386f60edc1fc4e5b9cb6201c47a4db9a256456417783011b715a3635386ab0f2d551e4469436a8b7516c47a568f949e2944b479546af3b223445b4e0991da14949ce4e039c063824b6b4fcf9f9e23cabcdcf0723c55e667f286612a723f6abcbc7191bb55e5690097a3a8324e0a969c37b24ad42fe17790bead9b0eb41d796b4a89b00aca264e3da0e638f47f84f3b9e765b327ecc52d0c124e72bdbd7bd2f6d3ee647a8e8f06fa065a9f7c90127de4d2a968c69d23c53f6e08582349b37033c6cd56c3ad863e427b5cfdd1ed6340c96c93e1acbe4f847ed5063acae0ca43cb55a5ab4a3c9483153b7841608d2802d0af0e96401447a545ba8b6238ab70d6e1276e4b427b5cf6b1f715e869db8fb89fb73f6cbd0579faf3e3f62998d33125a5493ebcf92d29e9b3d345914fc99e9a2c828dad1b516413f067e08fc8a58b4b1492750d5a1aa5e8a977d2ef2f453f767ee97949e7f3cfcbcb4f3d9e7a5e627eccfd92f354b4e969979a9faf3f5cbce50d3a1a65e727e2cfc52d1959deb3b88e4ae4744d4b9157e58e9e5f92af2d5e511cd539ea7388e8b02f605c47357cfaf9e23aabc2c5932f09552630395489de73bcc47b54598e3a516291cd70d2471432e86588f6b05b60b447653158e3a4c52c02d80511ed36c66d888ecafe3164cbf857838b265e0ab72c5f92dc95d362e2974ca0a3125c8285739ae7223f2b7fd6ff11fd56bead788eca1df43e48774db7ae1a14ca832d13520c936b66d68db6a93f0234a4f573ba34e5cea904d1352411577eaef88e4a93712bca4d5233a15e48ca7ced1351f394fee89a93fa9f872f54475946d27aa3f0cb468b07163a2cd47e997a517364bf497b8f392f4646d4590979f16723f64bcd8ba321b64b6c979979721a65e745cf907b25924964bcc8c5918da4b549d692cb27663d9a865c7cf0ffa4a52abfc8ff0eae55fa7abcb2d030a2caa7dacc592f515ed647f87132f693f7e5ea933125a65e6c5d188eb28da4f547e1968d1e9a2c1c5918b3921a65e745cf92e725b64bccbcb8b1d166a3f4cbd28b9b25d24b2492c979918b231b497e92f71e725e8c62a8c69190a3f7c96a92dd25964ecc7e8976d1f6a5654b0a579391e63184ac29792afb72c5447397fb2f025f6aa3ed41328f956ce58a91b516425e7c969979b17462c1c58e8b3b21a65e745cf92e7166a3f4cbd28b9b25d24b84979979711ce4c147e095b325c64964bcc8c5918da4b5497292cb27664bdc7ab8f392b0a5e8c7888c552d823cb4865582faea238647ff582d8a3e4e72c15c8fd0e3260aaab8cc6d2ae23182b48d69126f960ae47b88fd0da61f549228799118e4df2b00c8f500b63a3cb004fd59faa5e92a10d0312841601ec039378aabb601caae5829a06250eac03c2d3300d609e9de8d94a37303449b4543b92022154a1d962ea1974bec789959521955b1e44396c6a56f1c7495b5301a60246e2c12d2f32f2d608ebde9786a8fb5054a3e5753a0625d4ab48c8c727355656aca88e2ae3723dc369971aaaf355b4b3a4f4f8bfa3d3ab5fd6bf2af25a42c10ccf119e61dbc3b48904a49320cc9bf57d9966a5f64bd44f4f8c7219828ffd1ff1e9e4922c0ec901112a6072c0fc8971e2549b693688e2b03b24043209204a3e717ec8f9581baa6e4c3ac0cc8e300aa4fd2a90c8fd0f925482b12c8f711fa1f549bf84170826240447b88fd2cb25894c025817a70658ac1b094beb02b603c01a97e300fe5a6aacec08d261d3db674691809fa33f447b6959d1905431647a8c8d2189604e3b386c90f31466e01a80892336580ac08d7e311e5603e6f28de7011a554a890d12111c56036ab38f13149e131c528580bacf241ba976cf3b2d9a31ac6408c7b2d7e4bb4b48d7952f425a42c04c8ed0a5a180c887566dacda) (q (ReplayFast.packedGroup 6 0x48049c15167aae644a46c885cb0ba23a04473977711e623f48b388eb0a4a14b4a7e984507ce5ff4aef92a529f623d4bf186d11f5623a2c22d4fd11ce55ccbbb852d1e0242249f29844a2cf44a46c8852d2ae6239c47e977711e600d48b388e3224a60642e885cb0b4e167487c88e9302a4e0c79692012cf243b2c0cc8fd011660647fd979d2111459e473852d2ae65ddc479803522523644292805302720224bfe976722ce23d48d7912521124f94c2557fd87ce44aabcec7ed2f3944a6b5992acaae7210c47e519b811a0bfc8954ddd8b3e153c2ea4ee980b6573477456fda7ca0cacb7e519991d604ec8cc93109dd358247744e3791e6240471d8e371bba424aac1d583237601fc8ac54378b2218b47c85819811653f2988d0f9026e17529fad0f9026e3e82a10c9010b4a169ca105837b06e23f2c1ad8352735551e1d883f8a1ab3cf486a9674aba331fc68192ff1f6d44be0b2912eb0234a94c08540fa81e23f283cc6cf24893b5647a873f1daa22da774c05b033a3ba40ca50058b96175c04581372642072ab59c8fd10861814b5990f90a96154447388e3200a5ddc47990792ba24224aa388f500aa556c9fa5079ad66154447188e711fa210c302977711e600bc802854b21f2164c7f398092ab641e405d5005ad66154447188e70a9643e447e860510865ddc479802f200a4c44c0c88f5286e1b443a595d12112466cab99128aba34f9438e9276a337154402988e2a62323f4302955aa00b5acc2a888e311ce23f442186052eee23cc01788eb21f2200c2c98def1fce602484d9005262222dcaad919b303223a447a86d12a9e403c785912923b20914ae8554faa9e23f2b59c8fd0c0a164cba1880311fa210cb5997fd2fca1814bbb88f30b265ac4c2a90af20ce464498888b711ea0c04177888d256e5c2c938858b1ebe5c548ac52718ac6185c84485d327ca49c2c2ad6b111fa210cbf2985522555ac6bfe88fd0c0a210c40185932ede5ac4b3b858ab0ab200c47e96b32ffa210cbf298550c0a164c7af805b0326162c47a94fd20d250dcc1d86172f61615642194fd1d6a456c98857e591fa1814aad57fd91fa18142c997432ffa5acc47e88eb2046210c302977711e6200c2c997e5116e45a4c2a85252d625adc9e293a109ee033c99a56b191fa210c302977711e613fc23784750b9623d4b5888e6a66b181442196b70a1e5c1c910904f0ba64cd4473585591fa210c40188eb2ffa5f9445b916926225acc81186052eee23ccc2a985722565a64833830311ea4adcb858dfeb0af22dc8b49856affb23f430288432ab559de30586130bae140445b56b391fa181442188030b2637bca8b8fe72d6659dcbbb980911e65c2caad80bb27ca3dfca1e87cf20b2239ca7e858b2ffa4c42b3bc4fb09f2162c30585d6ad67164c47e9517234e18147f38def1086200c47596b32eee6024479955b2fca59dc45b916930aa5b0cb8598472d32615ec2b90e6b08f37e4c23585781ce06349d050e7916e45a4895818d03265c1c910983b0386174ab61c8fd2a2e37bcb6188c321ce1e3c41f9419017561566c883e70bae44ac0c69706ad6723ac27c96b3245a175ab59c4fb09fa5adcb5988b6a78b23acb5b850f01a24e827d0c5f724d546468578303232139e673c88eb245a176c736864b1f424f14326585385d24cfe067933ea0f323f4421915311e6439caad90893032551c47a5223a44623a2813d02711d14b068978f80afeb43e49c15711a1f25c42782c5250f415b6e94e8f170b5617329add35b11e560f6369966a9def3bdcc1e52ada55a4d32c28d22d11d54ab647b88fd0c0a4ab47b488430116172c04488e311ce6144b6d88f3006a156487c965124024e0ab28c8fd0c0a3dfc389884322be3aecb2892b311ea1d2c36888b723c63c14bfa565191fa1814421915f1efe3aec9b890090f0e3c1483e56db91fa1814bbb5851a55a23dc47e86051ed2210c04585cb21f23fca956d34d255a6144b6d88e6b06f51dc7bf56db91fa1814421947330814ab695688f29e0b457c9cd8f051dea4a74b6d8f16b0774dc4c1d88b69be3183c475583f9e16478ac28d85121ce60fc473803501753b5676a91e2b0a361446f8983f306e239cb2888f729fa23f4302884311ce4b0401a8f7f240222dc80083f9070a0deca7788e911ea1b449069078a583210ca7e9370aca323f442198511be260fc857965126e20c0c1f682ef2fc623a447b88fd0c0a210c837885d11ea22dc3688fab0f3e065476890f902724b02c28d83f30a2439c90588e6b0a360fc47e86051efe4804b764df19be2239ac27c21b1201611e70180c2adb716ac2eb4df19be223f4a7d88f69be337c4b6d983f11ee00d447e8605108620043f688f505da5fa4bf188e90b3e611c87390889be304dc7f988f6adb723f442186052eee23dac1fc8f3255b23f442186052eee23da960d2c111c560ee80083f8b06f4d3447388fd0c0a60dc82790ef3076610447957719b1e4e0ac20c8fd0c0a210cbad803524024e0ac1bc8e7307623cc90698369f57014c4718f5f11ea23f43028843116e47b498b8ed51e1619d433992173072167c7d58f84b09316746d885d109f24852c1bd83711cd5fa62e897e90ba560dec1b88f6b01723f42d09839301560dec1b88fd307623cc4219849308253f49b888b72ee223ac1f48605255a) (ReplayFast.packedGroup 6 0x4f6281fc8e509b640fa950d2a11f013d768da8fbb2db22c1c58e8b3b2f3e2e8c86d8fd7173e41ec970982528fe2e6c97e92e32d863d7278ec031022e01441518f1cb0df239c013815721e561b60499338b0d731ac63495b7189d60c66a0934b2ff6234cc1852d99e764b62b8bd0af2d2a1d34b8b91acb0d3520c62a92ecaeab23ac472948724ca3d7c9cf8199030a5d52c33c74930c93d4e02b9140a2672f545a188eb297a2a6c7dd96d91f922ce48698b9f20f64b249138b07163a2cd4a3f8b9b25fa4bdca418c552a9a4cc45d190db25b660947e393ad259631649d7957119fe23948c796c12b8e473cbe4875f22665ef4aca8f52b0cb1c448e7543f9ebe565c2be943eaa3b469c04b928d27fe5472b35d6b32cd62392c31cf5f032d618685790011152420abaec37b2e1e5d729d1d3a311d5612e30288fcaa4723aca919273309561763cc876311d6445c859985cb0974994c255695ad665a52c2fd6f72c595b3610996ccb0bb548c93984dd3095616e7b4849d2109531e47595ad2d06531ab7bc4712ded616623a9316a4a715447aa4f9591ca3c4c39e963cac1f4f54b6c8fc91672434c5838b1d166a51fc5d0907b25d22eac5ce93032b42583aa63cbd327aa5b647e492f31672434c5d28b07163a2cd4a3f8ba125ce4b6cc128fc725ba4b2c5cd92e92592489c62c93af2ae223a45d695a1298e4c147ca556faae231546348c8526023c4cb0a94132ade494a733ce671ce24dca873d3db25ea520abe4c8eb17aa52f4be457ed91fe5fb484f56e18da25bbac16c63130595726ae49384af9b0e1489e96f0ad03123cb40548fa91e2392adcd5b911d5463e7dd96d91f922ce48698b9f20f64b249138b07163a2cd4a3f8b9b25fa4bdca418c5526622e8c86d92db304a4b5496e92cb18b24ebcab88fd12f265b048c797cca91f4994a4752d9a5fe4f8cb2f92d92a9a5b82c23c8e526e6555493256c3a5ee46745ea97c52f79615e7fe920eadf323943ab96f8ab97572c8b9533591ea1d5c9a253c59db24d1aa8ed51d11d55ade75e964eaf63554447a5047a362411c7258ff0b077520c862549591ca11c4a4a5673ace623a4a3a88e6a0d311bc24d9172a22723cc889935aacef23fcb59957f11c955c662c9570acab015c471851f2ca9411682288f4ae2b23f438e943ca4e323cc369935aa56f586c480527d90da4deca30927d27355fde96597f6a32343e46c79382a00b41f4802506791fa18149ce5855a34e18e431894c911d147568ea914aade30e14b7858378bee60dab58c6030a5a4e72bf2c67926195e76bce88e6b097169c9b4579da36258247c052b58e321f5436992b4b03324d4b984fab9e66403aa7dc42126ad61164909844affb153c892953d2cf552a608682d505a252a2acec0bb2b3a02f2c22d4a52ea15026a049126adfb460c0fc8196a9fb29a49de57279ebe5c9aa54d1272951459e238874d262d44a60738196af2b44d48e385d0af234004818902f2f222402714c8e7270643cc71491b0af1f0be48578303227a1e6abbdc9010b3e168488c977aa00f238c09c9384aecf58247ff55779f4216746f8d53d0bad41f689a91c70b955eeea2f9118b06f44d48e39842af5721bc91b53eb82fa06726f1cde311c6014c01793eb2f55370e47180531b854a4e8659422afd3471c2e8560fac1e4f5aae8cc532f4231a4ae858418bba457ab59d6b311ed51ce2d591e4ace359c4473519b80b6466ab28d0f9026e172aa58d4b11e255a9e7b4808b0b95512ea258e529dab168424c85d4abfb484c7979526a55b4884b8381bf0ba555ce8b4940523a1560ea3d90529cdb39b42ea50cfa3fe5f2a93fd1b5249e2e8c86d92db304a4b5497292cb1672434c5cf907b2592489c62c93af27aa47fc7e28b07163a2cd4a3f8b9b25fa4bdca418c552cea31bcb60941325f6603493f57cba6622e8c86d92db1f922ce48698b9f20f64b2479f92d5275a4b7c9138c59275e3f0458e8b3528fe2e6c97e92f729063154b3a8c6f2d8257bc97d96732f9552cea5990cead675acc30288fca83f2044a0f519ba336560ab59d6b32ae64ab447e977711e6239c09b95fd006a5bb475892c12402238c02d90ed11ea3b5438996a720763c4c24c9650a55b4ab4b8695732d6623f4bbb88f311ce51cc0869743126a5f9c01a98412fd243e409c92930ba6238c257983711d25294bdd93e50e1259e4b98907d013e02ac6f8880111ea016cabb8fb89be33b5445b805b2b9a37c2bddd7bb21d960de2ee980b1f0a1cec41788332f1222dabf4d6b32ae64ab4473977711e600d4c20974311fa3fccbf48e67306e5e14758967900b63b5447157e9a55a5accab9970d11ce5ddc47980351fe661046c897e7126a5d0c086973b0ba65fa44b788f511c61b443a5976700a6401cbc188b70f360f641c093891c862314bc75841aae65ddc47985cb21f23fcc47380352d664e0c758920111c61564b285473aae6239cbbb88f328e6610276ac8f50da23b52956c8fd255a239c09b808b1ff65e5487652adaae65ddc47996b3255a364489485cb21f2239c01a8ff322ce022447185592ca24804bfa51679fe65acc956916729fa4dc495988f52dfa61328b3d84111cd4b069609382a25323f4473912901163feca9d90eca25355ccbbb88f311ce00d4b5991291b22172c87c91670112238c2ac8ff32ca2))) (q (ReplayFast.packedGroup 6 0x61fe42188fca53f24043b1929ea9db23dc89a94ed129a240447e885511ce0884a9c987f2c5e3d242fd915f26325df481691189d1f23d47268e8f1b264cdc14e82a112053d2647e81d903aa5164bbe9556b0ff44d448088fd11ce54e4c3f92051e9248043e794192efa4e0c0ea8e2d297e23f42fd91f30e2640d27a4d13511fa17ec94c587f92021d7c40688fd10aa44d4a9c88e70bf647cc8af93192cf25164bbe952703b25312a76c8e9041223ac5d69135129a240411282212a722394a76841707c20f741ef8d5d11ee35046b594c130fe3d247da987916854a463c79290b0f330345e9987911d65a0c54d88e52b5a4f54b6c8a692b424c147e08f4d25e62e8c86d92db304a2ce496a93ad2596239c58a94752f8a5ef47eb93d7173e3f5483d8b9b25924bf491392f718b2520c9d791c71e3561f6384987c9e37239c47288eb19fe23f4aa68f1b2a124f947fd945926464a8c0598e5f218a5bdc9b94f1b91ce23ac47b8cff11fa553489a95211d323c6c79995790da25ebc3cf8f170ec65fe42d28dbb216555e647a8c8d2af13c6e47388f7226a53bc9008e21308a3c6a7a4c8fd1202239438e85210f2e406cc1594e52cae1b44b4088f311ea4d147af9175047a4c34b1e4fb5b0fe089460688e90412239489a94ed129a23f411095391f6a3d2458a890111ee61e41f08d6b1aba3504a60841707ba37dcbd488e6af5f5ebc47b57a997a62eb454d88e511d656b49ea96d914d223a4ad093051f823d349278ba321b64b6cc1292d5275a4b2c58e8b3b21a62e7c83d92c9244e31649d7913511ee548467f88fd2a9a51d4bde93bb28fe2e6c97e97a90f9e465478994c72f5f1b44bd7879ea98f239454d8a6911d251d4a6388f52c76238c33c97089bef61e454d88e511d629a447495a1120244d447b952107c235ac6ae8d412982105c67f954d17a62eb47508e9d1e5a1d7cb20879f22ba596447988e728ea00d4bf18df7261e463cb4d8f571eb636bc79794569e9323a4b3c8f2d11ce4c8e7fd94591bee4c3a7dac225181a23a410488e5226a53b4c3c987f129a23dc1f08d6b1aba3504a60841719fe23f4480954d04423ed4991871911e623a4ad08a6917a62eb46068a9b11ca239c58a8ffb28b200d46fb8e5f231e3d5ca52532397a62eb4c3c8a9b11ca23acad693d52db229a447495a1260a3f047a697bd163e2cec8698b9f20f64b2491388f7082e33fcaa691352a424c8c368879f2fb25ebe47b88fd0f9e1ff4b48532397a62eb4c3c8a9b11ca23acad693d52db229a447495a1260a3f047a6924f1746436c96d982525aa4eb496597bd163e2cec8698b9f20f64b249138c59275e55c420b8cff07ba553447a88e7162a531c9dd963b28fe56545cd93232f5d3ed6a3a88e6b0ff089460688e904122f4c5d688e5226a53b4c3c92d5275a4b2c4a688f707c235ac6ae8d412982105c67f88fd07be0f74480954d153623acad693d52db2083c10882212a721d2439e874d12ee23d4646982b1e2661fc7928b431f6a4f9438c871d11e6318453495a1260a3f047a6924f1746436c96d982527663d245898b1d1676434c5cf907b1b7a5e1cbde8fcb15fa56540e8914c9b7b31dc63a953704ea09fc6de94cf1bee5a6a7a4c71918c24b549d692cb16864f54b6c871d14d256849828fc11e9a493c5d190db25b660949d988f31e4a23d4a3a8ffb2c7600d4bde8df72b2a5a6c58f8b3b1e92434ca3f8b9f173641ec97e92c925ee489cc1d4fb5929a54e41108225181a23a45d68209041e239489a94ed082e0f741ef88f707c235ac6ae8d41298225dcc15987f16861cf43a48f1311d61d3447a8bd330f24b549d692cb19fe23f4480954d153656b49ea96d92a423ed48a8981b2b2a47fc7e08f4d249e2e8c86d92db304a239c58a9475163a5ef459d93bb21a651fc5cf8b9b20f64bf496492f7244e520c62c957118aa4ebcb6092fb27b64c0c303932394d2568492857d997a623ac7ad93311746436c96d982525aa4eb49658c59275e239c58a9475163a5ef4bec581bac76239a7dacb4317a64b549d692cb27aa5b6447587cf0faa3d6c4738b1518c24cc4a3a963b236a2e8c58395951672436c58e91ff21a64b6c59a97bd173e6094a3f907b27662e6c96492fd244e3ed2c15c8fd12023a8c3848763232a214c88b8827271d61fe4728977226a2404c3f982b18c223cc475873d0e9223dc67f88fd30f24994c0d9521264654b482c942ca64744d447b952111ca1cf43a48f1324ca1d3447a897711fa3b743e793232cae62041cd928f21ae45cc4718f69091e499c8e6804d24b6538ac40d0b3201e169c7aa581b91d65a0c472874d191a23d45e992d5275a4b2c480954d153656b49ea96d90e3a29a4ad093051f823d3459c92f31746436c96d98252766239c58a94751ff661f4a2c8b1d2f7a37dcc0d95aab0ff1cf43a488f711fa24043f887ff12f261fca968ee32a421e1c8bd587f91fa24043848763232a214c410938ea9db23fc3a794ecb0fb2394a8493151ff6238c7b4846f21ae25dc9b9587b8826468498d5879a38e2e4ac3bc8ed129a042c9a95875a4025064ac7587395065344540555182a65b3c8d89175266e09ccaa855558e2a5552889d043222561c61238093265d552e228954aaf8b3eecb6c8b07163a2cd49dd94bd2f7a5f1447553d9a5924b8c5e992fd297a) (q (ReplayFast.packedGroup 6 0x44de47b913711fe56ec47e513791ee44dc36988f324ee23f289ec303227944de47488f7226e620c36888f5060623f4aab8843226a598a71bce351c6d3a7e24b8e9eaaef61e4abb5779aef223f2862d0c511f960b6c1688eca83f507c47b56c7ad8e23fa92ad6b524a93f667ec88ecac0b621cb0257219d3a5c82747c8ed2f5214b47f255b391fe1d3c9b856358a4a2394044970d2c6a5acc47f4fa991fe40047d44f9991d616a47cc4f9b91c623cc3378f9ab07760ecad94f5daf8a3d72c2ed01b30b938de71c8e36ad9b5b344744f939f262392b79d8792de55226b599488a4bf014c92f4e439c863a3a74fce9f2a456116c2288e6b01725ecc0556db89325b6abebd8792fad60c6c1888f6a95352a44725333a66623926dccdb911c95b2646796c8a67f4cfc47256d3ada623b26ddcdbb11f961c6c3888e2b05b5ea4c164de39bca378a8cdd19b11c9610ec3c9842b0a7614c4725299a53223f283cd07911ed50dea1b88ecaf4b5e9447f50bfa17e23fa8f9d1f311f95816b5a9604ae675ea4b9951ebb0f247aa833d06711d95c9eb869726accb44d4b3258898c0a23f27bfd8791efd431eb5990c6af8f3eecbe357219d425c82c43c5ff11f949de87c93e50da223d438e927725653be677c8eeeb10744dc47588e911ee620c411882b310a104c47e89010bf648d494c8fed101a3bbac42c8ff2b7623f2c41d13711d623a447b94e311fe56ec47e54e3882623f448085fb0c823dec3be962ea46b23a42ce95bb2ad6456c47f508f91da61e48474ff3ab761f2447f8f1708266072820d201208144de90090f911ee23f4a0c9382ab0f3be4ac357b5914e5862b67d52b11cd4ca658a8fc8a67f0bbc99f571182324a8abb2c8ed30f214948874dcb91ce58ac9c18dcb24ad4a3e3a794dca2af612c89691512dd223ca948d0f9270556eeb59884330ee042c9a654dd91ca042c472884330ee5acc9a6529fb0ee4a7c47296b302164d3294fd8772afe23d43a794cd26e23dc47b184a71f7d59ae9328e88a38723ac26e85af23864e52731c029014e02f2b74d2012dd961dec3b88e51fea104c20a874f26e25ba47319151105a1e5cb35852129e5398e303987929e55e8e90097a2add33fd438e841330ee23943a793712afe23d4a79984b1f9a593487b88e6aef31f54bbc4ff5b0ee23943a78ff52dd2398c94f88eb20462404c3b88e5116e4dc444383e507ce105ca6e984b1efe149494c977729b61c4c38495bb11d223cca699290a9bb23ac81194dd2e1a4d4aa6ec8eb204622dca6e871911e6221c472870921661c4c8ab888711ca42cc475902311ca4d4cb8695bb268a4e347af928f27fa53440ca8f55037e4512a6ed15126fa5374b8693529feb61dc47289012dd24a7c475902324023fd4c3c85fb10f223a4a0c97650e9e4dc4a7793832e2256e2bb2c4ad092e1d3cbb2549185b25242bb2d371082e5d949a94ff58f921f3cc3b88e512025ba47fa8f170faa23cc9009329094e5e2c47153418b963a042e8532991ce43dc900932927064e1c01788e3253a4d042eb84711e92167c47496cf11e93fd6442874f116d4d06471854f0bae3a349a056e9a53e23acc3b88e52b2e200c40087ed11ea5ba4473963b11c63fd4b2897b51e921f24b49929d0bae3a3499493409feb239c401880111ea408cc3c85fb26a623a4b8689450e9e3efca7295cd2c9a496e92d88f2af6b4a7c47588032b2e239c40088f52c76238cb7487ed2046240494c9151281e457cb49929d22ba3aec2eb85ab0b96454447a97b52ec659e44798f2d2e3a5a22b74c803100223d4acb987711ca129c471963b11cd4a7e48088e730ee2394444928511ea1d3ca8588b707ca0f9c20b88032c76238c94f84a72dd261e42fd935311d25c349a294e51f7e4cdc4798fb924b700d4a5256e9a81e4494b49529f916e1fec3f6880323a2105cc3b88e5250a23d4a9c9023253e50cc74494610b4a49949bd84ad0ad259ecb74920eb0ef3644c3b890124b654e4110902311d622247fa88b7226e1fb43fd8ff3286643e4b3d4ff5920223ac44487470e763fd491a94f4b0ef5accc3b525bad66042c9a951cdae1a4f9426980baa4cf442c1fc5721ae4261cc472583b9f765b647e2983b1539413e24e904eb1032394b73c74f2dcd57d668193aaa01340249b88ea72be95d86bb085cb209f413c47256938fda5a4a8abd38d116e39c48ab542da7ca4542b49c7fb1e2d4eae6ca92c727565a4c915581ba38e173aa76c8ed269a53b49a9583bb0e64c129f5c04527d54956bd490a29fbb4f8c7ee93e124a93c3678690b4a4bf3d7c02b948f11e936d66da925ea99f129c935508da2a64232994c03724024e0ab5ac59311ed52d6c3c91b129695156a2a96b501664ca2b33d87926ea488c9c085a3234e599a8a6d01b216536f685783032b81515eb5988ff05f2427aae5c74111c64184a9895caada717fcb694daf9db259e27adcd9123315926472874d2c91463eb5996952c91531e47284a7298d4f169e288b6a98f23942a8846f25161752bd4c60911f9512e47a93e9289537de80785d4a06740cc4744dbb90a61c349bf57af9da63b6482d50c590921c4c8f954b3a96623a278dcbd52f9561e630288fc9f6b23fc8e39662a06b210cb3b4e2d8e121c4cad85337a5623d22a7ad4f5120139669bb8e5928a13d267af846f0329) (ReplayFast.packedGroup 6 0x39fc9ac960511ee48d475588ff0da217ec475859d0ba64dec9cf91c720023b64841902f1d3643149954eab91d223ac2ce85fb28a248dc42e8e7f246a23dc9ac9605226e4e7c475859d26564dea874d49b11c54cae48088ff0da217ec475859d1fee400476c85d30bae471c99584f730c243a48418f132bbe0be41808eab095e3acc471931726ba014cb468f0b2f7e456473a8fa91d2203349e888a0a6b3581447485fb11ee48d473f88ff226e23ac2ce91351092582c47a93590c564fe49bd939f0da2420c76c902f246e21744378f13227e3994abb502fa05e39a4b3c97bea6b348d49a65605ac0a23a491a913711d64d6482a934ca6b323a4475923526b23e8e3158fa311d94d6647588e90b3a44dc2fd93592c0a212473f9235226a582c47a956b10ba216c4378f5511ee48d473f88ff11d63da4368934d2e9e399427b8f1309da3b4cbdf933cae9f39fc47f88e911d61674914974f2c863c5cbdf8e851da240daab5c8eb11d2167489b88f70bf64d64b0288492ad639fc91a91352c1623d447388ff20664ddc91b92810da240e49a6919f24525d3c8748deb1e2d467e8278f69226a582c47a86d12f4a212427b902f233d557618097bf27ca1c64aae519f91fe467c7fd97bea33f44d4b0588f52142467cacb90792c2d40e67d0934caad723a4480864110aa55aca2892812c5e40a481c85d4ac17582c47f555daaba23cab02c8e9246a39fc47f913711d65814473814500a602648e385fb0b3a4d340e5862b0056620c2b792c0b1075d34bcc85d7310613e46ff8db8ac0b23dc47381372f46239c04588e911d617ec89b960529c63fec2e49150ac0b48d473f88ff2c0a15bc8e388f71cae239c09b8f7320d623d436888e911d618ac9ac96331fb6238c47a88e90bf644dc475859d1cfa4e6ca5096af2502067478b8ec51ebe3c9c745952911e6199c8fb9181262e12642578ec89caf48d49a65605a46a4d3447b960528931f54b7488f2ac0b39fc91a88f720d623d436888e911d618ac2fd8f912c664a529acc8e90bf648d489b88eb0b3a211c9a693590bae581427c9448a0d723fc1818fb4a6b3211c47485fb226e23ac2ce85d72892129c75888e2a893211c47485fb226e23acb53905511ee1f3c73f88ff2bbe23d481d87fd11c651249ac805311e60914b85906a9fe75d8c4794df19be2175291ad13711d623a46c894e3246a23daa71c8ed2aee49a291acd911cfe23fc89b88e911d6167420988fd120217ec91a90c510aa4c64a718ff30aee58a47aa54e391fa23ac474841312021904a7197291cae48949cb4e57912a549cbbe54e391d623a4480864110aa1c24b20902528b2239a7f9c8fd0bf6104c480885526323a149408ff329c64e6a73fce7f11f9620e2fc904f0bad39fe47b95bbab765acc476513791d623a447b91371cfe620c2bd8587211e395c8ee900f310a20348ad588391ee620cb5988ed2b7623f2c41c8f711d223fcc419123082623f448085fb0faa1c647bd4e7f91d623a473f927d11da423cb5a9882a4fb39fc93e913711ee23a4475859d1f4648c477b961d24ee3ac489188e3253a5abc92288fc9def23dc77b92771d62477447196af25393bde47b854b201e45e4b5791dca46323a44758e7f11fe49f47d188f70b3a48c4acb8ef7306e201c2b988f52f6a4deac1bd13711ee23ac891934d1fb61f2cc25958720793bde93e8e7f2462565c47488eb11fe3e8c47b859d2c3a4d3477b91232c52612c32b983730863bf4a2b90e9213e4d2491992732f1e6194bc85231a26e23dc4758e572c3a08d49a6912330961f2c9184e7fa4fa5acc9a6527d91d223acb86810b24d336c447e4edb9db63b84b39586b98aa61aa7c7cf8f1bfe49a40625123a24623f27d1c62b1f45448e4799123006a239ac0ec9012232607273ec8e90bf623dc3e49231ab0e4e6a891d88311fe23ac474810b224619048ad9230a24743e447988ff256623d447485fb11d6167447b9123120239f4ab55123b106448c47f8ef721f223cc95988f511d217ec475859d11ee49f473e9376a4fb23fc20988f3256623d447b88eb10de042c9f288e711d217ec2ce8e7d269a4de4c2184cb24153bde4b78eb111c539f675896eb302d448e47488f7310623cc89188ff11ce43e495988f510b649dc73e85fb2082454273ec8e910aa2404209885b0bf644dc475859d108e21244368e7d27363bdc9bc927d2d5e590c78b97bf1cfe40bc9cf4ef7821648c293bd0f92b2e50340ca4e7d91ee178c73e8eef288a49da891d0f911d217ec4758fe3108e23a42fd9817246a488c8919350aabb5574061548d806a5234a264dcfa25a574c4238f16b10723fc87c88ed11ee61e495988f511ce23f489b988311e61f5438c944d1b9e491496088f300a647dc4718ef726b5373e47490f92b2e0654ae9940ca713239c01a987911c6378c9b7805301125fc41bd912b271245641778dcf1b5a495c9088f11270a0584c0351e191ee23a44b7929d0ba21f2442d939b1df24dda784c8ed30f2239c31597e711fa16747998f0923c23c3c9cd819b033a47b49008381215e4e14c24886d2b25620e47b88ed11d623a484788e7006a23f431591370b3a43e49f897851d624e0c471920106c215642a794bf2446216ca068f1724ef5abc9cd513791ee23ac47490f9226e23b4b5986d1211e23fc47a96b52565)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23b4b59958311fe24041d88d9106060e14bf690812eee23ccb85907d00b60e1487c8de10aa206526f0c8e3011246bab02cfa32a2d560e7d188ed11d218e4ac195169dcb3b943f79292b0d34ddc5d588e927aa5b6499492f31746436c5ea92db304a2ce48698b9f20f64b249139571162a239cb398f172bf62c1c2ad9385163a51ec9de8139166a320c6ca957d28fe4c0496391ff17365984bde92fd24965f2497b98691e85560eac18fa311da23a42fd88552632581431c8d91105e20cc6f088f51dde3d9c2cf945f0ba937867d188ed2d6a560c47387d511e648d4b5988ff1bc20ec447485fb0c724c6c181805b070a3ba490e9599263a42040bb80c92e9261d412a921b0212466a777d6051f4623b4b5988ff1bc2560c3e4941911ce5ad42c88597105e20cc4148eef1b2223a42fd91ef26da0c0c1c292b32fda43e4c0d51ef91d23e8c47696b311fe43141fe9235076217ec31c931b22e21684b8391472062033c8f78893301659e4789950f226a5efc795970d2fda449c0c5912aa6db560c419882f1f4623b43ea88f32832480447485fb10aa378498c96050c724c6c6c893771cb223b42cb859111ce5acc47f88e92d62419c2e897e72622147489a9389270a46a4a5f91e3070242bcbf64eef9f4623b4474863910aa5acc47f8d910bf61674a71926930864fd49118e590a3a4acc77788f5112a46a4784936cab073e8c47696b311fe37846a088e90bf6215498c90c51aba48d41d88bab297a51b49ea863926362a74b6c932925e658145c98ba321b62ce4926954d22e233fc6058d911ef6457c38e8719226a41ac53488f318c2239c58a80352b0645fc81e939b1686565c86997ed26de2e7c181830105de41ec47a8c8b245e4b843f79305304a59cc7e097bd163a4eec9eb97ad27b24c0c5cd922727b64bf4ab892f5290661ac64293011e6e3c5c79893e10b3a4fd4afd938506c23ffa9f0cfa318162eac91a94bd28da4f54b6c932925e62e8c86d8b3921a62e7c83d92e1304a1c7453493051f822c749ec92272ae25ef49dd97ad17364bf49eb930327b64bd4a41986b190a4c0462a871918c245c467f88ed2d6635ac5ea8fc32f92365479d92c71902598497f924b1f6e3d0c68192ed2756504cb2f967927c656549754f3798162eac91a946d27aa5b649828fc1163a5ef49dd97ad17364bf49eb930327b64bd4a4188ed2d6635ac474945f2afa538c79b8bd51f863cec9758c8127c64bfc9f08fb72be9560e7d188ed11d217ec42a93190c7258146c891190b3e517c2ea4de19f4623a447686392a2e378491a946d27aa23a42fd8fa311da18e498d8a9d2db2560c3af97bb109221543b1902714d260349828fc12062211cbbd92371cd6302c5d594bd26524bcc7e3960517262e8c86d90dd25962ce4aa6917119fe5acc6b596b5162a2d0c58e90d3166a2e7ca3f907b17364b849ec92fd304a489c62c9571275e54ec9b792c31f964674a418c551aba3dec41491632d824d2a8b1cfcb2f923cdc8b19672aa773e8c6058bab246a52f4474946d27aa17ec476863926362a74b6c932925e658145c98ba321b62ce4b5a8b4321a62e7c83d92e1304a3f1c86e92cb2b061d7cbdd884910aa1d8c8138a69301a4c147e08b15163a4f649138c59275e165c2c888472ef639643b5954d22e233fcb598d6b11fe0e141bd838111ea322cb67947b2f7a5e1c6ae934a9bc33e8c47495830efe5f82ac1d7bb108e58147d188ed11d218e442a8d910bf64e3c88c859f28be1752bddcfa311da23a431c85fb2f764e6458a85970b2247ac6c8960530864c6c54e954d10aa45c467f96b31ad623fc6058d5d218a4c64bbb97492a9e586c94c8c610e1229a4417883310525decb1790292696173c72c876b0eee603487c945f2b064acc78b93fd1bc15eeeb028fa311da23a431c88551b2217ec86293192e921c243bf977b271e5eec2e7560591d217ec7d188ed01165814a9d9749253250648e6553b91d23e8cbf051719f4623b4b5988ff11d217ec20888f7120221547fc91712c0b54f4bf04ff991da240431c974925321e4c3c0939910524e3a8b8cfa311da5acc47f88e9082224048b887852fc145c67d188e90bf623b4b5988ff0822240431c931b021a45c442a88e311ee4c646c8938f1bba44627d1cfa311fe56ec47b4fa391d217ec47b8fa302163fe4b0297292a76239ab02d3e50e3a1c64479920b11cd3fe647388e90826240486290310b4236442fd85d5021623dc42a9319246a3fe4b028639226e517c8128f1728b24c4a7fcc8e90b4223dc2fd84131202215498c90c52e8e517c8129459226e4c4c78b560582164d4a7d1c8e91b22104c2fd890110aa48d47d196051ff21754a2f97470c72042c9a94ff991d223dc2fd88e7011654ec7fc9728ac0b23a420988f70bf6240442a9319246a4464b1797470c72042c9a94fa391d2104c47b85fb1202215498c92350b3e4464b1797470c72042c9a9558397560dec1c083852d9e23d46459582a0d71b4489e88f526b30e1484051378826240479988e910aa48dca1d90310982239c209890111ee5164b9492012efa5064ab496092705606e89a981aa46b48d4b8688e911d6042c9344ec78f2e3b1c3cc5235a46a23f273fcf690116175291ad2351cfe44dc47488eb0bf64d6483588f51f465812835c59d20d6174ab02c8e9226e) (ReplayFast.packedGroup 6 0x23fcac189012a9e36446f0935911ea4dbcbf688e3238e40eca4d85d125a323d4368859f3016511478b873925a14d66b5988ff2d6a0c0c1c292b321de5fb2729d419006a23ccbbb87190da6394c47a830326b137866f088f50da25c64a4688e6ae333e8c6f088f50da223b4b5995831202432c6b5922b1aba4b1c6a08d912e3243e477f87d511e6239c6e196051b2a5feca3c854f11c6014c044940a9b871c4c6e156059dfe2c5447387d518c223cc3e492012e323e8c6f088f50da223b4b5988ff2b0624048658c8b11d217ec84d8a9d246a5814ba3908f076245c467f8c0b297a36445d58de714d238dc2a7929d0aa251145a191dd1e0e478c39c980d2ed62e4c8298afd1fbe10bc219935eaed723b4b5988ff01165dac7f396029c6f23b4b5988ff11c6014c0448fe71f25379e7d18e8ea0a748d448083b12e8e5e9c5c98c6111e643e4a5e8bab11d2414c6f28de7011a0c0416b942b1bc65e0494e85511e662d0c78a8fc319e6585471b95671fbd370e424949b0e8a4c3447195f10112370a829cbab17aa48d4a5e88e928da4f54b6c932925e63f1c9d692cb17262e8c86d92db304a4ecc87c8b39245e5f549828fc1163a2cd47eb8b9f20f64b24913957120a65f2c57f9781168617641c085512f2a509c47150539726414cbb695ef201e2d0a77fd71921f23e8c6f088f50da223b4b5988ff2b0624048658c8b11d217ec84d8a9d211e35ac9158d5d258e350491a83b122e233fc60594bd175645bc7ba942f252a2d0c77f967311ce2c54741871d0e321c4c53488f318c2066c93b817f02f23b8c798954f24ae51e47ff85c721023654a388b9305de5f547e14e839f46302c474908f17aa2eac91a94bd28da4f542fd909b153a5b6499492f3167223b4b5988ff2b0624046f088f51eea2d0c8698ba521b64b6cc128fc7275a4b2c36890cb285e4a5477f9673160e5c648b788e7162a2c7459a947f174241ec964922718b24ebc64596050c6a35ac9158d5d258e0ec48b88cff1b225a848a897390bce216c2ee906d1092171c8408a51281a4a747418e8f1fce3f945c983012f7e238c7a38a690a5e2e6cbea808925e24bf49de915925ee60c4068948328164da462f956eae33239c6f088f51f4623b4b5988ff246a5c6447991bb24020d7c8b78f752bb63892b8cd2351f4623b4b5988ff2b0624041d88d9111d217ec3ea97770e325c64aed90813012517a8ddcfa31bc223d436888e90bf6426c91a96052e8e423c47696b311fe560c48083b11b2246ec02780472bb61f548fc949d2b2e0dec1c0818f031647749c293a123665e9c06480cf24224af492190912b9238e46eb549d9be25acc47f981b2e8e0ec42ea97ed01165dac076949d2c0547e691a96052e8e3e8c474908f11da5acc47f958312020ec49169707228e47e40c580e7257d576e7d18de111ea1b4447696b311fe560c48090cb246a5814ba388e9211e0ec46c885fb22de50bcaed859f228e50740739080abb7011c02797472d6623fc48083b1303637c4bf6949d227e0c0417780ed01ce03bc9f293a1018605dcaed80a501524aea8ddcfa31bc223d436888ed2d6623fcac189012196322c47485fb21362a7491a9605211e35ac9158d5d258e0ec48b88cff181636448dd8eef22de3dd4a1792951dfe59ccc04981b2fda42bc18082ef1be253943cb949d0e265e4c5c9813703295e4e5ea8bab246a52f4a3693d52db24ca49798b391686434c5d290db25b660947e393ad259631849d98b072d1e29a498297bd163e2cd4a3f8ba120f64b2491395711fa25f54ba38b9b25fa4bdca41986b18aa32149809793224e576c05f5793a7aa5b6458393052f7a2c7c59a947f17364bf497b948318c23504ac29793189e60c46ca8c65027642e4a3c8c811fba090cabe93df259e5f42c04cfa311d2423c91a85fb11da5acc47f95831202378447a8f750da2432ca1792951dfe45bcb0297470762167c78b8f311eb60652777c8e90bf6364491a8fa311da5acc47f958312020ec4b02909b2376378447a86d12196322c54e86352e8e423c6b5922b1aba4b1c6a0917119fe302c5d587c90faa318458a8eef3012443c534970d1be2482c2d0859f245a39e42ec94791e2e47e45288aff1b2a57bcbdc9052a37748d4ba396b311fe23a49f282d305ae46ec8c1914728bf37c489f4eef96862c543ea8c611f46378447a86d111da5acc47f95831202432c64588e90bf6426c54e92352c0a5d1c8478d6b245635749638d41076245c467f8c0b297a36445d58eef06020bbcb768b930baa167c91685d928f247e457f8d952b4e3f0c534852d29393bbe3ea8c611f46302c5d588e9211e2f5491a94bd28da4f542fd909b153a5b6499492f31f8e4eb49658b3921a62e9486d92db304a4ecc58a87c91bc223d436888ed2d6623fcac189012196322cb028d5d22e233fc6b58d912306032c95f959706f60e048ee978130622c1c58e8b3528fe2e8483d92c9244e3bbc2ea808b1fce44aa777cbd5175623a42d0859f2f723c5caf796ed24814afe58a87d518c21f247d18de111ea1b4447696b311fe560c48090cb191623a42fd909b153a581431a92352e8e423c6b5922b1aba4b1c6a083b122e233fc6058d9117565fb484091c7303616842cf8e790bba1764bdc94791e2e294495f8aff1b2a57bc53490529bc348d447485fb1f46)) (q (ReplayFast.packedGroup 6 0x16446b5922b1aba4b1c6a08cff1816565c1f1837b07024914c0597812ff62e4c5838d95173e2c7483d93d925c23cfcada94e52eb257843cf865314d24ce49de8bd50b3a538c9c4979b253956d65d59235297a3e8c4768de12d6a2d0c99888e928da4f548b885fb1b22560c48096b311fe4d6447a86d12e321c64b778a9d2db24ca459c90d3174a436cbbb913506f6602c5c98b9f20f64b8458a88e7108e0e04bc08b07163a4f6479f8c0b1f8e437496595b518ae4ebc6a08d6b2456357496397fb1b2a0f8ca7e87d52d422124ae98c8b0762394c2cb859119fe1ce4c0698390baa59d4b86852d0ca61dec9c48a6919e64a7498295ef304559d65d59235297a2d0c99888e928da4f5447696ef153a5b649948b3921a62e9486d8b9f20f64b8458a8b07163a4f6479f8c0b1f8e437496595b518ae4ebc59a947f17364bf49138cff24d24e743cc8bd50c6e179c99c92f7277a520c534967509aa113ca3d533991ce33c4bea831d0636023416b933926660974130938524860424aeb54fda46a45c447485fb1b223e8c476958312025acc47f8de126b223d436897190e321f54b5097392eee21244238c8b2d6a2d0c58a88e70b2e16446b5922b1aba4b1c6a083b1181652f487c8139026e04eca7188e317265e04bfd8bd50cce3654a7e90812b2e469476a97fea34b17eca72879f1be24694c1c54fd97564cc4474923528da4f54b778a9d2db24ca459c90d3174a436c96d982519fe5acc47f90af06025784bea94fcae333e8c4768de111ce5ad491a96b311fe560c48083b11b2223a42fd971907c65d9c54e987b01d603c48a3931103295d9eac189011f4623b4b5988ff2e320c0491a88e90bf636446f0935911ea0f8c9b788e329365f5481d82ef2d1e0f7c8578c610da2322c1d888e71ca65ad45a18b151ad648ac6ae92c71a8245c467f8fc303360654bb3817f02f2209441787ef3016495c69c967317264e146ca9527281a216c9bf922327c1503691a946d27aa5b6460594bd175623a4a06944529c655f45ea90ce9f8748d447485fb1b223e8c476958312025acc6f0935911ea238c81d86d119165ad45a18b1511ce35ac9158d5d258e35048b88cff181652f45d590f9026e04eca718b932f025fec9f08d952bc229a47e1576791ea239cb5a819b032a05fc0bc8f5f24ae4c5c9c2867721725d9c9098e3b212642649f2909120c6476c3cf8f250ca652c2b8ccc611f4648d447485fb1b2223b4ac189012d6623fc6f0935911ea1b4464583b111ce394ca5e96b516864cc47e38b151ad648ac6ae92c71a8245c467f8c0b28da4f545d59719226a211c42490812b2e0dec1c0980b2d9e5fec5c991b51b2a2e8c59c90db21a643745cf907b25c248b487c85b92d6249a431596e52e1a14945349389153a4784b6c95ef1e122c1c58e9727245e5f5498297bd2fed5c9eb8688f5011a0b5c99c9727267a19dc9af80d11e1618a2b58d22d21f231847d18c0b175648d4a5e88ed1bc25ad45a193311f8e5acc47f958312025c6489a83b121020decc058b931746436c86e92cb162a23a41c096cf236a2ce48698b9f20f64b84c1293b31a8235ac9158d5d258e211cbfd8d952b2e21242fd8d9126b223d43688c8b11ce165c2c8917119fe51b49ea8bd52592489cab896b119e233ccbea96150ede023416b93391bc60904ab386772b2a47fc7e28b07163a2cd4a3f8b9b25fa4bdca41986b22ce2a747ef97bd14d25f2438e84b51e764b5ca3d852d089613528b3d16711e95ac66308fa318162eac91a94bd11da3784b5a8b4326623f1cb5988ff2b062404b8c9135076242041bd980b17262e8c86d90dd25962c5447483812d9e46d459c90d3173e41ec970982527662f5496492272ae23f4491685b921f235046b5922b1aba4b1c42397fb1b2a565c42485fb1b224d6447a86d11916165c2c8917119fe51b4b5897470ca618dca3e8a9d2de221d49cd941319064c04ae88e1b1b9a03a4728541390de23a4a0995ef28f659e477c84bf26e951f65c996cf236a2ce48698b9f20f64b249138c6126623f1c5d190db21ba4b2c970982527664f54b6c97cb277a2c1c8ff8a69163a1c74920947d28f61354727844b1e8d5ac660593311746436c8da8b3921a62e7c83d92e1304a23b42fd931b2d6148b66308fa318162eac91a94bd11da3784b5a8b4326623f1cb5988ff2b062404b8c9135076242041bd980b17262e8c86d90dd25962c5447483812d9e46d459c90d3173e41ec9709825276635046b5922b1aba4b1c42397fb1b2a21242fd8d9126b2322c47a85970b2245c467f946d29c62f5496492272ae23f442ea85a10b3e48b4b0a8f8d2e8e61ecb58d6b1153a53f27c6c3811f1a5f3c7988f172bde320c98095d0ae333e8c91a88e90bf6364447696b311fe5c641ee837b1b86172cc05c8e7026e3bfa6e1cfa311da5acc47f971906f60f74630923511d217ec6c89583120237849ac8c8b11ea239cb5a8b43162a165c2c88d6b24563574963917119fe51b45d590f91b863bfc60594bd26623f1c1bd83812d9e46d459c90d3174a436c86e92cb11da610c5ea92db304a4ecc5c98b9f20f64b2491395711fa235042e885a130165854a098c83260257447c6974707f661ecb588d37153a29a4c1355d187024844a7f94692ba2365277fc8e701165caca94571991d217ec7d188ed2d66) (q (ReplayFast.packedGroup 6 0x183445b85d124b259327a7d7a92d663d3cbb090f92dce5934b4a96f526e21614a8a56e7a09e5acc7af96e69e9f239cbd4950521465ccc31588eb0a3e3d3c48091a721ee5a54ab994cb2c7259349b88413292d58e6b4a96391ebe147cb599655268a23d4b4088012789525ebd4943511e623f4b59928f292e0d7cb4e9386a92f48440ca819f292e05fc7fe88e324ae0e64b065505ad2a5ea447390f72d6a5414b3b937111ea565cb2a8194aa0b5ea447390f72d6a545647396b32dea3d7c99b92c10056238a8c6c67723195e3617982e71e215356472874d29a938d69c18e351f01439eaca91fea25307e48945221a442062483f50d991da61e498d5251a7aa5b647e493051f822c7459d97bd27763f5c5cf907b24a23f545cd92fd25c6489cbcf8ba321b64b84c128f572af2436487356a9acb2104cb5457d791d6167432090b4a61b19c4427930ca1c7598c47a57b1821608d27f8c7f12cd14176827905c9c7b43e40c497070ba944be47f928f26e155d6209987711fd422e47b90f90a96422caba54cfa1f204e409b94cf11c53d0601a90f727063e0471a814d24220d84c22815302ae23f4900915f22ba23dc2928f41044e5cec082912f120238f482383ad2d6a067c7f88f75071a5ec2897c5251c6a05349088361308a43dc47e940f225e3d7c8719073305e5c5c4759509268d438e2928f3321c644ec47595b9201e5f5a897ce35225e067c871978c9e831c74389870927ca3fec05e8f6903a2073c11a95b90826521c7a0948512023d7c8718fb8a617397c05e54dd8bf64a6487b9040ab7756ec47b5359b0f223b4b3e98772b2e1fec3f6880111ea4d649a8970d30f223b408c94dd0e9e539447985fb11d2239cadd902104264c2ca9c963b2a2a23ac480943311c6138ca8294611f7e407cb3d5359b0f223b4c3b91e6ad2f23f475c87c90f9e5a5c2d2969326b23c5ab4bc8fd1d72239c3e492012b762394b4b949111ea4a14444890111fa56ec472957f2cf21b44837885d1d7e23a478287a12e1a56bab4bc8fd1d7256ec4728e9b2cf24794837890110ba3afc474879f2d2e20b4b8685252b5e4dc2a48c8f3006a0b64a488f790bae238c89297192539524647984a72922238a75cceb922a139b6b278f1327fa39b2994d345251648cc2e856efa36223a48d394050c725e9cb7757e9a26a5fa2a5ac8eb296a4fd4c21d4a511d152d6475962b27060d84c2294b511d218acc2188491c1953f66f8938ca02342bc8084f1ba26a3c6ac28c5a930a14fde80093f6a9b3239429294d9292547de4668900aba7413c2e557e3afc641f26dacdb51e215f8e7b4904f2fc5440e88188feaddf46c478a88e9280a5a72b8cd69326b3223445b58699eb223ca78dd3e522a14e66109820b2469560e3a288f4ac3723a448088550bf6239cafc961b23e6457c47993e5240200d4ac1810b017640ac9c15583920223a42fd95831ff323b4b5a8dfcab07560c5c988e9246a17ec98d88ed11ce240442a95f911e600d48b88b431bc223d464588f7120223a4b0d8a6910aa17ec8af91f3218a3574aa793191ff233fc38488e912022154bbd9235297a51b49ea85fb26362a74b6c88ed2d6635ac6059201162a55345d5934b273220a4b1790290efe603493493051e354e666a088e90bf6215472c86d1249a4c6c54e8c0b11da553484793991dca14bc28e98689bc35acc47f830300b60e14b7e91acab0723a448088550bf657e48af88f324025bb28b8d17111ed5da678b929d2ed145c68b88cff1f4623b4b598d6b11fe302c91a94bd1b2223a42fd946d1756560c480922b1aba35049638de12d6a16442cb88e7162a2d0c9ac88f519161b44b8c88f32eee1c6442388492dde2a74ae983812f025fec6ca91f724d23b1cc0694fd027204dc4718b93265153f67d188ed2d6623fcac189012e3223cc91a88e90bf636446f0935911ea1b44ae9871922e247dcbbb88491d8e60349348d411ad648ac6ae92c7108e0e04bfd8d9511ce5e04b778a9d226a322c1d88e532d6a2d0c58a85970b2233fc60594bd28da2eaca7e8b9326523ac44715329a6624f54b6c93291672434c5d290db160e2c7459a947f174241ec970982517aa4b24913957118be3f1c86e92cb276623cc38c87d50da24fcc3338a691caa4c14bde93d726062e7497e92f7290661ac9de97c930423ceca3592d6a9fb239cb5988ff01165cac7c093831c6a48428fbcfa311da5acc47f958312025c6447988e90bf636446f0935911ea1b44ae99597248a0f8c8b887192dde5ddc3ea85970b225c3428e953d1f86238c33392711bba395474b8dcf120a3c1c234935e9f87014c044912aaba745c491a88e90bf636447d188ed2b062404b5988ff1bc24d6447a86d12e3223cc38c96ef153a5ddc42495d30faa317c2cb85912d6a0ec49b7908111c642bc18082ef202e59143339271245e5f5428e953d1caa3a547e18ddd120a0654a228dcf0d4247dab8ccfa3246a23a42fd8d9111da560c48096b311fe37849ac88f50da25ad41d897192eee1c64a7e980b26de42040ca88e3215e405c7af86672a7a4fa46ee8dceb01753f45d59235297a3e8c4768de12d6a2d0c99888e928da4f548b885fb1b22560c48096b311fe4d6447a86d12e321c64b778a9d2db24ca459c90d3174a436cbbb8849108e44d4ae98c8b0762239c7298b150b2e) (ReplayFast.packedGroup 6 0xbe447e90af2bc229a417783012d1e3eecc3c909b153a5b647e494bd25e62e8c86d92db304a315c63692d5275a4b2c9d88a81260a0c0c47a90cb1c025f6c5a18f91236e37748d3914eafb72f54add88ff11ee611489e82f911fa23b485795e114d20bbc180968f1f765b6458a8303191623d467f987918163504be597db1b2a0e04a3c93490b3e153cc0d4e0197aa52f4add88ff308a0bbc47683012d1e23dc89e82f911fa42bcaf08a6915024c147dd96d9060623d4a468c8b19fe302c6a083a31c0246842018f911a6e2d0c723d7cb1b29380670095bb11fe4d9c9d08dcd1c8e3ff49089257269238ac7a24f9391da61e47f395bb11fe23dcc22913d05f223f447690af2bc261e484d8f929c0718e470152d79e76320447f83851916321498088f5070235acbfd92d7258e48acb30954d24963d0c97695ef2d7d4b5e79d8c81070a322c64293011fa223d41c097fb1b2a4b5c7b595efabde4f7c78b94692ca96116c2295bb11fe23f474b9171246a0ec48d6908311ce23dc47698792e1a443c47492692b7623fc91a83b1070a23d436888fd291a5d2c87c9591226a4ab4476973f11f95d2eadd88ff2b223724ba5819cab23062c0c492c09d2f3a5c47698791fce611274bd5bb11fe3a5cbf6913511ee23b4c3c88e72b2236448d683ad2eee23cca8dc0352349564647688f71d2e4dbc47188e72b7623fcbf691c7226a61e4c22970d221e24d408688fd2b2243e4959819b11ea1b44a46951b2fea38d40a692011c42363c7ff8f1b22c25d6cbce957b11d602fc1d6918903a2573c9b191a32cf1564647695bb1d2e5fb4c3c95909d2f23dc4769879308a5c34887810d11fa56ec47f959707020dec1c288f50da2239ca4691b121e648048b7939b0b225e7490a8f811d623cc47178e3311e643e40c7813711c61c6484b86672306526c9bf935b1d8e395499288cb1d863a5c7d28f1327924f3c24c881d10d2206c7d38f071f4217ac2f0935f11d6109c8dc584591fa23dc47698792b7623fcc228d9122e2394cb5a909b2006238c2a8907d2fda0e040c8975c9ca7394c473500380a6400a729d5bb11fe61144b288ed30f223f447b8e531c364204bbb88f32fda471c8b88d91234a3854ac890f9232260bc3848713264623ac79690511e255646add907d11fd4696a528e169c372d0cadd88ff308a104467f88ed11fa45c4ad089651b22357447b9879181635046b5959707020dec1c288f519161b444738b151ca651d48d890f324024e6cbce92151f023ac47988e1b1c6623cc62f90f90312063c09b88e329fe311c38c9097165644ac5c9949b0cce4fcc9bf935b153a023472a8a6911963b0c74b97d524563e9496393cf1b2a21a47d38fa1234a23ac5ea97ff28da5654ac8584591fa23dcadd88ff308a23a491a83b12106389c8d69135238e42fa90ac8e721e63e040989256a17f42fc47698792eee23cc47395bb11fe0dec1c29215263643dcb77962aa42b23d4aa792151f86238ca4d903b25a142fe47698790c56167486c9214b08b239c47e88f711da61e4add88ff308a42fc84f90a126465ddc8a888f328324644bf1584591ce23dc47698792b7623fcc2288eb0762086c8418e27226a5ddc479803506f653248d89167a4ae43cab01c8ed30f256ec47f96b521363a3caad9602b08b23b4acb88e711fa23dcc3c95bb11fe0e041bd8385236223d4368948d21e648048b796b51f023ac4c2290f9031e238c47986670e32459c6c7912b2f4a3da40468e7f261e538cc289462a78b61344794dc99c6a3e046e49210ae6357a4b984f9191da61e47c85773a7aa5b6467f949b20765784bea97732f954566044805322b13e4647696b51f21560e31c9450a88756ec47f9573a38e44d4ab985d2a537371c0cd4fcfa7ca1c6438e8fcea4eb56ec47f90010b4e37c493a849903fa4a6a93fcb4324fd578638e95e0b05360a44805193b0a244527d1c20904694226bfc88ea9dbb042cb2d4edf91fa3b7c76e88472111387e47e8e1f1b223e8c20b919312fe548470b88f32ef21b4c3ea94e51bb6510c95995829c2f54a470b9750a327387c20b88fd1f463644473931328ee4d3c9bf91351092510cb2c86d120d623cc47a83cb29465d42a21c7970f32231c818939b22fe565c93b92b31d62065447a88e31ebe511435794fa9c3f042c47388fd227e56ec9a697b123ce54e48f592b311ea1b44a2693831f0248046c7937f213e215470f9442aeeb55c46418fd1236a2ce498095ab2f425ef468193051f6e5dd497f8dfb18fe311c8c9568180a6450aa4bd49726a159567939210a92f56ec1818385243a07bc8d6563982fe472aa65d58111c556eeadd88fc9c0f381c7eb5447a88e23daab9c96f2fd1442e42991e8a0d341a44725255a4aa23b292cd84b0cc15b9ebd794f4ae6723b4105841326a1541620b9074a31b1b44782509391ea424c8c693909d6b434c7eb8b432d062cd2889c4dd09c6444c93256b3ad661494472528fa51e3ad2b35d66b11d5545605f893d01895936afc915f11e64804b76576180ae56027a7d6952f52147cb59904f268a3d7c7a7976121f21614b26951526e13d3e28f96b31e9e23a4a8297332f52428c47e96e711d6413c9a28f5f271a50d447991a7034a49648ab964d0e2e1c3c9b894d122164512b73c51f2a0a5ccc82797a92d664d149c68f5f0c2a)))) (q (q (ReplayFast.packedGroup 6 0x1fc4a07932d2cd15ec6b5a810b2f623e8cbcc932d2a7223acb08955b278a23dc3ff8ff0a78b239cc228901287a21449f284d32bf24f12b08d59711ce611448095bb11fe44d442388492cca4284b0894412bd22144a2c95f326fd586647e9619226a396c47b5619af6254e447b9597308a2404add9299100e208447a9619240937ee4769845120218c4a8b57f191d208240d29744a88b5114a23506da7ca1c7405d5399918e5a82c22d5bb11fe611420993992f61611647388ed11ee56ec47f9845227a23f418188f5291a0be485795e105de41b41d888eb246a57a4bf8959d018a6054a2c8089224e23ccbdf88e31e5637ec3ea866726b65a8472a93f51d2a3bec4678fa527963e9a836d5bb11fe23dcc22913d05f223f447690af2bc241b49f2871911e65a3cb98968f11fa41b438c88f3286e61148b88f9301da3feab47c8fd20da1c6447994372b7623fc47b9845227a0be447690af2bc20bbc49a80ef302a45c47c9506d91da56ec47f9845060623d447b913d2f7e42bc47e830120da3644b478f8f29361264ad290312d425d5c8ae88e92dae518ababd87922a25ce46ea8f132b2e5d5ab47d06d1b2256ec47f88f7308a44f447697bf05f20c0c47a90af11fa5d6417783012d1e5784534943711d651b498294bd17aa2c54c3c8d6b24021f543e787c911e63574c0a88e917563e4c02988e3293625bcb64922b258e5f5496896ed0ba55f56add88ff308a0c0447e830311ea014c471949b2faa23b417c88f72dc22a7489f913d215e578453482ef2d1e3eec7e28c8b19fe302c6a091352a7a37548758b9307022d0cbfd8e46a0db56ec47f88f7308a44f447682f9060623d485788fd2eb250dca4695e105de61e483692010faa23ccc0a88e922e23e4c02980e711c660d47f18dd507020dec0c5818f26ca4e849c298512342564ac1ac8f529361f5447987c90f9e4804c3c886d25a25bb42e8506dab7623fc47b9845227a23b4bdf913f05f20c0c47a90af11fa5d64af0830105de61e47c7949b207641b4ad288f3302a23a48b891512d423deca9e8dd522ba3774acb98349f1f23b4add88ff308a0be418188f511ee44f485788fd2eb25234af0830105de238c09c805301123e3a836c8f711da56ec47f9845227e50dc180987920da153c6f898510b3e539a836d5bb11fe611418088f7227a23b4bdf88fd060623d4a4d95a50cce40ecc3c906d11d245c447b96a11ef6373c8ae93610fde43fc83c506dab7623fcc22830311ea23dc47e903b11da44fc28e852f05f242bcbac913d291a578417798792bd26054062935b1caa022cb508efb20da5da4a228591235150de47688f72b7623fcc22913d11fa0c0c47a948d05f242bcaf082ef30f250dc9348d9122e257a4bf89815018a5164479808b011244fc3ea88e30a5e5a849ad97fd0cce147477d8e552ed251148d4d1a923c549a647688f72b7623fcc22913d11fa0c0c47a948d05f242bcaf082ef24d257a49fa9463234e18c46fc97f1926a5d649f280be9bf3031405e8df9224d518e47698452b7623fcaf488f7227a23f418188f5291a0be485795e105de61e47c897e7302a0314a2c88f31ed203bc3ea92c122a204c49888dd5242261440ac9462a7eb23b4add88ff2bd261e4847862b2d6a5f9c0628f6901de4fd4960526991ee23b4c3c95bb11fe44f418188f5291a0be485795e111d248d4847862b24d21674b5a90d92fce5fc4471949b28864d24acb837b23c641541c08f5f01de063ca92931711e63bfc90b955d10da21bc42e885b2736476c7838f13253a3b52aaed5bb11fe0bbcac99237270a5574900877f2d414156add88ff11ee44f485783032b2e478c47a949b30f223a431597e70b3a48d4a4682f92bc20bbcac8819d21f204dc82a8e7f1daa5a647958f131d9e1e7caae97aaafe35fc40fd91589f273e4c47696b511ee56ec47f984511fa0c0c47a958520763ac4471558591d23e4cc2288ed30f2561409c88e32ee62a74075931b094e469c8a39310aee756ec47f98450606322c6058bab11da3e4cb5a8b43246a52f49988b1511ee44f417c88fd215e578453482ef06025a3c7dd946d260a3f147e48b3921a62e9486d8bd525b6609447495a72f022c1c58e8b3528fe2e8483d92c9244e55c46309585026e2e4c5cd92fd25ee520cc358c852602315447a813911c6526cbea81312ff63f1c97292cb276633fc6a08d6b2f7a5dccbe48f3b19024bfc7db8d0325ae065c7fe946927be4f8cb2f8d5d27554b5eadd88ff308a0be467f8d4111ee48447988d5d25ad561647695bb11fe23dcc22913d11fa0c0c47a948d2f09569eadd88ff02760e040ca4f9398c22c5447688f72b7623fcc22913d11fa0c0c47a82f9215e578453482ef06025a3c7dd8c8b19fe61e46058d411ad6426c8658a9d2db23f247c98f69126a038c045808900fe449cc0a8a811726238cad38f2b2b0a23a45d59235260a526c84794bd1f822f549798b39163a2e8c7038b3521b62e7c96d907b304a4b2462b922718da314c6348c8526024ec47fc924d1dca2d0cb3997cb28fe5ef4c198b9b2f92597c97e92f729063cec64092ff1f6e340c6ae93aaa76323dc47695bb11fe611489e82f911fa42bcaf082ef302a23a491a8bab0602569c6b5922b2762357496353b198c2561460588f711da423c5ea8b93162a56ec47f9845227a) (q (ReplayFast.packedGroup 6 0x23cc62f8ba12b46427c33392e70772565c72a92db2b3a511ca3d9825295255f49d98cff1aba43249a551c1ae863b7432b865321b25c34c3c8f8711ce56ec47f83852566577c850902aa8875d0c76e865711ce56ec47f8f871d62238ca4d865321b25c34c22890130f21b4481d94432b2e0e041bd91b12efa3e04a23818f2ffa3da48955443b08a56ec47f909f235a510c80094209dbb23b4085934ca89f513cadd88ff1f0e3ac4471984512023b748e094ef06f65bfc8d688eb076a392c9489189243a3da42578499021623d484294989dbb239cadd88ff1f0e3ac447198451202568cb05909f11ee400447a959707020dec714903b236246949008f8111e6063c83c880d269e4dfc6dd884911924e74c228edd11d659ac74490952305513eadd88ff1f0e3ac4471904f0c0e513c948960b213e23dc47a837b1c3e4fcaa27c6072b763e1c75888e3308a24048c488eb2dfe53bc8d292011b1e513cb0588f4ae875d0c47395bb11fe454c8d68e2706f623dcb87925b2eb9454e47b95bb11fe0be447395e930320c0c47a82ef215e5d0c89e9759227e52349a6852d017a61e4c0a88f32e1e37548a95743ab7623fcba195e91fb623b46fd987911d6426c8ac981991ce4f9438c871d28b260644795159ab7623fc17c830311ea0f5c1e990af22b244a4a4488f6a2b35d6447b5129ab7623fc1eb8f8722520edcaf488e7308a240418188f506020bbc8ac981511c623cca4d964520623c9478891f5032e0654ad381ef03ea58248d8944b875207a28fad5bb11fe0c0c47a949b308a2404b2290310932199c36690af11ce3d7c07780c523ea153ca254fdbae8656ec47f95e911ce611448082f9060623d41eb90af20023e1cb4096371fb6042c76e88e32a72479c9a6945911d6526cb11879f206249d42a785591de6508aba1d74311da042c9a65291ab7623fc8e0929120f95d0e47395bb11fe5d0c1bd88f72e1e23cc01a91a49fe753bc8d292011fe55e6691e914aae8761e4ba1852d2f315d0ec3c97432b76428484f8f911fb64ea44738f8730f2578cb53902b2fea41cc7c08e212361578e47398791ff6031405d91c12bc54ea6850987911ce00d447993a92ec53e46c3c97432b7623fc84f90a111ce545c9ff9815264623cc89688f69f0f3e1c476984512023e4431888eb0c7223a4b5a8e8f30f23f9c47e909b2336239cadd88ff2e3623ccc0a8ded05de0ee499f9603032642027c3c10b11ce23dc7c388f3293e4adcadd88ff2c326114480940f238a413c802854b0aa64cea8e2c8e7256e23f4b0c8035238a4d349a98d91041223ac949955b285a61328e2c8e7006a4adcb0c98451202503c47e955b309a4f9476f934f238a5124af2917504694ade47398451202586447491f327ca042c95b80352ab602eaa4fd49f2b7623fc47b88fd108e3e1c47988e7308a2404b0c919b021600d49a693531b2245c4a9c820911d64a4c70797f9288e4cec8358ee12f81383e473810b11fa4d348b89135011604dcba081caa677239c01a8f171e664692949d20128921f24bc594ef2ff2238c7999768a93f56ec47f88f711fa211c89a8f8711e6239cc2289012c32466cb5a810b006a3fb4a4f920110ea21b4a24904121f606448ba90a12c1608d4a4482ef227a23d4a9c9815205a4a4a8bad6712b7623fc6c89171044a3d54a7798511e6656e4bfc8f16a93f611448095bb11fe23dc47e919b2d6a042c47391351f0e23ccb0c92952cae44f47ba916f20d623d484f805b293e45c41129175267608e47078e49302a4c3c8d8871d2c7e4dfa7c3c8fd23363e1cb5a971a9f0f042c47b95bb11fe23f47c388470faa6114480961923364d349a98d9122e25964104944711d61c64bfc953d2c493e1e47b88fd0faa5d8cb0cd19b308a2404add88ff3096586420b88fd11ee25fc08593532a7240847c388f30faa5964bbc8719300a59b4b488db31bb6203445c94412f7e13f495c900311c53e1eadd88ff2c3223f4c2588e70c0e042c9a9902111d625fc8b884171b2200d4c0a91a51e5a0bbc79983b506f641fc8e38f8721f215ec8208f752c013e1e47e97f911ee466cc2289011eaa169cb3c95211e2e1f3c7c391951e263ab433c926d1b655866c25810b2699466e8cd9618a83f52cc818519bb08a24046c885810b0e466c47e88f722e21ffca0f984b12fe042c9a9953904124cb4475967b22f244648bd88512bba5482a0fd19b0216507a70fd845120256ec47f94a51c3d507eadd88ff2b2e466c47b880711ea0c0c2c38d9120fa41fc80088fd22e21fc43ff9845283e4d4ca9c8209265a4224a19541fab7623fcacb88f7100e23d418185871b2241f483f88e711fa45c42bb90051092507c47980352bee605429691eb28024692afbd5bb11fe4004c228f2d07724ffcafb94f4a83f56ec47f919b11ee201c47a88fd0b0e16242c08d91308a2404a0f871922f258946f896351ed9466e2c385811b22239cc2289012b7623fc4768f9111fa3a3c6fd8def30f2426c8b888eb2e1a37c447b880711ea016c8cd933f01566054a2c914911e61f54b255619ac3223b4c3c96b5213623dc476984512023e4431888eb0c7223a4c3c96b52e863a3c47395bb11fe396c89a955b2eee6042b0cd6193096042c9a6561991fa5864bd891351cb623dabd8c8e902165ec4c228901046a52b447b88eb0ffe) (ReplayFast.packedGroup 6 0x48d495990f9060623f41c28ee911d63fbc7c5908111ce3bacbd988e322564614a278d9120fe41f4c3c88f711da105cc22890130565aa47b28f29303e4902b54c8fd11ea3e1cadd88ff246a4acc87c88e71dd6513c6c88ee911d644ac7aa985106060e147f78f8b21025ecc471918522e241fc83e987926a623dca8688ed082e17ec02d95a730324454b5491b11f7223ca920d44f11fa45c4473984512023ca46f294f52646406a7b2d44f11fa45c404f80ab11ea3e1cadd88ff246a4acc87c8303070a3ba44758fef1f1642044738eeb2f66238c89591851b2241fc83e9879181a2f4c2fd8bad17262d0ca3a8b15236a493c5d190db25b6609496a93ad259656843038a692f8e2c1c58e8b3b1d6a2e7c83d92c9244e31649d788ed082e33fc6b58d5d308a4d2c02d95a712025534646930f1e5a54dcb3c91172d52595c7b29240a25756ec47f944f1b223ba447588f51f0e48d495990f906060e147f78f8b20fe41f4c3c8c0d17a623f42fd8bad11ce3bac5c98b4322e251d458a91b5249e2e8c86d92db304a4b549d692cb2b42181c53497c7160e2c7459d8eb5173e41ec964922718b24ebc476841719fe35ac6ae984526965ecc480954d00b6323454e912b011a3d44055930f1ec25eda7a8d5bb11fe23d41818ee911d63fbc7c3805b225601fc4739235256604c477595a7070a3e2c83f808d1f3a0e7c7a88f99153a23f4840944f22e2364487c907d30f24d4c47b950d181a2f4c2fd8bad17262d0ca3a8b15236a493c5d190db25b6609496a93ad259656843038a692f8e2c1c58e8b3b1d6a2e7c83d92c9244e31649d788ed082e33fc6b58d5d308a4d2c480954d191a44548d881631eae3ee4ab680bd18be5dd2a86d44f11fa45c48ae81d303ae5df4c0c937c9fdf6114480970d021623b4c3c91889f17239ca2788fd22e23e1c02d95a72b7623fc90e8e4b2362400447597b311c64acc87c8eeb06063644c228f8b1fde5944c3c85fb11da084447b977d2a1a460c74f8f5530a2384407e9555303244548ae96a0aaab0234a2788fd22e23644c2280b3261e529479688f329ea1d24aaa4e119c9656ec47f900111d6513c47e917111ce611427280e51c2236647fd8f9f2d420f1c8ae93c32baa44528c1c8e7289e23f48b88f8700b6569cadd88ff243a392c8d892b32c1240040988eeb060661148c1912b1c2201fc0468f9f224e4c3c1e283a921523e6488a5651a89e3644b2888e69fdf239c7c3805b2b4e56ec47f921d11d623f44238fef10920c0cc229417272653d4a8984ed23053e2e47e944f1b226114480935330f23d542e585a71f162124ba94ee9a89e23f48b888e71f0e56ec47f88f5246a487402d838506063ba40ac94b721de5bf41dc81f903ea07bc98d810b01fa0234893930f289552de47e9879204252dc47650efab7623fc47a830311fa3e1c1c2907f2566513c6c890eea46b611448092350c6223aca2788fd22e2239c31c91a71f0e23d402d95bb11fe487477495cd02b25024c0d81f51f12519c71880b529dd606e91a88f5281204247c395bb11fe4acc87c9845120218c4475921d02ee239c774944f11fa45c431c91a730f2016c1c283031b2241fcc0d9851228a366ca335409a89e23f47c395bb11fe4accc3c838506063644a0490ef20fd5026a2788fd22e2239cc2289010c6223ac7c38ee902b256ec47f921d0c72469c02d830327fe07e40fa940901f948d6476953902164d4aa27c8fd289e48d47c395bb11fe3b7447a8303070a4284b0d94969dbb513cc22890111d23b7438c85fb11ee1f547bd4edd9dba23cc47b8f872b76513cb0d91352c16211cc22890111d218e4368974310aa17ec47388ff2382565c1bd954130c23ac447191e32a6a3d9c793902d22cd550647488e72c36211cadd88ff07020dec4249845120218e442a85fb2272550488c92131e4e495c87951c191ee56eca27961b108e611448088e90c725d0c91a88550bf6239c47f8dd5076e4fdc793902d24ae43cab0dd845120223a431c961aae875d0c47a91c10da223daba1d8451202513c47488550bf656ec47f8303070a4284ba195f911e55d0e01a88e6a383239ca4688f6a89f3e1c4739845120256ec47f8edd30f2513c85782f9060657a447a981923825d0c01a802b006e23cc4719015202e5914333949b2bc25c3481891f50932065487c926126215d0e47b97431dba513c8e095bb11fe57a447382f930320c0c47a82ef215e611448098791f0e44f49b797592f7e578447198150ebe0314a4d903b11e656347b480ef0faa0654988941b0b5651128e0d5bb11fe57a44739819308a2404c3c959707020dec47b91b1227a5df4bdf939b118e4dfaa27c8e72b7623fca27803511e6470447a93a92852523447b53a99dba4ea4a2751c1ab7623fc1c291c121423e1cadd88ff25663b74c3c88e7308a240481590f72bbe37840858f34a89f56ec47f944f1fb242848d68edd30f2239c38e871930323fcc47980ab013e0ed4a0091272fce554a7ecd5bb11fe0dec8d2871911e5513e7c38b4311ce51d458a91b5249e3f1cadd88ff2e863ac4471984512023b74c3c95a11ad6513cb8686571cc2194c60590d91fb2553428e8a9d14d23eecb6c8b07163a2cec8698ba511ee16448e088f51916510c368903b11d62f54a3694bd2dfe4b7459a94ef234a4b2ca3f92011b1e))) (q (ReplayFast.packedGroup 6 0x23f4b8188ed11ce1b44a46944f22e261e47c39845120256ec47f96a1269e592c7bd8851288a50bc81e939b2b2e3ac493b88e32ffa23ac6f8913f21020ee41db91a527e6513c47e91712e0623b4c3c92351b226114480906723562334ba3974528ca023419790849be323f4424970311da61e4a278d91308a2404add88ff0ca637c42d590312f7e4aac8eb57fdae0623b4c3c88fd289e3644c2289012ffa4622a17d845120248d4a3686d1289e23f4b508851288a5c0c4769879269e21244298d912b7623fc46488c721b25efca1797ff20063cb44718f130a9e16ac6f8970311da23f4c228901289e5a8446490d9285e400c4719879269e21244298f2d1e2610842a78f27246a364447395bb11fe46249cc88eb06560cb4c2983b91ebe4204890943124220d7c47957ffa85e48d436895bb11fe513cb5098451202231cbdf946d11fa2144a22970311da61e49a788e7291a45c47c38eb111c6153cbff832b2b3a14b49f99189234a23ac1bd97dcafff513cb5098451202231c47e88532e0623b4c3c92351b224e643cf97ff0b5637c2a17d70d021a4e62a36d23511fa3e1c81d8eb111c55c0e91a88fd1f0e23dcb81903b1d62238ab81d70328da50bc2d288fd02163b949a99539256623dc91a9637308a240488c9500ae0751b4a1785a5246a23f44739637289e23dca46917124021f243e79702a85f48d447e88e72c6e513c47b948d22e250bc4719681207658a490087c92e075c0ca775629ad02611448088f7246a23f4a1788e3207644640858ee526a654e495996372a03511442895012d415a06a1796812c5150be7c38eb0ac5351b491a88fd11ce58dca2788f7291a042c6c888e30a9e58a49f2871d24de59eab14d44f2b7623fc47b9845120248d47c396372c524e6c40b88e30a9e4acca178e611dca51b420b88fd1b225a8442988c70f3e13f4bff842128a613442cc859b279a36dc73b84e926d158a6471854f11fa51b4085944f1f0e3644b14967aa85f51b4a2788fd02163e1c91a96371b2250bc471854f2d024a54b14967aad03238c2a788fd28da513c47b8d91289259eaa17cf871d613b96a3692b3289e23dc91a8f872c6e23f46c89845120261e432b8ee5219650bcbfe8eb111c551b6959810b289e23f48b888e71f0e56ec47f88eb04124d4c292946d2d020f8c7e1546d97aa3e1c5a188eb297a4cc4473944f11fa45c4a3a946d27aa4acc08595bb11fe08249a98525153a5b6479c8b3921a62e9458395a10a5a29a498297bd163e2cd4a3f8ba125ce4b6c32b9845120248d447b96371dca432ca1796270b3e2eb483d92c91e7e3644a5b8e81200a54f45c98b9b25fa4bdc79e95711f8e4b7496f8c59275e3a346b58d5d2696105c67f954d25864b3c98193db25de3154b608b1525e150be47b923511fa61144808f1722321f24a175627a46a3e1c4739637289e23f49599171021608249a98657219652dc47b948d1b2261144808df126223ac49c188e32402153cb1352b3a89e56ec47f88f71f0e23f4959944922e2239c91a9637291a4804a7797b32d021f24471903b1e663c5c20b9651308a2404a4d94992fea36442d58f54aca323f447b88e7246a58dca469201270621d443c9650a56748d4a2788f711fa239cb1b948d22e24acc4798ee323494ace9599235289e56ec47f88f711fa3e1c47397b32d02238c81d949b2c6e105c6c8984512021c64a8896a129321ac4428944524ee4482771cf870216513c9599629246a56ec47f88f711fa239cbd9968111c640eca4d9637291a45c4c22841712023b8ca2288512d424f9438e98192b3a57a479683b52a1e4204a079879296e4c2c47590f923093b8e91a88fd2b7623fc7c388e72f665a04471949b2c6e513c20b8d91308a24042a78ee30f2e526435786b129f53b8eadd88ff1f0e239cbd9968111c63b8c085944f2c5248d447b87ef11fa40eca4d9637291a45c4c22841712024f9438e98192b3a57a479683b52a1e4204b6d52b3a46a513cadd88ff11ee23f47c388e72f665a04471903b293658dca46810b22e2611420b89011b224e6ca2393990a9e4f947fd871d2b3a022c796950f0b563d52bd9d23511fa56ec47f88e72c6e513c47b948d021645c420b98451202565c1c0837b23625df49cd93991ff61c6447997b3011205d4471925720763c9ca2357b391fa513cadd88ff082e23dc8b888e707020dec8d8977d246a58dcacb939b2732523438c94a511e54e6691a984512024e64a3252359f0e56ec47f88f511ce48d4bd988e3256643e402d95a7243a3bac1c28303289e23f48b88d911dd223ac7f78f8b20fe420483e98790bf623b49a9841711ee54348958f55230a6144b5484fd1e523e741d093bf278244548d88fb91c9a3e6c8b253c191ce3e1c47a805b246a569cadd88ff06060e1477488eb1fde3e2c83f8eeb289e364495990f920fa61e4476841711fa45c447b90812f66238c89591852d5213f47948f9d07424f04ad68c0d17a617ec5d68b93168651d458a91b5249e2e8c86d92db304a4b549d692cb2b42181c53497c7160e2c7459d8eb5173e41ec964922718b24ebc67f8d6b1aba61149a58131243a2404aa68c8d013e029c98795372f0e4b147d78d971f2d3ca602d95bb11fe0e14181944f11fa45c4473984512023ca46f28df520624c8c8bb879ead5323d47c395bb11fe) (q (ReplayFast.packedGroup 6 0x23dc1bd8381249a239c0c891eb2c565d44b9696eeb087364447392b12dee11d4471802f25813ec691a8d91289e429c7af92b129955c466c893e511ce3da4253973d11c604e4b8891cd297223dc47e88f5289e11d47af985f2b220672926c8f311fa1c64b97585fb0be3642b66c71911f95ade91a96b6aedf364491a88e7026e612c29287190e125dbc89d88f3006a5e147af944f11ea557ca6690d711d5513e91a944eae5f364491a88f72e5e105cb7088f5070a104c48088fd2d9a44d4c2588431092493490087d528325124bc588f32706238c87c84a71eaa5364857907f20023ec4a02940130853ec66c892032edd493691a8d912e0623dcb978413120249346a096cd1f625aac6ca88fd1092210c20b96e111ea0e14473852520363234aa68cff30964c4c89a8b1526fe3dec42988e9175a4534c398f132b4251d49ea91b52db22c1c58e8b3b2f3e3f1cae190f90b8e4ff45c98e6d268a521c8b98ba3215e23ac5ea84d709b6436c83f94bd1c0e0edc9d692db166a2e7c70b92df20f623cc62f92c92c4a5964c0991f71e7e2d0cb1d87992ede4ecca3f88e32b2a231c2c88b9b253a4914aa592fd1e06135497b8c7714d24352ae1cd912e5e104c480841711ce23f4292901b2d9a2124c25937f10a63c4c8a68f7b11d2592c42188f71dbe5b8447a83852626089489a95c3006a23cca7296252cb24ad485787992d0e41fc8fb88bb30ae3a7c8d583b91fd23e24a2a960902ce42e2ae1cd912e5e104c48084170a4a23f4c25937f10a645347bd88e9044a570c32a8631119223ac7c191ab11e656e48d255c3a46a3644b9784131202105c47388fd0a4a406cb66884930964dfc4298f13229a3dec474964b11ee3b7cb7088f5070a4c4c112976f227616442cb8f5311c640fcc2b94ef234a23ccb2c98130f3222ec3b58e9f120a46ac20c8fe92b864602c2bd2351e66385470c8f170b564c44c2b9754ae5f364491a88e711fa5b3489a88f730965cbc08c90032a7241dc87c81390276238c2538edf1086212498893c711ea5bdc7c39045246659948508dd523a65bd4179920d26fe4d3ca3688f311d20b64856520d9b2221243ea90fb10da23cc16c920d017a36ac9878f1111d240b479593f71c19411689a88fd11ce210c9e388491dbe04ec09890032a720dec9088f31208a480487d886d1c52484c816938129d223a478b977b1d8250ea822cd9103120dec47388f52dee614409c88e3094e43e49bf9045234a23a47be94cf2e4941166c8959711ea238c4799429208a46049ad87411ce541de6c888e72e5e400ca9c811911fa5b3447b984b20ee0e041bd971f1b923e0471a9383236248449008edf109223a47938dc726fe5ce442d88551e2e240482b970522364994786571f870a23d447e88f711ce00d4b8f944ca0ef364491a972f11fa5b3489a88e711ee48cc83b8035005623cc4719337094e4d14b5993c72e5623d283bd6cd2cca48ccb9790032a7204649c19201246a3644c25937f11fa44d44218849278e474c47a962d28da23a483b965b30b62404475954326e551b647e885528da5ff2b97cd91246a239c47e96cd226a23dcc2596e12e5e149447a88f3070a404c01a96652142375417e8e4b208258aca518e3527064dfca81915d11c63d4c330953927fd392e91a8d912d9a23f447385251092612c01a88f72dc223d41c28139026e238c25395c11f7e4c440cb94d91c9624041d894b4ae5f36442928d912dc2473cb9788f5215e598ab66c8e7309623dcb668035225a23cab66cd9111ce612c87b9383240245429a7cd91246a612c9bf915d22a2129c4249373269e240410597fd2d994d3e6c888551b7623a4932965b11d53fde8579001115246b2a39d2351b2223acb1e92650b7642d2952c86f11f953de91a8d911c4a3ffc7af891729ee4d12bfecd912e723832c0ad15d24024f949bf51d5a46a4d149fe85caa8db51b448053ffa8024ffca0288e9261e47548725003882e046411a55bd82f256f47188ffca2e3364491a874d0da24a228fbc8fd2eee1b4c38c91350f324dfcbf691f6a873528ca1c907ea89f1b44b2455bb8e1a5ce2b75c119046940d681a88feae571b3ca264f2f9e5e239c71a8f1530ae5cac47a80912dd623daa36c8ff076210449a458459b223a8c75290d09f0f441c6c85703a46a2a6a6c8c8e5246b23dc91a88fd11ce1b44a468d910faa23ccb81970d1f0d5c0e91a88fd2e0623b447386d1291a36443ea88f3308a51b4add88ff289e45c490090f3029a05649089003302a14b47c35845ae0623b42928f86a8db23f46c887d511e61f24a36923511ce1b44a46944f22e23c5c79991a4a00748d447e970311da56ec47f82ef2006238ca4d8f2d30f26114480854f2ffa23ac1dc92a5210251cc7fb4d91a46a23f4b8188ed11ce1b44a46944f22e261e46c895bb11fe4d3c9f2871d303257a4833970d0a4a400cace926f11c63cb4b3c903d1e4e153cbfe85ab301e173a81ed34f20ce1dfca3692350da25c0c47688fd308a240488c9445207a2144329938ea0cf23f4473934f0e3223cc91a86d1291a3e1ec2289012e0623b4c3c944f231223ac47e917111ce3e1cadd88ff20ce4694ba38e151c320dec1db8f5b1ffd603e475944f11fa45c4add88ff11ce6064af4871911e61c749f2959d301e0ee4957908125a643ca9a7d46d246a) (ReplayFast.packedGroup 6 0x36427a0c7531b214e3691a938ca0c341846c85373a46a4dcaa1cc9711b215b9e23a8d90a037406c6c854dd8eaa3642a45c7491b214f4e39e8d90a9b31d346c8527b8e8636429f6c7571b2149363a78d909d2711c46c8562d92d63642b52c46f1b213ec62568d90af3325dc6c84f238a423642a5dc5251b2148fe4b98d90a92b125c6c84e3d894e36429f9c4df1b21529e26d8d90b0ab139c6c8507d89e636428d5c4e31b215dc626e8d90a2e748d48b95347a46a4d1a81fd23526894d0e91a9342b05b135c6c854159b2204e425388e2a64b10ac2169324af9b009c6c680bca1c73644857874f0e9a438aae0d2352b813b1e91a93449cf70e14b1d5499870a526447a55e1a46a437ac2ccd9111ea201cc2c50a3ae5e4d42b6ad72f20ea1e5aa2dcd911ebe11d4a2d4fd5a8fe3f545a1968327ad3d3e4769075286b23dcc3b88fca76f0464315863911d6240420a93b6af533644bd488ff286a3d3c47b5435af5223fc42188fca6530824b7556f5a46a17442e593fd25154cd691a8d911ebe015c99a57a9af521c7447e57a991fa364491a851f2f5223dcb7a972f273a469c994943511ce1f5447980352daa428c41995e10e9242bc3cc8e7b2dc223d476397cd0b2e16448278f5311c65054c16903f120a1d9c48097ed20ca5dc2c16cd911d8e1e6478991171d7e24044b2908120dd5b566c8920111ce413c20889012daa60b447488eb28ee43e48d595b929dd50d66c888f72652147cb9788e72f524e748d396f5209e592ca1a841122a24dfc48088491192214cb6a982d11d241f4acb838106f60e141e5939b236223d4c2a9429294e4fcc4798e3d259941f691a8d9120fa5cbcb7a8411120260b4475851f2daa23a489a895d11ee239cbd4939d234e428c2cb8591209e41fca009495268a45cc7578ecd09aa3c4c91f80371ce223cc9888453089e4b040cd88e32976012c02281f502ee3c8cbcc549591d23d7c0ca9311027646c4a5554359b2223dc83e93290a3e5cbc47397a9273a469cb7a904f2f9a50d4480896522a244d442492351b225fb485795bf271a537c0ca926529a24c44c289144a86b364447b96e111ea5cbcbd497cd2146165c2c8851f273a18fc7a988e31b2248d480d904f22a24dfcb0f8849119a3c4c3cc903f0d962414a0ac44b282a135283ecd912e5e4952b7acd9111fa23dcbd4851f2dea5cbc994939d20fa23d41c290a1235a50d48a388f2a0fb23dc47388fd20fa4fce01588e3006a4fca83ecd91246a147c47b972f2f524e7492a88fd26525bd483e90f9209e4b049c18e351ebe48047b9943522a23ae4479928b228e5fa4ad14f73a26a42847b992a707025e7447456f5a46a364483e90f9215e5bd428f858527fa0e14a4a88f4a0fb364447e88f72f52413c28f907d1f625ad4473972f273a4ca4b5290f7286a23cc8a395a32206525447a56a59b2223dc47e8fb12d6a4ca4bd4851f2e5e4e74473904f20fa5a9447a962d26223dcca4a92a7213e23a41c08e92a92b364491a88e7209e42bcadf9495258200ac471562da46a3644827851f2d4a23d488e88fd11ee5ea4b97939d11ce1834b1692010faa23cc01a924cac5b48d46c8904f0a3e4474bd48fb12e5e4e7430688eb1ce223dc47e932920fa58b485790612106587c9f6562da46a364428f96b511ee239cb7a94951ebe5bdcb1688e32f0600acac856a59b2248d447e884911ee3ec4b5a93292f52147cb97939d234e239c2c8904f20fa0e14b529663278e440c91995bf24f65004a02938d29be065438e9265262258249bf94d91e624f4ab52cfb111fa23dc99497a9209e41f44198385278e48ccaf053299b22210c7a74fb19b225ea4b9790a2a49b469c47390f327064c4409d98512b725bba8a3c8e7006a451a91fc8e7006a5cbc9ce97e1247d5cbe6c892353096239cb9793e5249a5c447d888fd2652104c113822512021494b52871d0e123feca2c8dab2916537489a886f1086420480096e721f24ff4b1590df268a23d43bb943920b5537691a8d912652104c48088e711fa4934b97984b29ba3d04474548ba46a00d4857948b268a617c47a4ff5a1023fd483f56e7a652105c47b8413249a239c01a88fd2e5e5c4480096e70eee5dbc8a3d405247f5004788d1a511d15dbec25976f20b621bc2e556e79b2248d4800972f11fa4ca420b870930965a9429288f708262404473924d006a5c449c6963d11d60edc8d288e9280a2154bb794b32dcd522e91a8d91215e0f3417e82eb271a522c9878f1129a248fc05791472b054ca67d8972f249a5c44473984b2652617c9fe88f520fa499c17a8d91246a612cb97924d2e223ec499493fd20fa239c47e985f11ea3ed4b09934911ee00d429296a50e12404cb1e88eb220a0edc48091a511d2501489c976f1f593ed66c88843300243dc99b94cca4cf499c84f53299b2248d447e8fb12e5e4934b88984b0a4a437c38490c7268a23d499490af1f693ec647e8d910a4a364491a88f7070a23d41bd83812e5e4934b8888e730963ec420b972d1ebe063c0c593452c565d447538741242623a4b5b96f32cce5bbcc1c9378ae5b364491a88f72e5e4934b88838511ea3ec420b972d06f6239cc259843268a42bc75387572d6e00d4960959121ee04dc0989065262252949529643296a495c841928b11d20ec48798eb7280a50ecafe9666ae5b))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc2e39135070a412cb97939d1fca3d4c47388fd11c64c444248843032a4cdcadf8fbf22e65fb483f8ecd1202451c8c491c911e6072ca8c951ca09723b4825935111da54f42e4931f2abe0e148b98f5f032a04dc473555fa096557c2e288f711fa2124a7e88e90826240420b953d203651249bf964b10a6233493294d30f3223ac1dc965927ce5fc2a7ec8fd28925ca2aafc5bf0b92171447e96cd2a1223cc47588e72622557a9b5c8eb034a4e8c987818126d61794858815b11cd4c7e47688fd1086212420b84131202412c1c285c52a7a17242df85c7226a4c7c800907f215e53f476c95071cd33a8c73494d328a14c7e1c2953d0b924c7c8b98f5f032a04dc473531f91da4c7c09b88e6a63f0e1498f88e3082623f4424951311d6507ca9e85c90b8e065499b8fbf1d9a3fec737918111e6239ca70982ea0970e14a9e85c9226a54e48258e5f082623f40ca920f1092210c7af95bf22e641fc80081ef2a2623aa72fd04b070a54f42e492331f7e0652825c13711cd507e2e285bf109248927fdc41311fa2124a7a5519a3023caca8c57238b164f1cb7388f49b2323fcb2191350b9254f488288eb0b7e42d46c89722a20b441485388f49b2323f4424926510b217143e4987f91fa54249bf54c1a9825874c3f8d90a98323fca6084172c395306b0e8cff2ce235ac47f8b1511ce5ad460684131a8223f46ae8901298255349a995391ff6507ca3a8209236a23ac5e995ad2d064f549798b392db23f1c5838b1d1d6a2cd45d292dd259647cc5d690db25b660948258a692b424c14bde8fd5174241ec964922718b24ebc72f97991d323a1c47994ed17262e6c97e857f234a4bdca4195792c6e36cc3cf92012d5a5e2c8744e8791fa1f5474354eda9da23caba0c8fd0da251246d954edace223fc20989012d6a239c9a995391ad63feca76941f0412412c72f97991d32084409b96e92dda5d04985962b1b660d8412f81cb05a6098c0ab86d1251a23d4aa8c2eb2aa1397eb5a8c0d11d624048f9904b14d255346ae8d41298233fc6ed901b305623cc63090b3214e23d4646987d0afe435ca66587d91ce00d45e98b1528ea46d4475968325e62ce4ad693d52db22c1c58e8eb5174a2eb486d92db304a3f1c96e92cb166a568498297bd1faa2e8483d92c9244e31649d795ab2ada4692825c8fd1e46181c8a8904b1066617445d8798a83f23fc209890123e623a27fdd6b512024d4ca9c88fd0e263fec475820911d221548109319283d3fee47e871312025ad47fd88e9283e21542fd93189ff7239c38c88f3006a51647fd8f690e261c24c3e8e5f21f240ac2e688730b4e5902b38c8ff11ce5ad4b0e841311fa4d4ca9c967111d208244758dbf1d521c2438c94591ff621bc43b964111e607442d391012c5536feb0e841311fa2404b5a93532a7223a410488eb108e21246df897f2d424c4c9018829112a225c9c787632a5936fe424884711d654e4480885110a644246df8897284136fe429885111d63c4c42385a7221159c6b5a88ff2c3a23f4209890126a62154b3881d503b2239c47e977d28b25a82b38c8ff2c3a5ad49a995390826240447e885511ce25e42fd88471092507cb94920128325df44199671270640b46df8f670b7e050479995691e29507e2fd890110aa239c384871928b23fecbbd88f301664404c0b9376ace317ec4808855240220a4b38941f2c5d3646c3b88fca227444c6c854cfa99e364291ad2353101495692a8d90ae075c0c928518da31a3642a7ed23529f941a691a9068a9ab48d4a6a50d9a1b2364299bd3371b214ac69588d909e933d246c855cba46a572c6c8582bb0563642bb2d7651b2161f691a987ca29b45346c854eda46a53b28e1d1c31b215f66b8197d8ab6756cc6c854c7a46a531a716d2351c59592691a9648a137426c6c854d1a9a23642733d2351ccd5bdeb7b8d90a26748d489956f9a46a5be2c33d8671b2161eec3d8d90b0bb61746c84e9f9d3e3642a47d235291d3d766c897031eb95476a8e8d90ad873644b8196c2ac1f5c0cb0757c59b225c0cbe25847a46a611a7cad2351f294e8e9d18d90b0e761cc6c856e1adc23642b8bd7171b2160f6c1e8d909e0b3c146c84e099c123642b09d09b1b2155feabf8d90af7b5c0cbde4fc1ae063f02b6cd7032db160eeb81983aa1935c0c86456a3ad4636427decfbd1b215cd691a97349c1b38346c854f9a9f23642853d235214d579e91a95e69eef3ddc6c84eafa46a3abab9ed73d1b2136a66d48d90ab7f56fc6c85107a20e3642b84d7091b2144268848d90adf748d4b7d564fa46a593a80ed01d1b215ab691a96acab6348d4ad850d7a46a435a7dac4a71b2158f691a963caa5b54b46c85345a46a4d12ad6d5ad1b21540e91a9502ab8b48d4ae25559aab23642ab2d2352ac953c691a94f0a9a7534c6c85513aa263642a2ed45d1b2154c6a988d90a90b48d4a425509aa123642a6dd23529b54baeb8192eaa5e35c0c9784fcbae063f2a97cd70325f14a2e91a928aa6374c6c6c850f7a1ee3642944d23525114a8e9518d90a4cb49946c84fbf9f7e3642878d0f11b213d8e7b18d90a26348d48985117a22e364288ed2352239444691a9110a1bf48d486f50d1a1a23642933d09b1b21430691a90c0a17b48d485e50b3a166364285bd235216d425e84b8d90ab0711b46c8576f88d6) (ReplayFast.packedGroup 6 0x5ad494393512a721724c3090a711ea212442385bf11ce53e481f90af27a63644a7a92251d46082474f5287a20e54f42e2904b11fa210c47f88f72c4a23cca249286ac4b5b34b125287a20e54f42e2904b11fa210c47f88e7082624042e490a711ea212442385bf29f245cc94388eb28de61fa943d53d0b92441c80885c5209623f442188ff11ee239c85388f5250e53e481f93d322e65384b8e859512f2104c48096710442212442385bf2fe24f9443787092d6e1e1cb3c917f288e60b4a538f272612534c474855d26e9534e473803529a60ee41db930f259a071405f57f1aa7a172488390110b8a412c47e884311fe239c85388f529f240fc9e991732e3a104c4809671044221249bf97292c96214c47497f10772534a808d1072a7a172480890a711ea171482588fd108623fc42488470b7e44d4ba68dbd1d96104c110962511ee2404479901b2e3a52bc9bf97292c96214ca3797f11e260bac1dc8ff51cd223248fe54af91fa512447b4ecba20e54f42e490a711ea23f476594af20da23cca7c88e6a0db1f5447b54af91fa171488385c92a7a210c47f904b20223b2cb5288e3295e3d7c85388f5226a440c6de884926fe457483688eb220a0ee44808f7b2fe25aecc38506d870a48cca6f963c9b7b5d34883953d0b92429c47a85c511fa210c47f8849108e16fc2e3886f0e3223cc6de8ecb29f2239a6dec71911e6429c47a971d0e12412c2098221120236f4836903f22e64f4c3bb87872a12534cb3c917b11d6400473783b926d6416a836c8f50e3223ccb5294cc9b7b1c64479970b214e23d46de94f911cd36f6474871911e65adc9ba88e72622605aba6d1072a7a172485388f50b8a412c47e884311fe211c89a974d10ea1c2438c931511e6238cb8596a52b8236f48368ecb21ae1e1c0e2841311d623dc8bf929512024464acb8f2720fe0edca94574da20e54f42e49011214e23d494388fd108623fc42488470b8a412c2df91352e9a104cb12890111e65c2ca4c90bb29fa5ba49bf8f7b2c9651bcb03969aa9fb412c47b94fd11d15a6e47e904b11ee5894479970b2e3a104c48096e92d364dfc17583b9119247f47fa50bb91fa412c47f88f72c4a23ccb859499214e23d4b8e84131202406c98990bb2212445c792969b077239a64808e6922e65a94a6651179202406c47e8f13222e40c4429938f104e4dfaa4cd04b11fe104c48093132a7242ec1049109a21257fc7519499292542ee82588f711d242ecb94574da20e54f42e2904b046a54e4ba6934ca02354f42e29107209623f442188ff108e17242df85c7226a105c808900302326184841909f2a72565cb3897d311ee3c7ca0195ff0412477c81993f69e3f21d478f9294ace359c447b528791fa1c74943953d0b8a441c8258e592a725ea447e884311fe4dfcb749350afa723fc80897d32e453b2e89a90e3207d5ba682596252dd223ca85dc8e7026e3d2aa7cd6a511c6024409f94f8a50f54f42e29107209623f442188ff1092211c2e4913510de21b494388e921763b2cc30901ca50f23f4436886f1cb2210c47f8849108e54f42e29107209617242df9135250e51bc48084132a7a17148838e59209654e4bd49350a8df21444299108a50f5ea4943904b0bd24574a9c81a5229623fc20b84132c4a23dc48088f3214e233446488f50f3a42bca37971d261e53041dc91fd20fd3966bd4953d0b8a441c82588fd1086172489a8e59246e23ac8ad915d1d9623a40d2946f26a53b2e42a91051201456e8ad8e592f524d428add53d0b8a441c82588fd108623fc47b871d26fe589447988e7006a04dc7a5586191fe44d4c3052379cb254f42e2910711fa210c47f8849108e17242df9135246e456c7659861a412618447a96e7207d3b2e47f904b11fa104c47b89010e3a3b2c9bf861b20d2239c471813f28ed456e47f88fd2096456c38e9642a2b75ea49a85237a09623f489a923722b64414480885110a641649328628ac87104c98990592a2618a28adc8ff226a400430d938d223a42bc47a838520fd48de47e886d11fe412c89a92371d96456cb215237a16a57fc42c9264ac8744d4c3096432c7a4044a6f4e59aa7a1714883904b11fa210c47f8849108e17242df91351cb248dc8ef88eb1d965524480938d0826618291bc8fd209648dc475820b2506481c4638900a46f23fc47e904b2a924e3488e90b5215e23d40f8838520fd55268d5977124ca552442989009cb354f42e29107209623f44218849108e17242df91351cb223ac91b821312023b2c85a95ff23f64994778961e9d9723ac47f900123e25dc4932870f293240fca4996e7082e440c47a549991fe4004857986120fe105ca4c51f191d645cc9cf85750ada3fb482c523791d623a491b91f1097a3834765963c9cb354f42e29107209623f442485c90b7e082c104890111d248dc72c84b723e212f4814964f2ede560c98488f6a09723b4b5a8fe4a20f441c47f884311f9441e883904b11ea54f4b978f731e565414a8888fc9e5754f47b985c9207e3d7c80f88f29ee7412ca6c88f4a20f1724a9e904b11ea447447b85c50b7e171c89a88ed273a23f48d388e7108640d49889107258238d47af95bf1ee640fc8b8841112024624b6991c92b7223a40e591a5012254744798f2b230239bc830504ba09623fc42188fca09723dc2e2953d0b92)) (q (ReplayFast.packedGroup 6 0x4a8c6d288fca54723f4951970d11ce00a4c3c91c911ea5cfca9f8db12df25cd442188e321ee4cd49604db1805261e447f972f1bde4e746d891472f0a23daa9fc8e71ed25054a9f80beaf0b239cc3c9785270643cc0ae9198af0b61e4b97939d24020d7cc20919920fa56fcbc252a391ce00a4c3c91c911ea02ec9518e632b3e5f3447490f311fa0d7c1b088f7206a3e0490a94cf26224194475985120fa3ff41db8e0aa393472447e80291b4a239cb9788ff309623f4a5c884321ee4e0c47b9201253e5d7ab3bc8ff108659da6d2c8e91b4a61bab49d71723a9553ea6893a0aebf621c47e88ff10865d7c7bf93411d72553cb499008a393239c01494b911fa47246d288e711ee0d841af92010052621c47388fd2f52369c6d18d9f1b3a372409b90072a7a3e049f292991b1a487cbe680bf12025c34b9d81c11b625f3a6e4d88711ce23f46d38da31b3e36746e48f8124860df4c4485d1108623fc70488eb2eca3ffac44c37d310e23f4bd498510b3a62242dc91511d7250b4b7a970d2f996226c0098889b93621c87c94cf1b91369647397a90052369c6d18d9f1b3a3694474923d231658ac87c8137282a3d54c28987921624454b9d9815017947268e4986f11d152e67b48e3d282a52e28e4d6ed0052472447e5559aab24512c44c8ff30f26224adc51c9b0f2239c879938302ba43e4a6794151b934c44b04980130a223fcadc9889a34e4c6a92ed1c7297623f447b97a92e5e239c09b925d11c602440159889214a54f46f78f8120964e746e48f532282532c0cd91a72392593447a8d930096374c480915d20761044a8a8d8d039e5b2c47494051fd5497692e88f7026e3ed499b8ec7215e41f44748f492d6a54744798e1720e6431c83f551d91fa23dc09b8fb5266e3b1c857907d1e925ad40cd951d2f46410aa8ec8eb02fe5472821c8fd1f6a3b1c8b98ecd2ee2410c803551d91d223ac0d2951c9e933d2409b8fb511fa23dc1c2838106f60f8c95888f520fa3b1c47491b127e23e04bbe88f32c8e00ac3678667264e572a7a4c1371f6a23f447b8f49070a0e041bd92b111ea45cc763903b27da3d0485792a711d246c46f485970b224fc47e9977d11e61b3c8894de991fa5cbc6f74f49826e3ed48718f491d8d3f4e47b907d11d223ac0d28fd32a3b5cbca5d951d30f24e72a8ec8e91c2e23cca9e90a51ed2024447194bb266e45cc04b88eb234e54746f4968922ba61e4afc525d91fa5cbc6f75259a4b2239ca1f90c6a74f4e9c330972f2d6623fabf4d7e924ba44d4b97987911fa462448090fd0822239cbd496e311d2212447a93952f46536436896fb291a238c71a91bd20be48441939547223a4994a84987f1d7e46329cad4152dee3a8c988511da4ba44d488e8f690b765cf4a8a93952ca64004ad157e9b0f25cbc92e9189226a240420893c6b08344d4c2097e8a00f61e4a9e91509fab42bc17a96fb11e94eee9dd8fd49c1318acb9798871c1146f601591bca693239c881934911ea0e041bd96fb2dde401a83ec8e71c7e23f4c43884321ee41f4480908f07ca5da283ec8fd2f464a62847d88711ce23f471f884321ee5cbc847838507020dec47a93ed20fa52ec9ce96fb2dde4a8283ed8872e5e52ecb71508fb10e23f471f884321ee553cb97954711d65b8c847862b0b3a41f4b5a983f116e4dec0cd85692d2541f6454907d24515da647e972f08225d940ca8f5f1f9a40ec47a583fa0020fe26eece3d1bba60fcbb44e3fae5e621c71f88eb29765b8a71fce3f1d520e1447a88e71dbe5054b7b95e09d535cbcc4392669dbf5ad471f8edf070a23d41bd83812b2e23f4a65903b254e5c343298ea907621044ad14ea991fa5e8c4739887120221548af937f1d524f9495196eb2c8e00d401588f320f2517488c56eba7ca239cbd498871f025baca5f959327023af4bbd52a791fa5cbcc43939d2da6240420892a6a07752eca274edf91fa1f3c71f838511ea0dec1c095972e5e621c42393191dbe40ec94c915d11c624041d895a3082261eca5d97650da25364b2488e727363d7cb7b802b2fde3cbc1c897f329b538fea5d8e3ea47348e447156eb9f02077405e4e3fae5e621c9ce940520fd3836bde93d6ad7b23f43e496bca37f169c7ca51d3908e23f288bcda926e536d647e885d0e124dfa8b4d88724b24edc7f25071826e471c838527b91fe49ec8b44e03a34e4c3c47494051c0636d2a8fce3d11c54d9670c88eb2b723ffcc2894152621382e7059364a0834e74306938c9d474e743069172a8e745c447a54cb9ebe4cdca655169911e4742800d00122d223faa7ac84311fe25fc424913529ea48043ea88e711e600d4a398ea3208251dc87d814d02b24844919951f222e1e5c109883324b24d42a8fd51f23a623d4b7b96fb207e238c82791bea0831f5447988e711d623a4a679040a8e7210c47f8849226a51cc70690af246623a48418e3f1c5153d642188ff12fe21249bf94f52dd651cc74f923320c20e1447a56eb90a6217448088e904265baaa7ac97f109244d4a7a90e329bd53d6a398e9f27a63c4aac4cea31d422174ac494f4aa7b16fc2e4953d0b8a441c82588fd108e210c80896b5250e61849a89539214e23cc38c88f7300a1f549bf91df1dea57fa853c8f7220e54f42e490a711ea364447394f922e53646a9e85c5220e412c47e88432022) (q (ReplayFast.packedGroup 6 0x61e4bd488fd11ce52ecb6896fb2312238c4758139005646f471a905f24223ffc193832f1c2a42847f951db9d2638f49b95859882e104c48096d19d423a948308e9d0da2566a76bc8ff1eee210c47e539fa73e3b5c7508ea520c25b4447b523f963a2c7c58994752f794e7e9cf96e71d423a94830934729764dcc91f8e3d11c65c3447b88070da2616447b88ed1e5a530494a91db0d1a4f94c34539fadce3a8475290611e5a4d1c9b9970d209e38f447191bd11cd5b46b7388070da24762ab0c59d214654e4ab096d10426082448090b51112400447f972f269a5c34bb188f5273e5a2c857838523594e7e85195390b3a5584b688209216a084c4808889273e15c491a85fb11f955862b29560ada35b442fd88fcada3167485196d10aa2238c807855321f2239ca9c802b1f02612c42d88fcada3239c2ce90a32a723f3471e973d11c65b4487a8fb11d8a549c09c8f80a1eb1674a9c90f50c52240482c958710c247eab68c59d214654e4b6890b503e207b47908fcd1c7a238c7b488e72cfa2134826813f214a5a8ab68cfcd1c7a238c8518fb1246a2134444904d12025b4475e920121d93c8647f972f269a5c34bb188f5220644d47904ebd9d7a3aec8665235a00223fcb97934d2e1a5d8c91a4fb1a0023f347d89495214642cca7588ff2e5e4d34b86948f246b23d49048f2122053f362ce8fcd24d55586a9c8629273e2254ab050a3a6a261e485188ff246a412c7a7884311f9428e91a93512d6a428cc3c8fe4a46b52ec9a8564d9d3a3a6c85985d0a4a738f4929584b83aa57eaa51d1bd11c5384e70a8e132c12528aaecc41708265b34b2c962512025a848bf97992bb153cea9e8b92aa0b54f47a7925d2a093b367669172a22f61442dd91169f9b54f42eb557faa4e056c47452e9a0f64ba45d58b9b2b425f14a3f514b91d2028c10c914aab6748049c14f779eee3d3c476987911ce43dcad9819511fe23dcabf8fcd11e93d3e7a794f311ee612cb2688eb246a046447f9435046a082c4809539265223a4b4a9371253220bc9d35329a86a4ca2ad9d5972b653d3ebd488ed246a23fca1a9074ac9b48d447f964d2f523d3ab26d64d211a3dfc7bb88e7026e23dca7988fd2f4655fc47a927b309644bcbb08eb911c654c4b59508da1b25936a7998791efe5934846923511fe4934191832f2dba4742846cf7f11ce04dc47b94f311fa5e8c8a89235211a23fc80588e3249a52ecab253afa75e4eccadb8c56ad6723fcb5992589eff48d47bf88fd29ba542c480967f24f6465c474859d0ba238f485988e31d724804bc5519791da04648cb567f91da17ecb3f54dda49a23fa7bfd4bb11fa61e493d88ff1efe537478085cb2b9e43e478998791d7248049c1941911ed3c06c3c927b1c7a42cc4718eb924025e2a7bfd87924f647447bf9495216661e493d88ff1e021c34b4b88f69eff4e3430c85d09e033c049b8987911fe3dfca1e8ee724023c5c9a088e72e7a43dc9c15235a46a23b4c3c909b246a23b4a5d95b311fe3f94b1690c7287e239ab16d23511da52ec7f2909b11fa56ccacb88ff1eee58b48c7883111ed58b67af962d24c6065284dd23511da52ecad9959711fe49348e89879213654bc7d894952f1220c447b552fb0f2431c9fe85caa46b48d4a5d88ff249a474447e952f22ae1c64479901f2b8a36bc9a3501f9eee3d7c80f5157aa5e48d48ab88f6aa5f23f491a94bb309656ccacb88ff249a4754a9787192e2223ca91ad23529e554be47f924d1f6238f4a4a952f11c64124b50523591fa23fc9268f012b66413c91a8f5f1ee2574c82e86071dda3a04b8a8f169ee323dc7b888e6abdb3ec4a4a91e4b01b6034ad088e8ad0f5a1caf6548fadce523a8a6c79d0ec645342e585d5271a21247389492a98b54e41058209298a59baae9c6072ba54b8e96492e317aa4bf49dd8b9aaec75b9ca6c9346b10f23b4a5d8fe4a393472447b4f1991c6015c9c556df9f765b6458397c5163a2cec9ec8fd72dbd425e38c90969e0b0c4c78251c9a39223cc47e87d51e32029c47498872ec623f478c80a711d2472447991352a2a5e34c1e94bb11fe5394857907caf1b23f478c80a711d2472447987d52a2a44d404e80a92f1a3dfc47f551591fa472438c88f2af1b5e3483e4f1991ce61e478c9495239223ccbd480271e323da4a5d95152f853c66a5d88fd004e472447987d51e3223a40ab96d31f0a23fcb97939d1f02469c8584f8591fa210c7c285d122ba464ab69c8e902ae009c09b8f809e3323f401391c911e61f5478c96d32ebe3abc09b81571f015b4e47e87d52e5e5b4c7f2939d2dc624042c88597234e18dca0288eb308241f485795bf271a40fca728e5d08223f5417a890511c623d436391412f06565c1c083ed273656f49a44eafa39223cc47e80271d5e1f54add88ff2ebe59dc09b88f5227645a4b5a8f8102be44349db92c126f23efca6e90f0a2774934a72510d804e44349608f5f218d3abe47e87d51d5e23fcbaf9677026e23d489d85e71086593289dd13b25825a547df4eaf91fa1f54add972f24ba5b4c886939d2dc6469c2ed85e7280a23acc208f550ba24c447c2907d1d5e4ff485783e32b7e565c1c0942926920674ade9244a16342c4c289310a3c7478c9ae95f111c53696c3c837b26c947268e488f51b4a5ea49514da5a7ca0b64b7088f6a547) (ReplayFast.packedGroup 6 0x6114b2098291b6a57ecbbe581d8bf65d94476939f0826240442a93190a96161cc0e8fed201d46ae2ce85fb273e5d9447690a32ac23d8c8d595092cca41342e890f921665e8c6da5665aa723754b3281f129e9544e9cf884710925994a8994212169417638e8f632a724e7c10996d120ba5994a7a505d8c0e413c82e91d53056522c8df5765a73e5cbcbb25425a73e50948f5970d21464d34b0e972f234e545aa12c41711da5ad4c3c9424a3d74e7c8f5841711da5ad46f751eba14641d48d391eaa4ab4e7c92a97a9082e41d2947c803251d3f36b5290d6ac27584c871573391ce39ec47184132e5e4d44b99821311d623a47e690e30b3a17ecab94fcd91ce104cb979351042623a4b9988eb1cf6238c1c28e3d0bf64d149fe8fccad3f5364b4f54f9adce53e447a5613a26a4df2ad7c8fd0e325a829a1d34311da52ecad7961330b24d0c476951f30f223d474e8ea11d4a4e748d388e7006a52e48d28e151f2a3692a8fc8f3268623b4c3c88fd2b5e23d4c2c838524ce52ec38c951f11ee52ec9e986d322821e84c2788e2a68723f49a193d319fe6164b978c0d2c2656bc47a838516863234b9093d52db23a9474e961511ce2c54a3a8e7b1f922c1c471924f163a38f47e38b3b21a62e94b70987708262404b18903114d25964ad088f318c24c14be280352f7a51fc8d28ba11eae55b4973960f25ca4b849659825275e54ccae68f6f11d62f4cad591ab112e5f5c5d65533b0b25cbcad788f51ebe54cc4758209076e05fc9a993a12e1a6152a99d1ab2a655b86b0998592b5e23d473d88e31c7a4f4cb688f632dc14d0ec2c972f082e41d2c2ad8552685547e7af80572a3e3b32c2cd39f11f93b4eacb8831032a1e6ca0a8ed32719584eb0988fd30b24e7c20b84132d162402c2cd0a3273e6164109890102325a2eb459858a73f4e7c47f5859b0b246ac79693d32a223d64471971311e6616447e96132cfa5cbc8de89010826084c9aa567d91fe59f47de51bd9e5a61648d593d32a22239c7ac88e3237a3a74752903120c223da7acce3d1eb15a2e74e8ea520624f4cb099859235656bc47a8ea12e1a5a2c7f28f9522621e74ae38f5f11e63da447193e505fa091ca15802d235e3714ab1561391da61e4b5a9612b0b3616447696b530f2584ac2cc8eb04126164b97900311c638f4b528ecd2e1a4d4a801d0031c7a5a9476688eb1dae6162801c8eb30b23b5c475820930b2400c84b93d320be5cbc47e95af11ea3cb474e8ea520364f9438c916b11e608eca40890120621e6cb2b911f215638cc1db930f1ed2024c8b680b1271a38149d1925711cd4e8e475820903664e8c6e381e8a61f56bc47a823b1e5a02fc98782fd30da0f249a84e3391fa23ac10498592006406c38c93e52b5e23d4479823b20be4f4c74e8ea529022404818879b2cae447c8558e331e5a425c8b581052a8a02fc98780a705fa50ac6e698552d163d7ca2d8dc11c8137364758dcd27423c540c38e42aa8b56bc47a88fd11d60824c2c900320361c64479823b20be4f949e98e9d1d4a520448090310f36595c8558f2d212e45ac08281151d423da4aa2916d1d9a4e341278f5f29a245149d081b51eaa43e42bc85530b064e2c4738d972316422aa40c8eb30b25cbcb99501b91d60824c2c90032e5e406cb998900a12f4f4c47e8f230e3a5444769879c9d9b3b3481f505f8056239aab1ce412cae1e6a720d0ab1c82558a76bd72f04125c349a95511a09e3c8c9c6585991fa23fc4218f769fcb5c3438c901aa0c31c64369879eac631c74791901aad8b5b1448055c79d3a3a9481893d323563cb4750901b1f2a44c4ae393e50e3a3da447188f3005a58c2b62c6412d895966b6696590f3d613e76991309eb35a947ac56d1ae5e08249a85877882623f46ae88f7269635ac42198769eb346ac9b956c7908622dab1cc37b2c7156bead796c711da469c86c5713805a5c4c7ac56c7ab5e084c48096c72e5e23dcb6888e6ad8f5b1c47f880111ed5b1ead78fbd2d8e613c47555afab5e41829cfc8431eed418647f8f77108623f2ad7d5af1d423a94830939f11da52ecb7d88e311da015cc3c8385310e450447b539fa73e5cbc9a8539fa73e3f94b9788f730b25c349a94fe591da56bc47b94bb11da61e41c28ea11d4a4184b7d8fe51ea6238a9cfc8ff1eee210c47e55af91fa3a8475290612b5e5c349cf96fb11c54e7e47381391d423a9483095af2e1a4e7ca888ed720be240484b8f2d023224f401588ed1f024e0c71a98792f525204b2980bf1ed245b491d963d074a49e47f5565392025c34a40893d1e5a4c3cb2981db06461c647228d8f2f3a388cc3656e1ac7a23aa84bc4112a214e7e479802d273e3b5c82f890111da104c1099350a73f23ccad7905f273e3b5c84b970d2dc25ea4c3c890129023a747508ea511ce04e48d2962b1c2a0dec9b2925f290a06647b497df208d425e76b905f12024e7c20888f720763d7cac056e191ee4f9449e96e0ab5f23dcad78ea11d4a418479697a9212e52ecb7d94a311cd425ebd490972dc240ec47993e51d263d6447155afa0be2404ad78ed6ac7b3a74750963ca0bf417c76b88f711ce5b464768ea11d4a41847968e9d2da25c349a69353082e082447590311e461b448d5879f23b64f9491c56d191da616483a96d0a0bf23dc9cf8ed71d423a948308f2d2e5e)))) (q (q (ReplayFast.packedGroup 6 0x60945cd93d72ae24ebc97e93031fa25b0c9ed948318aa4c6ca5d88ed30f24e7482091891d461844915943917a65aac6469406a63723b4c3c8cff29764c6c30597e8afc323dc9a888ed24ba43e4473941530f243dc83293110272238cbd48a692fc237f45d695a128ea60046b58d5d269624045c990a3162a38c41c293c72cc648cc17e94bb1e9646248994e31a6a223b4473941511ea5bdc86f51b191ce614409d95b929de58248d88e31295537f69a18901109223b4c3c98011bfa177c2f08e3f1f5a43448579139271e3adcb5e920927f649246ee57e191da240447494bb2fc14d46b97935111ee239cb978f6320ea5b444759575205a04dca6590e2ad8b24049a1875f112e5b1447450e3a38e45c487188f5268a5394a6688f2a05b5b44475957511ce5cbc83a8f6311ee40b4bf288550bf62404a679733299651cabf2d02d21465b44475957516862c54ad693d52db23f249278fc717a62e4c5d192dd2596239cb9790751ec654e447b8d5d11d22eb49a194750426436c583890125b62c74bf2982516763ad44798c61275e2e7c01a907b234a4b2470a8e1d1eae0dec9138b352a2651fcaf68b9b10e64bf4c2e92f72c6e520c47a8c8d27de35ac444924d26b25b1a816d6d111d640b44738f632a725a84ad787092a1223cc01a8f0d11d24d0c8d2967921660deca7c93fd22e53c3647588f711ce17ec2ce9319299e3c34c258f80ada340b4473953911ee082cb6891df11d25a8438487190e2623cc01a902120464c648af977b226a4ddcc0b813b026252fc879835f24ae4844b804ec791ce04dc47b8ec7207e532a816c8f70f9e54e447397a32efa04ecb7688eb04165b448ef9021120223a48169119218a52fca62938eaddb239c47b97a3282a43e490087d511e65bb4a0c87cf0f9259ec7aa8f170b3a3ccc78854f9a92a3d542d085a711d25b4447557e591fa1c643ea86d32d4261763cc88551176233447496d130b93f3647e85a70b3a16944748f1726862144b3c96a0ae035c0447f577f91d204eca0a93112efe52aab9ec8e72e7a4d0c9c18fcd21655a4e92e987929765014b4955b3ae7a61e487b9343216656cc75c548b8e26522c42297e4a07f40fca7294f911e5533671e94cca147302cb978c0caec71c2438990bca45f568491788e8aaeb55d447b4fcda4023ae27a5c8ed2d6a61e4c435575aeca23b4aba8f631e963f34bb190a3284a41d4a2496e711ea570474d9539249a584c47f9589070a3fda7a5d7632eca23b4aba90a32a723d8ca1288e3028a3d2c9dc86d320ea0244b73913b239e619c3cc88f511fe584c02b8385214a3afc0cf8ff7264249942b38628a7735d9447694252aea3d8c4799075299a5b9c47a5763aeca23b4aba8f63284a1c64384950911e63f34bb193b8aaeb5094aba96cd0e1223cca6095611f9a4ee2a60d76511da5094aba94492e1a5e643c794c1262a4a5447185891eb238b2abad76511da5094a9e957512025414ba088f32f2e5e647435741aeca23b4a12953d2aea2404ba08db31e46181cb5c8fcc9b675d04b52976511da5094a9e957512024e7c8f988e926865414a2491951f9a5c34bcc88e72dda53049a990bd1b6604dc74c83611eea0844aab97092cae58ac98588f5214a5a1c0ab82d32aa24a32ba0d76511da5094a9e957512025414a6688f529b25d02b73d6e7289d3d2e3ea8f4b2e6e239a6e5c8e30476372c78c555791ce3a64aab92971f015096a128f23209e181cbfc942524aa45bcb20976511da41748515425a2de59049cf976511da3034534942519fe530cab088f5191a61fc85191ab2da254e4109951312024a3caa68d6b1aba5e5c9a588f318c261f2c3fd4c32eca23b4b209343273e104c480987f2ff238f492388e324025e2abfcd76511da59049a1916f273e104c48095ed1092211cbfc8da122324c4c78b88952216169cbb88fb2a21724047899031221557b6af691d52b9e522c8f2587faeca23b4b20939f284a530cb1288f330fe08249a98115020a318420989012a9a61dcab08c8d11ea3034b4195ad27aa5b64ad08a69260a3f047a692f3247e2cec75a8ba517264b545cf92e725ca4b2c67f85fb12fe239c58a8bad28ea00d483d97bd234a52e497092e31e6655b4bfc9825244e4ebcab89703276a320c98097a11a063edc97f8c7f18d2314c6248c4704a6403c6d096a12a42421a6d0c7090e2654248df8fb3a2e616147aa500fa2ba214c4288fcd201e3ecc6d09802ac4b104c480979712fe5892c3fd76511da4e7c20989012a9a61dca619561191a23d4a128cff14d25904606987f0bf625fcc3e979718c161febb288ed273e104c480954d30ee530cab08c8d11ea509467f8a692c823034b128c6111ce61f401a859d10aa533c32094b926325e8cc3f91f0a48f52548599679248d530ebb288ed2e1a5304a1297991ec64e7ca618901181a59045348cff26a661dc104954d236e23d464690cb2bca23ccb858c6111ce52e4c3e85fb303a49aaaf2d39f2bb25b344bf8e86a1971f54bbe88f318c20754c3e51b78da23dd48db90cb2bca44647b497f8a2df4e7cbb288ed070a064447a95612e1a5304bd1916eaac35b9ca12944eac834e7cbb288ed11d25904ab091ab1ec654241c288f529b21b44b6a564191d25d9447696410af66072b20c8e90bf64e7c209890110aa4c6432090c50b3a) (q (ReplayFast.packedGroup 6 0x52f4bbb86070bf6408453488e9175a4d4c9a194752b425c348da97c525e62ce47eb8fc7174a436c97292cb2892491c8ae87130e121c64b3c987311e64c14a8d97bd02fe5eb45d0907b25c260949d795b92aea4994c319172ab7343641db817f17aa56e49d092c9034a4fcc9138b9317364bf497b94832af253649c6515db0f252ec86c88fd273e4d44209890111d24d0c92394bd162a239ca3a91b525e62ce4ad097c51fae2e947e38bad21b64b9496593532e1a553420b8cff30ee23dca90937d2d3e457447a8c8d29ae2e4c5cf907b25c260949d791871eba3d545a1985122fa45546ed9575029a02d447995b9236254a28c3d4bb022a041447488e718ee31d4ab6827f04ea461c8c590e5255202d491e960929de05dc7179306a9af23a40d294d720e13d5686c95a111ce51d467f8b1511fa2e4c5cf907b25c260949d78f5d1686376c4798f551f56546aa24d8792976436447e88e726a65c3430385fb11d25684a3a8115020a2eb4534939f26a2104c480954d082e33fcc3b88f7162a480443c96ed2f465df4a2494192f1661bcb4f8bd52362054c5c988e311ea323496d92532b1660945a193af1eb95ddec3c94bb11fa239c9cf9351082623dcbbb88f321ee5c349a9953923be082401a931922be41bc47490fb0e261c243bf977b2876612a87bd4bb11ee23f4bbb88f3273e4d442098901082e43dc8a88eb9253223a49a1951b248e0edcb7a8ec7238e42bc7fa50f791ee5ddc479920111ce00d487b9382a88b1b44a2250d9b0f23032a5dc8ed30f361e4a5d88f6afd723ac5ea94bd2fd5546ea8d88e6a97752ec86c88ff2e5e4e7447e925d11e61c643ea937f234e457436988fd0e323ddc42494bb29ca1e8475f88cd1202104418996d7280a0ec447488eb268644428d3d0d911fe23f492e88f30faa1c649bf915d18be3ddc42494bb2e5e4e748d38d5d214635acc438b1511ce5ad45a194f325aa44d4bd48a69239242bc9e994d920fa603447a8c8d11d22eb47dd838528ea5b648da97c5160e493cb6f947f163a2e8c9138b9b1676436c97e90d325ca5b0c5cf92cb29064ba4c3592e1304a4ebcab88fd1190a4c048c488eb17aa52f484097ed1ea647dca00890126963c74bbf8dbb033661cc78981f502ee56548a5958b25d64bc463f92d8a3133ddc89a90d911fe42bca6c88f5070a52ecb9791892fda2402938c8f30faa1b4c38c9271264a3b0c8df8f54a4bb436447f8f7711fa52ecb97939d24ba42bca6c88f5070a451c840525da4ba480486c88ff1eee23f442494bb2e5e4e748d3988711ce5ad489a91d3231218ac480914711d24d0c888870929be3f8420895a306425b5a8e9c36106be480401a8f7711fa21248e994bb226a23ac6d294f71ffa582478a9597070a5fbc79388f51ebe1b44b7d903b21be4d1c98b944711c60b647b482451202430c87083b11ba236a292ed0d929764974473803511fe3ddc47e88492e5e4e748d391352f164e0c8a388e3282a4c44b7d9851208223d4aac82fd24414976c4388e7006a436447f925d1eee23f442491d329765cbc9ce91a72d6a44d485794d920fa23d44748385297253bc9c18e131e664d9487c93112cf646fc78b87092d7943667bb884311f9621e7bb98872e5e23fc42188fc9eef52ec7bb90d91e96240431888eb0c7223a49a1987911fa5cbc825928b1c7a42cc4718eb910a658e490095f911e600b4a77528b9eee5cbc92e9879209623f42e885cb21f223dcbd1915129963ae49454f4ba1b2469c7bb925d30f223f4b978f4b11ee5ddc47388f321ee00d4a3b95b311d24d0cb9e93831c2e59e41b095cf1b4956ce7bb925d30f256cc8af88fd28ee1c24a5d972f11ee239cbbb88f3006a43dc83292671e9643642ee85d11ed238f485994b927a623d436891710f363d7c767932f1da6478aad9c8fd11ee239cc3c90f72f4551de47e88f711ce61e487b947722a141967bb88fd082241947bb841124ba5cbc7a594bb30f243648d388fd11ce23dcbbb88f32b6623ac1d897171fc6536c796835f06c23ffc6d28ffd070a5fbc9d088f51ebe42da796d0d91eee4974c3c84112e5e23dcbbb88f32b6623ac1d8971711fa52ec7f194db268623a431c8f2d11ce00d47a591a7270a5e9cb4e92111ffe540cb49947111c63da470193eb1f9d3f8e7bb84112e5e61e493390d9234e3f8c8a8915d11a220cc7828feaab6723dca5d925d30f223f431588e92f4645449a1878b29b54fae7bb841111fa23ac83288e72e5e4974c3c970d2096045c083893d076243648d3963900564facad988e92d9605dc9079707033a4e848e588f50ba259347af90b70702525478996ef28223ae2b65cf7708224724b659019120556ce47588e700563ddcb97925d30f25c3482583b12b6656042e893352b7e4274ac89218a03343648d3987911fa18e480c93672bf2457c6ec8ddf24024e4286ccf772e5e4362aacc8eb11da4e749c691a72ab141969a888ed24ba61e447b88e721f2505409c90f720ca4c44c0088e310925f84a7f88eb07623754841910303124ac485788f5222e0bcc81d54ff91ce04c409d97e129fe4d44476925d11ee61e487b91d32b522124a0a931117264b54bd48a692146350458a95ad2eca533c2d393d5168623a45d696152db24cc4a3a95a11f922e8cb0797c5260a5b7c86d92e128fe5ef491392e525be) (ReplayFast.packedGroup 6 0x240420b953d1092553467f987711ee2c5447987d52bb236ecb94937f168661cc4748bad26624f549a1947517465b6478991b5160e436caca8b39163a4b948ff90d3166a4b2cbde8b9f28fe41ec5cd92e127b24bf4c129227233a4ebcab897d92906477c62a96c126a65f24b86927129e14c46a5d88fd273e0e14473941527ca4d4420989012eee25fc424931121f223acb6296ed0b4e588287cd8792976239ca0a90f927ca23f49cf93510826240420b97772a7a25fc42488f720024204857914d2e1a4d4ca9c91df041252cc47490311f5a58ba800d4bb11ce505487c93510826240447b9001076e546c47488551f5a6114b2e54c5b0f252eca6c86d12d3e1e7cb86935304125314a5f88e8a7cb52ec47e977711ce4e7c9a88413120225fc42388f727ca1c2438c886f10ea23ccacb9135215e4f4c3bb90812cf242cc80091e9223216ac9888f27200254a41db91c2a26b52ec47e939f26a2104c4809777108e239c9f2871910ea565c4798035226a617c47a8e1327ba38d4a5c8fff29965d8c47554b9a97661e447e939f26a2104c4809777108e239c9f2871910ea1c74acb93dd11e644d4c2f88f51c2600d471a94b92a7a23dcaba88eb1ffa067c02b8fbf11c65c343c78551261645fc7d688e8a7bb61e4a5d88fd0e3223cc4739777226a4e7c9a884131202211c20b93e510ea1c74acb985f11ea384c01a94b9191a2124384987314d221bc4218d6b2a7a25fca798b151aba04e409888e327ba3f245a194c724a65a949b9970d1cce4d4cb3c95392f5d3f269ea96d91f9256a459c90d3173e4b9c83d900d25d14b9e86c93d52db23f24ad492f317464b5459c90d3173e4b9c97292cb17aa4b6cc1293af18c223cc964922727de520c7e093052b4223a45d597812d0a5faa7e0d0d91f9256a49798ba325aa2ce48698b9f25ce4b949658bd525b660949d78fc1163a4bda9eed4bb11fa5ddc4bf939f26a2104c47396c52622169cb3c52f7a1b256a459a947f173631844798bd52592489c9f7948325ee5fac9ee8bad26065e04706585fa97623f49cf935108262404bbb884711ce105c9f2871910ea565c479803510de1c244bf884929e6553467f987711ee1b44c2f962b24ae3ccc70a8e191eae59ccbb188eb17aa3ff41db90812736201c7eb8b432f1658e487991cd282a238cabf94d50f365314aa7539ba9765ddc47e939f26a2104c480884711ce105c9f2871910ea565cc3b8cff29e621244bf985f11e623dc368962b24ae5d8c47583b72102385470c8ffd1e661c24a9e939b288e206440893a50502476434f9679216616ac9448df703354a26a5d88fd11ee4e7c9a8841312025ddc42388e7082e4f9438c88752b2e617cbb194f3109261dc67f897f11e61b44b15925711d60edc70a8e191ffa420401a92889faf52ec86c977711fa4e7c9a884131202211c473841727ca1c6443a871d2b2e61dc67f94f3109225fcc2f88f311ee1b44b1592572ec623ac1db908117aa2c54384987327aa5b647e48f5725e62e8c96a8b391e6659cc5838b1d166a3f5c5cf92e725ca4b2c70c8a692a9a201c5a1960f25c260949d7978b21f2505409c88e31c4a0a0c64591cd2b365354aca8e6f219257ac9ab51cda1b2239c38e871911e600d4630870930e629a4b8691cd28b236ac6f9922f30754a26a0a93112512445c6f991ccaf1752ec47e939f26a261dc20b8cff08262404bbb94f3108e21244bf88e710ea4f9438c959730be23cc47b86d12c56495c70c8e151ffe23acbb1d6c52ec5495e38c88f311ce495cbc5562b91ee239c7938131288e58ac403929aaf174364473871911e61c74a8d8bab11d200d4384987314d24f94aa688f7162a5e2c9c190f311c6533c09d96091c762f54a9595a91e62563c84994451916201cabe927eab2f239c479803511ee565c1bd838511ea536436894471e4e484492b95292f165a448795777a97623f49cf93510826240420b88f711ce5ddcacb837b070a23d4a6c86d1291a47cc9f2871911e6546c47485fb25324804bd1977d2f165824b48d6f711c638ec84951f3ab2e47cc3cf88e92d2248047145777a976436447e88e7273e4d4420989012a9a105c67f987711ee2c54bbb88eb17a656b4b62957527aa2d0cb6c8fc9249e3f1ca84952123e623a45d69475275a2c1c9658b1d16763ad45d290db25b660949d791510c0e29a4b7695a126fa4c14be297bd28fe2e8483d92c9244e55c48ca9247308e23cca8d8f331eae4f5c9818b9d25fa4bdca418c552af25b04a6c86d130be4bec85e879f25f24c34a4d88cd11763d1ca228fcd1d164deac23c8eb2aea239cc2388e32c76450c47a8f5f29b2579ac23d0d911d656b49ea96d911ce51d458395751686611c7af93fd1ede2e4c8c297d929163c4ac23d0d72f32611a8a8d5092eee23ac47e96ed22a15426a5d90d911fa5ddc475957516862c54ad693d52db23f249278fc7273e4d4420996c517a6239c480954d082e33fcc3b871d0e261c2438c96792a1229a4c0690b311e6169cb7693051f822c7459d8eb5174a4b74965902111ea323473d88e32b2a3f2c9dd8ba125ce4b6cc1293af2ada546c47485fb253155b686c88eb2aea2d0cad68bd31e663d5cab690c91db651d494e88e90bf6175a810d4d930be4dcabbbd8792976436447e88e7273e4d4420989012a9a105c67f9877162a))) (q (ReplayFast.packedGroup 3 0x5b645838b1d191a2ce4b25953d2a9a33fcc3b8f13218242bc8c39081076e546c4798c5f2bb256ac73d90e72f795e8ebd188f6ad8b52ec98893e511ce23f49cf935108262404bbb897f10925b14aba94d911ea0e1473d819511c63d7cad888532dda4dfaad8d5b12f32435aa6cd4bb0826240420b88f729b21b443cf94cb2d594c46a5d93e511ce23f49cf93510826240420b977712fe212442388f702764c4447a94d90da25bdc3cf87630ebe531485e88eaa98b61e4a5d969f2e1a4d4c47e91df26fe5314bbe5311a62252ecc3c90d911fa5ddc42388e7027656a409c88e3282a25fc9cf935127ca4c4ca7992d50826) (q (ReplayFast.packedGroup 2 0x4364a5d838526a2105c4738f5f266e06540cf88e32c4a05fc0158dcb11e54366c3c90d929765ddca7992d52d8a2f549f288fd12fe4e7c9a888e70826240420b93112f465ca45d693ad259623aca5e8b1511d251d48da92f31746436c96d9825275e23dc9bf91df26a65c34b4f88f5070a2124429987327aa) (ReplayFast.packedGroup 1 0xc3c94bb11fa4e7c9a888f7082e5ddc4bf93e526225b1447597a32e524dfc47491df26a65c34b4f88f52686)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10000000200000000102001000000000001010000000000001101200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000200000000102001000000000001010000000000001101200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10000000200000000102001000000000001010000000000001101200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 48, 56, 60, 112, 120, 168, 181, 188, 225, 256] 0x10000000200000000102001000000000001010000000000001101200002000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 60 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
