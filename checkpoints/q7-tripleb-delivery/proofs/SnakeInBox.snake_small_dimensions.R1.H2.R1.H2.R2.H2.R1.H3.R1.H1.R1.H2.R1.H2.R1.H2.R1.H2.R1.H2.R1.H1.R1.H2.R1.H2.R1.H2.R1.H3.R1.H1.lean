import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xbc5712e0)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x125643484)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xf25dd256)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x15aeae292)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x12581a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13f677282)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10c611266)) (leaf 0x1b635469893)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1548f8)) (leaf 0xda19426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xcb58f240)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13466127c)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x130830)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1696cb29a)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xe45c1380)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x149e8c516)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1368bc)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1aa2744a893) (leaf 0x1ba354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 14 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xc3d802fe)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xb615429813) (leaf 0x12d653278)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xfadee25c)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x161ebc296)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xdfdb824c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x145683286)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa34862094)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x2b3)) (leaf 0x2023fc4087f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd2d9e33a)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x139e6c280)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x106605262)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x173ee02a0)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xea5cd252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14785e)) (leaf 0x1ea3945a875))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x11de34270)) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 13 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(start h 1 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xc05792f0)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12964b276)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x12d82a)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x15e6b5568)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xdcdb2362)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x14267d284)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10e615428)) (leaf 0x1e636c698c3)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x1568fc)) (leaf 0x20238440861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xcf597242)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x13766727e)) (leaf 0x1d2394628a5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1035ff3fc)) (leaf 0x1da3346584d)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x14f8ee)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xe75c7250)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x14d69328a)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1378be)) (leaf 0x1c23646b859)) (.fork (leaf 0x13e2644b893) (leaf 0x1d239c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 4 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 49 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 38 5 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xc758730c)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13165b27a)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xfe5f525e)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1656c3298)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xe25bd24e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x147e88288)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x113e2043e)) (leaf 0x1ee35c69897)) (.fork (leaf 0x1a228448889) (leaf 0x14227c4e89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xd65a5348)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13be704de)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x109e0c264)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1528f4)) (leaf 0xf61ac1d82b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xee5d53a8)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1566a5290)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x121e3c272)) (leaf 0x1f636c6985b)) (.fork (leaf 0x1722644a889) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 6 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 51 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 43 3 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x11d80a)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13b846)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf45e1258)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x15d6b3294)) (leaf 0x1fe3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xdbdb035e)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14167b284)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10d613424)) (leaf 0x1e636c6b8d3)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x1558fa)) (leaf 0xda1ac2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xcd593242)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13f8ce)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1025fd3f8)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x16bed029c)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xe65c5250)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14c69128a)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x117e2826c)) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1b235c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 49 4 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x11f88e)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12f65727a)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xfbdf03de)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14c868)) (leaf 0x7506a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xe0dba24c)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x146685286)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13583a)) (leaf 0x1ee3646b8c7)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x2bb)) (leaf 0x1ba3544e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xd4da2246)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13ae6e4da)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1328b4)) (leaf 0x1a233464851)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x176ee65ca)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12a8a4)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x153ea028e)) (leaf 0x1f23dc798b7))) (.fork (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x11fe38270)) (leaf 0x1be36c6585b)) (.fork (leaf 0x1422644b889) (leaf 0xb5563234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 42 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(start h 5 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x11e88c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13c8c8)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xf85e925a)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x14b8e6)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x12689c)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x143856)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x110619268)) (leaf 0x3d06c0d51a43104a054)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1578fe)) (leaf 0xf61cc35863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xd159b244)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13866927e)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1318b2)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x150870)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x129822)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x14f69728c)) (leaf 0x1ea3cc5a875))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11be3026e)) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 9 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x120890)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13365f27c)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xff5f73ec)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14d8ea)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xe35bf37c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x148e8a512)) (leaf 0x1f63cc59873))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x114e22442)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17e2dc578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xd85a9248)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13de74282)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x10ae0e264)) (leaf 0x1e635c6a8d3)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1538f6)) (leaf 0xf61cc1d833)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf05d9256)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x149862)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13a844)) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b22e44c889) (leaf 0xb956b236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 37 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xbd5732e4)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x126645274)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12c8a8)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14a864)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xdb5af24a)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1428d4)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10ce12422)) (leaf 0x1e635469893)) (.fork (.fork (leaf 0x19226444809) (leaf 0x181efc2a8)) (leaf 0xde19c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x121812)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x134e6227c)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x101dfc260)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14e86c)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1288a0)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x14be9028a)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11762726c)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744c895) (leaf 0x1ee39c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 23 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0xc4d82302)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13d84a)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xfb5ef3dc)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x1626bd296)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xe05b924c)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x145e84286)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x111e1c268)) (leaf 0x1ee37c6c8d7)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x2b7)) (leaf 0x17e2bc4f88f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x123896)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13a66d4d8)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x107607262)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1518f2)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xeb5cf252)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x152e9e28e)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11ee36270)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 5 7 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(start h 3 (by decide))⟩,(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xc157b2f4)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12a64d276)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xf75e725a)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x15eeb656a)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xdd5b3364)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x142e7e284)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x188f0a2ac)) (leaf 0xde1ac33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x122894)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x137e6827e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x103e003fe)) (leaf 0x1da3446684d)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x16fed829e)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xe7dc8250)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14685c)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11ae2e26e)) (leaf 0x1f23646b899)) (.fork (leaf 0x16e27c4c897) (leaf 0x1ee3cc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 49 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xc8589310)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e8cc)) (leaf 0x2023846c8d1))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xfedf63ea)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x165ec4298)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xe2dbe37a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x148689510)) (leaf 0x1f63cc71873))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x114621440)) (leaf 0x1be35c63897)) (.fork (leaf 0x340580a012223846010) (leaf 0x1be36c4f89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x124898)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1418d2)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x10a60d264)) (leaf 0x1b635c6a8d3)) (.fork (.fork (leaf 0x20220438861) (leaf 0x17aeee2a4)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x12b826)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1576a7290)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x122e3e272)) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722844c889) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 6 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 51 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 43 4 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xbf57723a)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x128649276)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf55e3258)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x15deb4566)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xdc5b1360)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x141e7c284)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10de14426)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x19623445883) (leaf 0x1857032aa)) (leaf 0xf61ac2d84b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xce595242)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x136e6627e)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x102dfe3fa)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x16ced229c)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xe6dc6250)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14ce9228a)) (leaf 0x1f23d4798b5))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x118e2a26c)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16a2744a815) (leaf 0x1ee3cc6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 49 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [37, 45, 53, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 15 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xc6d8623e)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x13065927a)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xfcdf225c)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x164ec2298)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x12781e)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x144858)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11361f26a)) (leaf 0x1ee3646b897)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x2bf)) (leaf 0x1be35c4f897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xd5da4246)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13b66f4dc)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10960b264)) (leaf 0x1c234466851)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x1776e75cc)) (leaf 0x7a0ec1682b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xed5d3254)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x148860)) (leaf 0x1fe3dc798d7))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1398c2)) (leaf 0x1b634c6585b)) (.fork (leaf 0x1b22644b889) (leaf 0xb6565234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 6 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 51 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(start h 7 (by decide))⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xc357f23c)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xb615429843) (leaf 0x12c651278)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xf95eb25a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1616bb296)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xdf5b724c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xd219431845) (leaf 0x144e82286)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x110e1a268)) (leaf 0x3706c0d51a43104a054)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x18c7112ae)) (leaf 0x2023e440879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xd1d9c336)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x140850)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x172ede2a0)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xe95cb252)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x15069928c)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x138840)) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ae27c4b893) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 13 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xca58d240)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x133e6027c)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xffdf83ee)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x168eca29a)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xe3dc037e)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14968b514)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x115623444)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1aa2644a893) (leaf 0x1722dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xd95ab248)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13e675282)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x133836)) (leaf 0x1b6354698c3)) (.fork (.fork (leaf 0x13224444809) (leaf 0x17e6f52a6)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xf15db256)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x159eac292)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xbe1442784b) (leaf 0x124e42274)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x13e2744d893) (leaf 0xba56d236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xbcd722e2)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x125e44274)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x12c828)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x15b6af292)) (leaf 0x2023e4748d9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x12589a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x142854)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10ce12266)) (leaf 0x1e6354698c3)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1816fb2a8)) (leaf 0xea1942a845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xcbd9031e)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1346614c0)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1308b0)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1696cb594)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x128820)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14585a)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x116e2626c)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1da394668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 33 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 48 7 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xc4581300)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xe615429843) (leaf 0x12de54278)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xfb5ef25c)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x161ebc576)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xdfdb836e)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xd219422825) (leaf 0x145683504)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11161b434)) (leaf 0x1be3646b8c7)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x2b5)) (leaf 0x1ba3344e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x123816)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13a66d280)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x106e06262)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x151872)) (leaf 0xf616c1d81b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xeadce252)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1478de)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e635270)) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 5 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(start h 2 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [13, 29, 45, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xc0d7a2f2)) (leaf 0x17a2744d88d)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x129e4c276)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x12d8aa)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x15eeb6294)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xdd5b324a)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x14267d4f8)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x134838)) (leaf 0x1e636c69893)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1887092ac)) (leaf 0xda1ac32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x122814)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1376674cc)) (leaf 0x1da394628a5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x103e00260)) (leaf 0x19a32c4684d)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x16f6d729e)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xe75c738c)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x14d693524)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x11a62d26e)) (leaf 0x1b235c64859)) (.fork (leaf 0x16e2644b893) (leaf 0x1ea3cc728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [77, 70, 94] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 38 5 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xc7d8830e)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x13e84c)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xfedf625e)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1656c3584)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xe2dbe24e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x148689288)) (leaf 0x1ee3cc59873))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11462126a)) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1a22c448889) (leaf 0x1ba36c4e89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x124818)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x141852)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x109e0c416)) (leaf 0x1a233448851)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x17a6ed2a4)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xeedd63aa)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x156ea6290)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12263d272)) (leaf 0x1f636c6589b)) (.fork (leaf 0x1b22644a889) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 6 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 51 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x11d88a)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13b8c6)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xf4de2258)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x15deb4294)) (leaf 0x1f63cc6d87b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xdc5b124a)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14167b4f4)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10de14266)) (leaf 0x1b635c69893)) (.fork (.fork (leaf 0x13623445883) (leaf 0x184f022aa)) (leaf 0xde1ac2784b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xcdd94242)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13666527e)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x102dfe260)) (leaf 0x1da344668cb)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x16c6d129c)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xe65c5388)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14c691520)) (leaf 0x1f23d4798e5))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11862926c)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1be36c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 49 5 (by decide))⟩,(up h 125 [121, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 15 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xc658523e)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12fe5827a)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xfc5f13e0)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14c8e8)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xe0dba372)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x146685508)) (leaf 0x1ee3d479873))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1358ba)) (leaf 0x1b235c63897)) (.fork (.fork (leaf 0x14224446889) (leaf 0x2bd)) (leaf 0x1ea3545a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xd55a3246)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13b66f280)) (leaf 0x1ce38c53867))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x108e0a264)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x1776e72a2)) (leaf 0xee19c1b827)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xecdd2254)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1546a128e)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0xba13425845) (leaf 0x139842)) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1722644b889) (leaf 0xb5d64234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 6 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(start h 6 (by decide))⟩,(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xc2d7e23c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12be50278)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xf8dea25a)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x160eba296)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xdedb624c)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x144681286)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x110619430)) (leaf 0x3d06e0d81aa3484a054)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x18bf102ae)) (leaf 0x2023c440871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xd1d9c244)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1386694d0)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x105603262)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x1508f0)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1298a2)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x14fe9828c)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x11c63126e)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16e27c4b893) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xc9d8c240)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13365f4bc)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xffdf825e)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1686c929a)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xe3dc024e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14968b288)) (leaf 0x1e638c59873))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x11562326a)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16a2644a893) (leaf 0x1de39c578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xd8daa248)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13de744e6)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10ae0e41a)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x17def42a6)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xf0dda256)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1498e2)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xa213c25847) (leaf 0x13a8c4)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xb9d6c236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 28 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xbdd742e6)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x126e46274)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xf3de0258)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14a8e4)) (leaf 0x1fa3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xdbdb024a)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0xd619431823) (leaf 0x140e7a284)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10d613266)) (leaf 0x1b635c698c3)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x15587a)) (leaf 0xa213c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x121892)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x134e624c2)) (leaf 0x1e639471863))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1025fd260)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14e8ec)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xe5dc4250)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14be9051e)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x11762744c)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1ba36c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 19 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x11f80e)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13d8ca)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xfbdf025c)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1626bd578)) (leaf 0x73066)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xe05b9370)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x145e84506)) (leaf 0x1de39c5786f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x111e1c436)) (leaf 0x1be3646b897)) (.fork (.fork (leaf 0x14224447889) (leaf 0x2b9)) (leaf 0x17a2d44e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xd45a1246)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13ae6e280)) (leaf 0x1ee39c71867))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x132834)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x176ee62a2)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x12a824)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x15369f28e)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f637270)) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x13225c4a889) (leaf 0xb4d62234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(start h 4 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x11e80c)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13c848)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xf7de825a)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x14b866)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x12681c)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x142e7e4fa)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10fe18268)) (leaf 0x3d06e0d51a43104a054)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x15787e)) (leaf 0xee1cc33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0xd0d9a244)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x137e684ce)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x131832)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x1706d929e)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xe7dc838e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1468dc)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11b62f26e)) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 9 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 38 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x120810)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x132e5e27c)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xff5f725e)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x165ec4586)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xe35bf24e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x148e8a288)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x114e2226a)) (leaf 0x1ee37c6b897)) (.fork (leaf 0x12e25449883) (leaf 0x1ea3945a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xd7da8248)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13d673282)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x10a60d418)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x153876)) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12b8a6)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x157ea8290)) (leaf 0x1ee3cc6b877))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12363f272)) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b22844c889) (leaf 0xb8d6a236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 37 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 51 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xbfd782ee)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x128e4a276)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf5de4258)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x15e6b5294)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xdcdb224a)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x141e7c4f6)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x10e615266)) (leaf 0x1e635c69893)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x15687c)) (leaf 0xea1cc2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xced96242)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x136e664ca)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1035ff260)) (leaf 0x1da3346588d)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14f86e)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xe6dc638a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x14ce92522)) (leaf 0x1fa3d4798b5))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x13783e)) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1f63cc6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 38 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 15 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xc758723e)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x130e5a27a)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x12f82e)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x164ec2582)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x12789e)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1448d8)) (leaf 0x1ea3cc59873))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x113e2026a)) (leaf 0x1ae34c63897)) (.fork (.fork (leaf 0x16228448889) (leaf 0x63e)) (leaf 0x1ee35c5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xd5da4346)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13be70280)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x10960b414)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x1021f43683d) (leaf 0x152874)) (leaf 0xda1ac1682b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xeddd4254)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1488e0)) (leaf 0x1fe3dc798b7))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12163b272)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1422644a889) (leaf 0xb6d66234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 6 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 51 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(finish h)⟩,(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xc357f2fc)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12ce52278)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x12e8ac)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1616bb574)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xdf5b736c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xd219431825) (leaf 0x144e82502)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa34862054)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x18ff1862e)) (leaf 0x2023f44087d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xd259d338)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1408d0)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x105e04406)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1736df2a0)) (leaf 0x7e0ec0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x150e9a28c)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x1388c0)) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xcad8e240)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x133e604be)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1005f93f0)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x168eca592)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xe45c124e)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x149e8c288)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x13683c)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x16a2744a893) (leaf 0x1ea3cc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd9dac248)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13ee76282)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1338b6)) (leaf 0x1e636c6a8d3)) (.fork (.fork (leaf 0x15224444809) (leaf 0x154878)) (leaf 0xba15426845)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xf1ddc256)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x15a6ad292)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x125643274)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x13e2744d88b) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31aa69fc2070f0a080a69ec06907ca1c7269dc18b0e3d34e6196872a9a6f321c12383589a6b07640e98c689a67018c1e787229a17077c6854d318b72314c2de4d2f8e3a1bd426b4d2d81ea0aea695c72b09721b5435f4d2983161de40c24d278b7e1f142de4d258e561b343728d209a471b5436c82369a431cac36287cf0d81347e324864b18d531366268c6b0c9a192c31f872b0e4a0cec1954d1d883a1c5a68dc28b1a330d3c1944d178c4a18a439b4d1586a21c0438e4d0f8b8a343a689c227045231a2688cc590b36343e2e48c6e9a1b108438b4d0b83b631a2684c0bd017e31b2683c51f0cfa1962682c71d02da1dac0b54d038512191c3924d0180ce1bd438e4c598e46165c62c859a99ff0cfc2654cfd844208746344cfb88d611b438e834f0e4d33e6112822318d133de13b827b0aea180267ac20b042231b2679cb9f175d32d665a89f699e332d44fa4cef996a27ca676ccb513e133ae65a89ee992332444874ce999222432673cc9112153396648890899c732444834c9999322402670cc9911fd337e64c88fc99bb326447d4cdb993223e264ecc9d11c9336664e88e299af32744704cd5993a237a669cc9d11b9334665888d4999f326c43e4ccd993621ea665cc9b10f1332664d8876998f329c42d4ca19942212a662cca11091328e651883c992f328c41d4cab905a32ac64b881e998732ac40d4cc18386149c3924cbf888a111c39b4cbd8e4a147433e865a9977147433e8544997302d438c4cb7941214bc5054cb593d631dc4f64cb389ca139c27484eb18de15ac2b7873697a31c64020820717a202d2649c71d035611c426c4bcb8e3202c45e580b6991b214c42a8c8f879a1c6a64ec8d918ea236a64cc8f511ee325623984750e3a03dc3934c91920631f44824c9f811a1c7a657c8c51186225c3b28898981722b405388ae996332c445f88ad115e32946588ca9193622fc605886d10fa223c6588c9b194e22fc60588c1114a229c44b8899111621ec657886a994b22043b08882981722bc45688630eb22192658ccb11816326c43f8ca910e232944308ca110a2327c6488c95193232746478c8d175a2eac3f04c8d991a1fba647cc8f0ff9327664e88069933326440a4c95992a2092648cc911069327e64f88429817326c6548ca71942328c44988951102220c43e886d10de218c432885d109620f46058c971926207440f8819101a30344054c0b905a209c41480ad181532c664d8ca9194e22a44558897113232b4447887d10de32be42d88530eaa2152656c899112e22043ae8882995732ac4048c71101532ae649880c9817109c38c4c9b90e631ec43a4ca9994e329442f4ca7994e32a464d8c97192620bc4188829103a207c40c880d1816202a654cca3107d329e650884c994b32946518c9f10813296650884e994720dc63c8838994321146398846993f324464d8832992332546488822992b326464a88129933327464c8804993b327464f8bab17521f7a64fcc8d0fd9327664787fa9937324464b8820992332546488810992b326464a88029933326464d8ba9174e1f7264dcc8d0fd5326664787f8992f3244649880e992332546488800992b325464b8ba7174a1f6a64bcc8d0fd1325664787f6992732443ff8c93192a2e8c5d087d6992b32343f24c93991e1fca648cc9119262e945d187d8992732343f34c918fea323e38987f0991b1c3c3f14c8b80121e840054c8980121e7c0054c8780121e740054c8580121e6c0054c8380121e440054c8180121df40054c7f800a1d1c0034c7d800a1d140034c7b800a1d0c0034c79800a1d040034c7780021cfc0014c7580021cf40014c7380021cec0014c7180021ce40014c6f8e2a1c443994c6d8e261c3c3984c6b8e221c543974c698e1e1c4c3964c678e06002a632c6370015318e31a800a98c3150c0034c5f8a82001a62ec53f000d316e29e800698b314ec0034c578a72001a62ac537000d314e29a800698a314cc0034c4f8a62001a626c50f0005312e28680029893142c0014c478a12000a622c481000d310e23f8006988311f40034c3f88f6001a61ec479000d30ee23b80069873115c0014c3787f2001a61ac3f7000d30ce1fa800698630fcc0034c2f87e2001a616c3ef000d30ae1f6800698530fac0034c2787d2001a612c3e7000d308e1db800298430ecc0034c1f8762001a60ec3af000d306e1d6800698330eac0034c178752001a60ac3a7000d304e1c8800298230e3c0014c0f871a000a606c38b0005302e1c480029813001c1c38004980f001c1c28004980b001c1c180049807001c1c080049803001c1bf800497ff001c1be800497fb000c1bd800097f7000c1bc800097f3000c1bb800097ef00241ba800a97eb0dbc0044bf386ae00225f8c1cf00092fbe0d8800097db06bc0004beb820200125f4c0ff00092f9e07e800497cb03ec0024be381f200125f0c0dd00012f7e037800497bb01b40024bdb80d600125ecc05b00012f5e02c800097ab015c0004bd380aa00025e8c05100092f3e0278004979b01340024bcb809600125e4c02500012f1e0028023000d2f160028021000d2f0e002801f000d2f06002801d000d2efe002801b000d2ef60028019000d2eee000801700052ee6000801500052ede000801300052ed6000801100052ece000800f00052ec6000800d0005) (q (ReplayFast.packedGroup 6 0x1c7a73cc4330e3139de63983b89ce710dc38c4e75885a1c62715c4350e31329621887189cc30b3c16a873499af335c73088cd119e23144618caf194a39844668caf1186231446784410e3222bc459889d1c56220464f8882994b1c5c0628719115a22cc44e8e2b1943220420788829cc3398465088af115a329465088ad1cea39847398e2b113e22146648e17191a331464b8e271986205c3a688189ceb32844568e610e2e226444e8e731c55329644b889d194a38aa739c88100f2220a6e1caad1b862aba738c1e303ce31a2737c089010a31a2736c5fb0f8e18026a3cd470e4939ae1438c689cd3322c1b083729ccf02dc38c4e658e520bd43c682f29c4f389c4154ca1994222da6b7cd6f16e9398e6b78b729cc3328445c4c8d991a215a70bce1710cd397e2ae87209cbb1c6c27484ce9cb714842cf4e5994ba084c52f4e57932613b44ca4e55955a172c5574e538c2a37242fe854918d539462b0839d006e1c5a727cde703ca17f2726c4ad028e31bc725cc7f18d939264e88e2f139d391e4d089a3132626544c3877b12fd391626b871c9c8707cc3904e418dee1bc439381c9058538fe39081f70e9607ca71ec1bf0e4538ee18e8e369c731b3c36687369abb1cac6ae87370d9a1b0a71bc2f50f120bb271ac5c70b861cda68ccd190e5538ce38b80a10e960272718c71d07c234ba717c71f034a06ac38e85030e3138b638f81911b61334638f81911817060c656c15702aa31a264dc3e1085932a62388498994f1c8460c8c1f0ab132c612185cb0e45333615e8726999f31c41c94c9d88ba132a64cc71d08d2139c26d4c918b0215f46354cab94ba086c52f4e299c5232ac6488c9919b223cc64e8ccf199a32c46538ca91936235446188d7110232b4605888311022314461885310aa024c20887169817216c4378c0b1106220446288c310c6219405284230e31302e43e886b10f622444528c0b11753336666888b19a232bc4504ccf99a232bc66788a5117a32c446b4cab9c362472714c91f1259328e70d891a99b333646518ca1117a38a466788a69947234c65088b7115a22bc46888c50ece230a650ce29114622846568e2b9996221a714cccb199a2232665cccb1c5238ac6508ca31c4e32aa715cc8d10b138a670b88689c4f389c38c8829074a209a713c827009220a2712c9dd1902277a711ca1718fe2862710ca251bce289a6ffcae30c5a2b8270fce1f1bfe1c945a386a11689387e3908b4506262d1a6ffcb451baa2d1a6b7cd6f16e237ec5b74d6f8e4a35bc5b88dff16dd35be6b7872a998f2e3c6448b909c3b2e5c6458b98999f33344488ccf1c2e32a44364ccd999a38746468cc69c3b385c4354c8d90a61c6c42a8c8d1a661c5a70dc9111226044c3944cb79416282465b81cd0e4d38660b4871c9c2f218c69e88649c2b230c4628455089e31ba709c7210a9218541cc855a9c2331ec6364e0f9bfe1aac1994e0d89a21c6a705cb2905be2caa704c3fd07fe31aa703cb2905a62caa610cc2118dd38162ca87229c07132438d4e0182da1c726ffc33d1bf61c926fec32f0e5537ee370871a9bf31c642188c271bef10ec6374df58da218ec3634df3883e1c5a6f8c2c9059631b26f7c07b00fa31a26f6c299052e31a26f5c2fb060a1cd26f4c5690ae631ba6f3c1e90e51309e38c8431184e10b26f2ccf503e1378e2cb87229bc3195c3924ddf8b82352c2dc4ddd88a2114c39b4ddb8cfe19ec33c867d18de112c22687369bb32ca43408b2a9baf12a439b4dd586061ca26a6c0e51a99374e39482f50f160bba6e8c71f034e04146944d039a060bba6e7c99302f626526a0c5931a8137362a38c6a9b971a1c34187369b9316442a385fc9adf2dbc5b88d6f0dae1c8a6e3c4a10f4a127a6e2c72706360bca6e1c5d90ba631ba6c3c6151b0d360e3178d829b83251c4ae4dbf8b821eb42dd4dbd81721c626ddc729051636e618d8daa9b6f167c3914db58d4e36b26d9c72905160c746d54d5d8dd235726d8c1830e3d36be17287349b0714146c14dad9b5a1ca26d0c5651b4136b6176879305e136ae17687289b53309461684329b4f2d646428b5a9b4b1dd40c14d4b9856352a6d1cb2916561a2c3468c6e9b4310fc31c4d9f81761c626cecc6f0a36167a6cdc62b1a4d366627e85011971365e38c8757016934f669e83e30e3136565408a949b272bb46418aee9b132dec6c44d918e32069c05a4d8f8f1e0cc26c6c4e10e39362e141832a9afb35f46bf8d809ad735ac5c24d899ad62e0a6c3c36b06da10042c486009b0b19ec33c87369b071c243864d818ce61c9a6bdcd7b086535fe3908c5b18be15626bec721189e31442ac4d7b8f4a10d26bcc71d02b235e438d4d77838a35da6bcc4e709c135de29287249aeb0ff41dc4d638dfa358a6b9c6f11a4e34c46188c6e9ae32ca41668b2a9adf2dbc1a28b709adb175439b4d6b96fe321c5c04d698a8e164428985109acf11c43364d5f9abe1c626b2cd1f0d79358e23884d69ac31c742c48d2f0dea34c426e8c3b18dd357e21687b1085d357637787369aa7354c38b4d5b880a10626acc46b18d5355e38f814d1a8535566198c3f18dd354e20c87b1082d354629787269a9f30d46374d4d855a1e0c1574d4b98c231ba6a4c99302e226526a3c5210da2195a6a2c1850e3d344668887229a87060438f4d418b22) (ReplayFast.packedGroup 6 0x3b4e38b8ed30ea63b3a7c7c2ff03ae3ac27c6cb09163d3e2e5848b1a991b2bf456c8c8c9f132acc5624d6f95122a8a663ca891539387e5318a78999738845264f3f94722932711ca3914a538967128e229e8f26644d74ceb933226d2673cf3d130533b64b689829c9325b44c44cd399a6257270dce1b12713d2e49189389e9f386c4994f51924624ca7a6cf4d1ea22b1a7a6cf4d1e9e2ad27a6cf491e9a2a7a7a4cf491e962a2a7a4ccb71e9229ea65bccb71c92299265bce21196e293a710ce2119da339c6758a009c43388451d4ced9e8a33b47a389c69e8b3d0c7a289b09e873d047a1899a9e833cf47a089849e7b3cf479f896e9e7b334c79e895e99a7336c669894899b7386c66d89349c37338c70d89249a6b2ecc5d88c71008634d40134da18c36320c6d04e4d894e05147264d758b1e0efc63984bb07ba35d266cccd91995385e66c88b31c2e387c4654ce399b2338c66388b49b4f369c6b74f539ea635ba7abcda71ead3e1e7a98f569f0b2c9c59b4f83964a2cda7c0cb2716693dfe5928b349efb2c0c58a4f7b96062c4a7bccad1192d3dde5558ac09eeb2aa45604f7395562afa7b8caa9157d3dbe5408a969edb29645374f6b94b629c27b4ccd5148932d64dd8cb49ecf26f465a4f65932226927b1c98f13493d864c889a69ebf25944bc4e299c5225527aece2912a5332e4598ce299b33364665888899b3221444f4cf3971233ca66bcb8719e533865c48b8c99d32e1c5c64f5b9eb624f2651cf5b127538a67ad8e29127d339667289269eb73d6c6518ce919c2335c66c88f09eb733944954f5999ca24a2679cb8b19e535ae5be8d6a9adf2db46b74f5796d635ba731cb691cc53d565b38e629b4f2d0c6d34f539682369a713cb3f1c4d37fe59e8e2699872cec6614c9795be325a662cadd1989364e56d8d931bfe2b9a6c9cd9315e53d465588f4f95363d365438f4b94ee3d265308e49949632de7108a3699ab281c66a4cdd940a337266fca0319bd388e4ff8ce69c4333ac7108e2313fa32dc5064e239c46286a710ce21145132d64e68cb499e3272c6784cef939233ba712c9c519d933ae7a38ceb1c4a270c72489d29c4b38944f04f47935a3d164cb8f4393023d064b58f3f92b63cf64a28cd39262336e70d892099c7232470b4e1b9c3e386c6718cdb11d6231c6694e1b9c36245270fc8b1198f221444d4cc99032332270ec817199133ce6798e1d198e2e5270ece1d173933ce6798e1f198e2e4a70fce1d1735369e6d38b571c3e2d326d3cda716c1389e7138b551c3e2d2a713cda716bd330e6618b531c3e2d22661cda716b9325e64b8dff15d5325e6c98af6998b33146ff8ae8998b364c57a4c8d991a37fc5724c8d9b262bc266accd5191a32dc50a4c8d9c46288a66ace211461337666e8cd5196e284a66ace23144133767108a2e99bf337c66e8cb7142133767118a1e99bf38845164ce799ce337c65b8a0e99bf388c50e4ce79c4228aa65accb519ce39244ed4ce79c4a27a2678ccf119ce39244ec4ce79c4a279a677ccef19ce39244eb4ce79c4a2792676cced19ce39244ea4ce79c4a278a672cce519ce335c4778cde99cb386c48c4e179c2e339466e8cd511d9385e70d89169993332470b8c8d198a325c6618e269e77118438d4f3985221c9c14486410e493cde5a7832316a13cd656b8ad51e6a2b541348ad69e6b18443914f338c6609ec38c4f3198f212b465f83a10769375e2e385c31bae343a797c71f021e38b26b4cc73077a0ee271ec6d30e4a1b6436a8e3d0561376e63a828101c6037a6a6c725059635326facdf50e55377633c867b1bba376a6c1cc75022a03c406f4c8b9916360a63bcc771ad13cb66398d749a5b1bc439386f50dee34b438e4d79829a35e2649c1a1192532ee63f8cba9e571cac36986430d7d346e68d872a9e53129c0a288c51186110c2208e4d01aa1c5a71bce370e513c9e2fe87b50c09365e6cb8dbc9b5336a438c4f2598f601c2791c3310e553c86194872a9e3f0ccc3954f1d85761c9a78dc4df0e393c6626d871c9e2f133c38d4f15899a1c6a789c4dd0e393c4626c871c9e1f32042834f0d98ee1442642cc850d513c2e32c87249e1319bc3934f078cee1c9a782c6710e4d3c0e64387049e0331fc2a24eff8cda1c9a77ec6750e4d322664483709df7027438b4ef988321c5a77bc4170e2d3bd620d87169de731ec1fd4ef18b3a1c8a777c5990e453bb663b81b29dd7166c3914ee998f20ed2773cc830c713b962b187209dc715843904ee185521c9276fcc7501bd3b7611a87229db708e43914ed998fa120a76bcc7300b93b5604b87169da7028438b4ed181321c5a767c09b0e2d3b3604f87169d9707bc3904ec998e2009a763c1ed0e413b1663f81d09d870ac43924ec1854e1c9275fc2ab0e493af616187269d770b043934eb9857e1c9a75bcc7900a53ad617a87289d670bbc3944eb185e61ca2757c2f10e513ab663a84589d5705ac38e4ea983ee1c82753c1f50e413a960f887209d470bdc3944ea18cb61c9274fc65d0e493a762ac87209d37197c3924e998ab61c8274bc55f0e413a56360872a9d271b143954e9199161c32747c6bd0e553a36265871a9d1719543924e898d8e1caa743c6c30e553a1635f872a9d0702cc38c4e8181621c6273fc32b0e5539f60c3871e9cf7062438f4d299a52))) (q (ReplayFast.packedGroup 6 0x3d2680a902319923d2454e4ccba02a33248118cca99cf332480a8ce69e83332480a8f40996f40546649023196e29e27a7d01519923d3a7a2ccc9202a3d12864d01519923d0c4d74cd3999240546694cdb9992405466d4ce3999240546714cd99992405466c4f3d9992405479e89889ebf3d747af4f879e6e3e1a6d3cf371b4d3d5e79b8f569c4f3cdc7134dff9e6e37fa7bed0471ef93dee8238f7a998b42446624c97a1222b4c64b50c7a08e2bfa6bbd047160133066608d770e4543160798edea187045408c8c68a1831c7c394836b05fe07746d88eb3011e024473550bf821e1ca2858c72318d642c428a8de2a17b047c0908c68a1773ac43b88ea2a173391c4b389709bf31c6460183a11bf142de27984f118dd42d60c8810f02613b3676687491df542ce77787c11dd542c62c1858518d541563689054a15f1ca4190811d1b5541a630790689a6734cc38d50ad8e3a1bcc2388f1aa157231422088c2a1530dac1b68600a14f1c7c08d819f1cf5429638f81a100ea39f2851c307021e428675987951d5d427e38f8191021e34ea84ec20d041e1cd284dc5490c1a17f284cc729060e041c7585097896a1c740a79095833e34ea849ca4914d629b4812ce5914a23cd65198a3ca053299c5348e5914663cfa70ecf110f7a3912714c4b70e35328e34082dd0e4d3d766648f5d194640fc4974ca3994638a2823c72915f23ce457d4cc991ce332447380e711d133263928f3b11d13cde79b8728a02b405466490470e2e0e7470e50158e42387401c8cc8a047408c391901520521c82848cad715aa424479a90250e41424682d8716a11f102c1ed8e76a05f1c7c03a81a7205d423603a810d20ed422e087831b05f1422618d8f1ca10f00f40148ec8a10b1a6c34c8c6ea1073e4c12d8f269ba31c7c03a8dd0a103231406288c298ab315477e507f8e4a1c8428e8ee518be3a2a83ec72508be145c6f0507b810201fc2fe5079881610346355077808600ac76450759cf2305473a50738e4a1c846378fbf0a3a317c77250718e2e10ec1cd8feb20df1e9c77a506d887a10fc39b4feb9fd61c5a835c723198241a61e58de2a0cf1ea46db5061a0c21e9c7dc50658e3210e41ea8e78a0c71c9438d8c01180a117c7df8c451c193cb61ed8f2c9f731c6c2738fb8a0c31c6c273845f1c1937563508dd50e4941760db905c98af397c62b8e98a0bf0e740868ec8987f3a3461f8f16a0bb0724776505ba0b6188c1348720a0b718843914c1b983e306c77b4c5598aa3bfa82cc71f0322043c6a250578e52043c1808eb2a0ab18ec74a5053842a31b2808c71f033e4042828c6f507c216e2827cb31166635c458b8b1ca09b2c74596504b932613bc4ca50498616385e1a18c88995f2a8455b4cd999b232bc70b50479c3a00dc664504594ce410e51e8a50a0832ca434d8b2a979b3bec5e68ed0a07f25040a08942a07b119c77e8c43094133363938ccd0f0a3aea81dcb0b163940e66748cd6a06f25042568942a06b25a44b84c3b9e2630ec7224c319b6e30c46f150338292052c6345031833a3512817c71f032204146a2502d950a2a32815c941094e250a814c9f91aee27ea813c6f106aa1c9a812cad51f322b5a811c9f9198227ea802c2c720094076272901ca043117c33f8e8a9f971c742738fcaa03f231446180d501b631b2620cc411c1940762758736a0372a9455d501995762b3280bc72903ca3f6a80ac9f91f9e27ea809c71f034e404608d8d42a01f0c6c751500d83963bb26abc1a11aad402e587900996422cc2658ccb118d9401e7c38dff1ad63d546748d8919ad37466e8871ea00b0b1439a4dd1832237426bcc14d0e3a3fc43d78d78a00713a4637500183421c627ffc971130d3ff61e18e769a9f1c641f085bd1a62353c73c4ffb879216827fcc7170e420e6c72f8fd5183e1e9c6f94ff7877e39da7facde118823a6a7f9c71f1a861db473e4ccf872e333a7f8c71d08ca139c78d4c3d988a30f478d4fef8a423fb674c8c1b1dc936763918d111a1e0f246ce4feb873610ec6f94fe98e52043c7f3c7290602374a7f2c71908720f5c73c4d79829a35e438e4fe38e46148436f8de29fb73f6c3944fe187ba39da7efc31705f13f761d0849d183a32927edc11b064236aa6bcc4651af13f6638e847107c21bf47224dfb8dc637ec3914fd78e460f247c84fd5983e306c77a4c2f9d1a30bc7064fd38e2e10e41e28d1c9fa31c947d78fbe9f9f33040e087229f9b1c8418380351d953f2e2348f1a9f530cec7d44fc982661da409b4fc79d4a1e047534fc58e460f0c36f8f909f8730a46198e789f831c9436f85211e153e4639185211f213efe3928e9b1d3e147422f8c6e9f7b3a7c62d8de09f7718243098d849f73117c78a4fb78c7a18fc6354fb58a2e3c327d9c72307923c5c61b8eea9f6337ec19d8e869f5f19f433f8c6e9ad30f446b44fad9e7209f414587251f571b4c7424c8f991e1c5a7d4cdfb1d0939ae1428e6a9f4f054c0a88c689f4b1c840178f9c9f4703bc76f4fa1852a0a4c6344f9f827a04fc6364f9d8e4206fc1878eca9bf737ec1a287249f3718ec68182ff0e493e66136861f0e453e5e321864518d53e5625a871a9f273e4c30882690e453e4e30b872098971844306860f0e421c5c18380351d49311e6238c4b1dfd330666085230e413e46391860d1bc5) (q (ReplayFast.packedGroup 6 0x46e61048751040946de25c84bb18d546d652e8de914bd43fe13790fea00340047f951b3889611446d14f5b938243b44df4f7d9efa3d6c8d889369eb73d6c4a751b19282250c3b9892ea1d32ca48748b2aa35f3a2c3e88de0a17f42fc38f51a389fa468c38f51ad8886112463751ab86460c6c77e51a987c241d25efc0611daa2f7c76d500f8516403a8d3c11120ed3c2e3928f0b0f863a7a8d2c3c11ced468e0458718a343247c7a5894b129a40fc4978f50a33f1c7c03f81911b4b1c7c6d28d449aaf355c38f519d987e31ba8cdc71d0de612d47e590031e3535b62e78d6ca3330e940248718a0cf147c83351979a1e31bc29585c0995313f46545195851a0a3c8af4cd58b1218ac2fd4f618e3e36c43af8e7aa02f1ca41b590169ecb3d947b08993132a262c4bf877b12f93d361b28ded1e41332639286d31bc1405677a8c2d1df1425638f811b2129337e38c88ad194233626bbca5d14be39642b88720992f325c6bb4f7b992e3dea677ccef19bd3df67ad89509aef35dc7be50239aee2c426c9cd9315662b2a823d047204640546648f4c99bb33748118cd5148d464e66e8a42a18f33745204d939b26431a662cacf1989457e047915ea323327c2018718a31f1c041aa871ca31b327c2078718a1db1c6c27c81990e2d34fe69f90eca2bb30048ae503da07a1c9a6bcce291af13ece7d9871aa0bb078410e905ca2e318748b8516b852e45aa7c7cf8f0e5143461a790d09bf330046fc507780e641da851d0a30e514186830871aa3171c7c27c810d1a89341e68387249ca339443904fe18b163f82872c59121c944265948b2b1c0e4422874c2e921d1447688e871ea16742cc39150bba1761ca28c4c4b307760f4c73b504984ca41227e3cfc70e413d2e7ac8f4aa30f183c2008600a30b3de439451839d0e46061b687289a0b341438e517f9b0a377427a8d1ca2fb38bc0d08e1d9c3a1c728bdc1a10e393a0e3788e889b7b1c646de875f1d0545e636a8e86a2ef0a341478c68a2eb020c76b51738e560d9473f5171879645ba776cded1dd945be29086df0b4145b62908720a0ab1cac2bc86f120a945ae3958f39051a1c9c8b4c6f11a41459e3948d0b22cb0bfc7595163959a33128aed15d0e4945860228ec89d5b11ac2588eaca2bf0244634515d9f5e117c7854ead88ba3ab2782c7270cfa14ac782515b8e560d9c6fe4d05834234128acce2f1fe543ce25a90f29c071c6c7018e8ca2af09dc1295155811e3b5a8a9c083010e31a2848d0911ef545466ec8726a27744e489d8734a29f336c6698dc1207e24ba8a0d1411caa1c8a8a6c60f0c01452e38c8e670ea2367a8a4cab7228f431c5648d92a28b1a44595512b83ae44ac7274d918e32011c6c85143863a1c9a8a0caad04922aba89fcbc517862314461901f01921c5c8558718a0334064662513d9ae2368c393513b94ba086452f513994be085c52e4f899f12411a6e6c5491b9944de1b4871ea00f3c4c3dc8f189bf737ec38d50d5a1aa10244418cd9115e22b48558075112e338a86ac717113243544419006a26b1c640d08e66a24f10141df84b3224d3b3676687169c071ef47015133a00a034c06c8df0a2631c744be8e57225f261c4ce512d8e2e2264803500b9bfe35dc80550e38812438a895c60d0e413aee30287b30bf541a636a906897e341a43914d499b9e352439a4f1d9e3a2fc475d4c3b8e3a41d461d8d4e9ac7358c38e51298b0e162c63551278b160f7c73b51258e2e01d40558ed2a24704845d881df005a442a730c0c1018639846844e479346391c4be8986a2431c6c36a83c91c05447e306857f21363724635511d9cf61d6c6a1511b829a053c74751198e4e18ec88bcfaf1df944562c491138c5639b26bdcd7b0e3137d63788df4a2233ccc2c48e6ca21f021c764510d836a07e2885cc691bde3b22884c2d90e69441e2bf860f0bf936be5948b2b1c1636ba882c993216e2652881c191026535460e68d50a2031c84721877f1d4943a616682e70e4e31b434590e8a1ff098c39a50fd9f26180287dcd77161d33360798ccca1f30f1c6374f8f86423e3a87bc2db0d021c9a87acd3d0b713cee3928f3b1d1543ce37a86c899830c8c18d87270de23c1a7e7cfcf19821c82641cc830e6d43c67c985fc991f1c9c78387bb1e0934ce6998c8ea1d70c1c87550efa10a31e463650ed8e4e080c10383230a5e3bfa875c0350261379639081d71bc943a663c8c6ea1cf14b478650e58c86437a871c6150bf9438639082671f99437e2a38fb4a1bb38bc78d50db8c761bc436450d9826a435e0738f3b0e49435603c840f0e31434e38c8e671b2e01940208df098bb3b947f68c5d18dd3f862058fe0a1a31cac81385891d0d38a6714814f0e392f6e7688bdb1d9d433e38f836b00fe4162866c941128605140a38c6c9bef10e46fb4d238da6348c0df8724a19704c45f48132991b030406187349b171cac19d8d8a9ef30db41b28e849acb1cac3798d64a00f3364671908111593bbe7c98f3304961812835c7230daa41aa833c72320ce3bba79bcf37200d3d4e79b8f52a12342447bc5047a08e42446464cc39e6e330a6c9d0911b253d666648f589c4b408c7124e219992408c80a8e2114a5337e8118cde9e87332480a8f43136933768118cdc9ed3408c7b44ce59992339270dd0151992386a7adccc91eb5) (ReplayFast.packedGroup 6 0x30c287bcb2921ee2caa665cccb196e387c93ace59146549ce89d92719e7e387a937c51521cd49b625884b318d549ae5ff8d0f07ae366a859c5c9216549a6390825d1d9535564c98d5513293c26393852b1e1145ee38f8e29096a45ec6a14fb39f6631ba784c68b1e1136fe2958dbea4cf1c7c04590129c0b148470252658e4e119c3468d80a4c738bc88e4f018d163c02630c7250dbe147c63091e8a4c310046ab87189833306468e525f896a1c6a92ec3cb193b1b7c64e504594921c8451a8e592089496e3078ef89fc70f2c7f14c95992a435c76f52599aaa31b2630cc611d3548fe6d38e63247d495e48f91fca053292451f8a51205149563188e90a4a73f9463750f98a42378a833d06721f1494625384ad18dd409e813834f1d1139ce6fb8df907421eb4739524f93262672926cdf71a39492e36a871aa45f3c5c9178d1ca49313dc27a8736a48f37cc1ce8130a16312e425d90b0a48b491438f5235805248d2922c18f033639ea921c6850d121cda920c40707323be2796c4b31e592fc628c8bf0a0631c7c0c790309d931c840178ec903fe390a91fcd6b1b1240e2829c727162e2c748294f559eaa3622710c0e322bd3cde3078575229d411e18f909ca29f1004650c62b0c05461e2ba862b230d47f68fe8ca1229d487e90f8ca123fa411a910d2211e6d387e90f8e1e9eb747f46508f5b1c413d0e65091fd1e853dbe90f8f6e9b2b487c6ca4e1b9942386a7a4d21f194247f47ad8f48999732848fe8cca99cf32848fe8ce69e8332848fe8f409e9f32847a74f45994247f47a250c9994247f48644cd3994247f46694cd9994233626e0d1fd1b813cf68fe8ca11e793d7e8fe8f5e9ebb47f47ae896512f535ae9108d6a9b1348846c4523da43e29f291dd1fd12c548e68fe8960a46f487c53f4fe38c3a3f8a91ac03b1d913c7e3958f1f0eee39fa919c72708ce31146c052318e4e119c33f8d80a007139c8014d35805e34d2917d05b1d954216390825d1f9932de8fe921f1942292465b50f7a1ee31ec842522d99021cd2915c45d199133ae6758ceea45300d49144ec78f0e3b1a914c0e3061e04c2913c52123ed489607580e11dbd488e390830f1d8d45e6395857f22f14886910872716ee1bfc5bc522196ee463c5bc521f94e6163453a50a5931a391a746c3c51d1a3c5a7d4c33b0e5637ec7d487d51d0d3c5e68e87a31a1931066228c409aab13b40bc871c9d1b3a346aa8f169f47038c7d14eeb8e4615d43078eeaa3fb255c7148958a1731c744bf898b2171362e3958363043e362a7cccf990e41486e5e78c6c9bbf00cc1089100a0172aec8055203a1f62c828fdd1fb24061caa90cc0391d9547ee8fd871a98ef3d1c71251fb8b12314c6278727180e300c60491fb236e14a463b8f0d191e1c843948faf0d161c9417f92190e4e47ec8db85290b12313c6018c8f1e1a30242f38ddea4333a2414192191b6e17746ef52198e4a06fc90c51fb8e3e16248fd8e2924361c2c8fe92090e32064485251fda4361c2c2c491fb1c5247f438b50498326412290ec71f0342454c7f951fd989e31448fe87290e4e1c7c6038c03241214ac38c8c8f03423ebc39291bd050a0a1c8a98ff2a43716249018e88a4330cec7615217837e3aa2628cc5118be323a90ac99302ea2652909c17912ce26544b8912ea4231c7c0d0808b1fe5483e0d0810f032201d41b2818c98a7314c6308c8ea41b068403a909ea41738a438f836d23994826393852b191e31846df4c9f9baa3aba896cde71fb5336e6508719115a42ac66d4ce39942338c8964ca19102220c6508c9f0e31316e4b989872395313e6278c5b191d38a6714871ea40b431c52a52078e4618749035203a4064812903c3cb1c0948166478c070e4e300c7d7872523f21c7a805d1632015480e2958726a3f71c9c8fd852b191d48066f78f2ea3ff1ca41b291f499c7338c66c90ab115d47f639083990a92185477151fb8e4e1c746018c071f5e1c948fd84b50e3547ee395871f23f31ca414183651fd147de391860d1b6d47d608791f3860e3aba8f8d0ed1ec13e867d08d829b0336043e28efc9fb31c7427e8fd8a0d33f3c0df9068a3df37cc68e803921da04c28ecc717017e47628f6ccef133a26ca8f2d1e51d1d47ae2548f0ea3d3183c8f45069a0d21c8a8cece5d23393b860718ee0a3d30f2c2d04ddb81e6376a677cf5b19dd411e7ad90469c4b3d6c7124cf19eb633c27b3cf5b1ecd32d67ad8cb499973d6c6654cb79eb632da8f3c6f5096a3a3a8f2c7bf1d11478e20086150c0d47867149184a3bf1c7c0cf8d42a3bb0ce464451db8e3e0d948e651d98e2e00c476951d78e5209f48eac3011d61474e39586d50af23a528e8c1e519470c846d650359342391c72b9034a1bb35146d290dca1ef43dc6518c6c9e733ce439450b7a16e1c6a8e7c729060e043c75951cd8e3e429c3ad9010a397267c4b38ceca1df328c8774dd58612375439051c98e4e3bfc3e88f08a38b18ac8e251c789fa11c42715053965a2cbc6ec8b071f1543a65948b2b0d1a43a2655ca5d14be32ac829500f8e52403c3b78dbaa38b41e463585490c0543e687c8722a1df43dc87751c38e3a06847558be71c31470603a8718a37f43b47178e7aa1f343e468850678e46171483351bd8e520c1c0878dd2a11342243934bdd97ba3aaa8ddc0652295)))) (q (q (ReplayFast.packedGroup 6 0xf2c8b8871f0c1a14842e1931721ce4bac79b869d0d3e0e6c38c8ee322a6307c9718df3080e3c6275fc5470a921c9c38b91710e3e18342e1931725d61a7434f8f19029a498490e90710e313c66393871d0dfa11c489391c918d616ac78c8e1d09fe4072786c71722e21c7c0878eb320ae375418d93170e4d467638f918d24c21014209871d1f6e4c548ce84711d363c3471486651d7d4c5e29086df20421c5c70983cb0c1a172462e8d0f0a8e0e6c6539315080a37ca98acc6b1f6e11746f0530f85320a5c79c871f021e454c971930ea54734d46344ec99c9230fa989d0cb18d9421639081dd21094b7e39492fb25be4c4c38f810f052e0a6476453138e3e46f439052dfa5f61ca438d87170e421c7c8de92df06360a6414b8f3907961b7c08783232626053490e92a2a6271c7c087930ea62311c462a52df86361c7c39091bd05320a5c79c810f064649849874cd783ba023c0488ded239d33a66748cd6a5471c6438b860f0e4e48c431592a31c5e39ec8768d1d084a4b7a951cfe51ce6343c9518c6e9d931c7c39083071bde3b24668530f8e4e1c74238871f0dbe4b5c37e8d810e323bfc8a98d3519a232b438b8f611fe60f2c30790ed22fa380c2d586510b41493e38c8727246218ac6c08e731fca3eba832c7190c564192959d2b3249d4c366c687af1fe14c2e8989282a35b23148d688c2a613128c25287369de70f6477953078f2e39fa982c1d522ad4c0e66c8f50a60329ac91d52ff9532331a97ec0671dad4bde5868b1d166637fc6d38ce925ee335a93dcaa71ade49ea945c71b12ce395c94552fb8e520d9438f52f9961a2c745998dff1b4e35ac67992f7a51e330c5968b2f1ae22c147c552f59466484a8e5caa71575484e711923d14923cfa8fbc60d23ee3bc63d58ef0a56725fc38e92b32426472a94ed29d12813dbe59490ef165549464a092511285337622f8ed897bf1c5c5ef87229f4305545db8fa0a2472ed45d991229ecf3d9c66e4cb5996a33727b4cf671ed1338665a8f689ad735ac6704ce99ad633a291bd2371edd4bce91b8a92a47748dc5484f7d9efa48ea678c9b919e148e64a69238a48f491c38b4e099c121c5a96ed2dd0e55389679c8dd29e9b3d3439550f9a1f21c8a93bd2770e4549069208716a4c346349304ddf9bbe1c82907c14d241d47d68fa8728a3a3474439452d19e720db475a515d980a4572888c27722213cb61df8f2c9fc73f8c39151f19c5247c278bcf170e2d36066c08726a0bb09fc82e5199a33238bc0548ca49a6b043469a4ddb9bb64b448624ec9821a3b2275bc031017e04fc01f8eb6a5c34b84712500b954a402a61cc2e105c6342293dcabb156e49ea65ec3a11949333e1cf8ccea593231446192c9203d490e9218b2aa5e31c94978872718de3ebc65e8c391b014bc6393867f08c6360264ecc9d0e353ff61ef8ffca193432471252ef85c60b846365279a4f22ca273cc6851655316e4ce8ceaa0332a9c80c4c3f987e316a677ca99154139ce38c8c031ce53d0e7a18cee9e331c7423784b11e31419638c83e10e4e1bf48328e7920ea3ebc6c08f0708d214ac6fb52ed880a101c63552558a0a4952975d23125d3343c8b852e79b823922935cc0524d54b9636f91e8a5c71c7c0d0814d1fe54b864b390c8a2ff45fc38b52df8e3218ac6cd8d7b0b8a37da96ed1b723a54b6638f836725b14b6e21e8df7087e119c6e58d80a47f37fc661923e9cc737fc73152d9829a484296bc71d0dfa0f8427e84711c3932be6578cc4a5ab19ac3338e1ca343468491c523d94d248f2914c191021248a27d9ca3d255530fe965899ca1631c6c62c90b1187e3eca969ccf503f138266fb8e091be547ae27d91eaa0732c2c6ff8b1d1b4e2cb46b59038a427370463f92132199362646280cb1185398e6d38cc31ad6398c6708d8919e54b4686b8e9e9d7f45f47f94ec38e4a3b0c3b48ebe9a6b021c69a4fa382063e8a967c8c324fb033493e4c15a00613542698c54983b307460a849aa59b31f465552cb9cae25fa708cb291656368c17482e71c214b2663f91aca58f1c7c88e8d2900fa32b2962c03324454b0e8768db0a4b3264c4ca817524b14b0644b8717123e1c6445690ab23f94ace4bf899d23964acc8824f479c4a3d1c95fc993132a44140bc81751c954af64c9899502f205d467a52bba0462c8295cc0391df14ade0c7818ca56b28d43908a491cb249c2959d0371b814ac6341906c9833306477c4f0f89563c3a957c71f1bde38b2956c71f00fe38b2955ca511d95337e66f8ce320ee225a954c0d722654a9e63e8c6ca54b26dc67852a38a3e1682950c94b24714a7e0848ddaa53b39344a14ecb94ce48f2878c72b0daa12ec7425103806a440a65fccbf1f5d49a693490f11d954a6e3068f269d931c840ec8ec8a53300dc01a8e98a52f12cc8474ec584163b1293cd27916554a56234867f08be139c76c52939b8225ca948cdc119d935de52e8a5f1aee15b439b5039a072330c947ce631b114a3651f8a50a51733b463b528994ce48f45465029a05248f287cc6d121f14a1e4a08943219a31ec928528595424522941c9b319dd4a066e08973130d49fe39080330422390a93ec0cf0e693a9e7538720a08b411491e4ea79d521d3c7534f459e8a389293dcf7b198a40267bf90fb2012488293cc2e705d231b293bc5210da2) (q (ReplayFast.packedGroup 6 0x439e28b90e699cf339c8258c76a6c71c5c30a9070a6c338a40a68d20a6bf1cac25a86f31a414d7672a8a84a6b73cf494150f5a1ea367a9accab9228d4d5e6368cf5038e46e29aac0611d994cce7389332a1330c840eb9098a6a70d9438f4ee18e4a0c047708724a6a30c848ea534f8da6436e2c490da996735a418d846d1dfd398e18e9098a0a72c5c5868b1d20a62ccc7314c2f985e3104637533fa67e15946594ed58e2e018413080d31da9458687681911df1430e8619160a06b25c485c898d20694d3638b83cb0c1e347261fc36523053cf66718f59126e4a844b98f3d187e1c6a987c25b261d318e30e8c62a6970bec75752cb9e824b2a864c97f2191490e9218b28a6933ce41418e949f2b1ca413e831d1d693f1639185811f8949ee91d8f7324f5486e69e842b1d01432e7e490cb2435477e71491df1f2a1c7270bc30d1c2d3c5638d86d31e2930a66148728a68f1c7c0d090331fe54d16183908aa6870c0484553418e3218ac38c8d15069e1c741f09074a67f40742b38cb2a67b37348f1533b8c1a3734793533984ea0d3473453378d1e41b2680cd011c3142be6ca8f7097772edc5dd90ae9a270974689930ea0eb41d46a750af853242ba99ac1071f3e04ea999d1a718d14cc62ba862b25453fbe7f787209b7f343c6df8c6ea65f0f8438e532d8daa31ca995cca5184e32fa994c2d905a61cd2993c10723ad37d639585791be94c9669e8e2f22953fee2ba8ffa9d4b083475251d5820e4752778cdcd18b936766ce8d0f1de14c8e59c8dfea64303b409d5145a28a2ca298fc3dd0b7132fe33c867b197d47ce08391f2a63b1b7c98a4ebf846208ac73f52a38c1a3734301512f92e244bc94151bb8e3202f48dd50af864242bc9518daa9cf339e459452a3822e31a2764c96712e23b2438d4c739d0e1f547424de1933a33c2977c8c51186032c89f92ef259d3c4e1f08f12983f1c9c31f846f1df930f638b861d187935a619187289d1738a47f952ad8e3e0644956807f1c524372903c7c9240d45fe5359236a5d731dc72b871a99cf1c6c6738e5718ed3ed61b2857f0e5545b68b68e98a6330a0c7f34d638aea358a614c28322cd4b7e876819125be4902722ce4518523c6a8c4c07520b14c5e38f815701063fca61ed2411921473e797815502ae473a614cc291879492e6558c7b2369468e71791a31fe5473e3948d0b239d31864b89130a4bf33cc39452ab949239649554e918c521bec27f8e909ac71c746b187270e521bf497d872b0e3e497c3928c612496460c25a871a98c31c7c08787270dfa1c6c6308f391fcd318639584b523a5497e395872724be41526b1c31b0e5130f677e8c55187a31ba945c97d25161c72679c1dd239d35ae6b58cf2a5f74bec087871ea5f73c34392828306024bec6e952df87961c5a706cc6b08ba383278cc12b21894b3e96788c4a59733ac9658f42a1670f248594ca9986231746db4c119822304c6544e73980239ca662cab71989412e8258e149e1b4bec3948f0d1e32467c96f530f80ee455a8cfc71f021e467a96fcf191e1a1ca497d92df052e0a64175930ea5bf4bec39492df1e1a3c646b1871b18c2043c38f4c618e4e3f9c6e98dd50a421b7c810860d0e3e06440a6920f1b4a447438c918d1c5e18ac30185490a8e4c541e183dd18c21682987c71f029a4aba961d19314a9467661a8d7a9a972ae46624c61a0ea343a653cca719794b3696691b49ac70c6c3945077832e4772986c71d08ca139c9864f199e321ca438d8f0d25f641dc38d92df0a4247dc3948f190e4e3c3419192fb1ac64b5c38c50778e3a1c9c23883230f1641dc96b8718a0ef1c7c087872720ee01d466882970446403437e91c89ac71c7c0c8810f0e3a1c9c23880751ec241647148e2f0dfa358c2d591c89e330c6c3944ffb8b923fea6c6c7af1b1939be7379156986f3ebc7db8efc98c70f1c2e485a0a6371c5c1cd8ca71be53c363948f0d06361e2c39392df0e2e1c6c8b892fb0e524c6c38f860d0a420c8c631872725be1c5c38d83cb22e21b7c97d872926361c7c087860d0a424b64045871d08e230dc39387170e3645c498d860d0a42101c2028f19080e10147db871b07961b7c38f810f239e3acc82b8dd522ba3a647f68c611d36352c8ce4c37986e0a5c96183230e364c3c1418f3925b24c5a61bc71f021e1c5c8e78eb320ae3754709902118ba30d461b91891a3a3edc98a90ed23e23a6c98c8fb498c71c64200907118c63ce49754c638e2e1c6420083cb0dbe043c8e78eb320ae37547098ee5204231746318c3518563f4c6bd84f70c5e45fc7458e9b097e35a47db4f0d8e521e2c39492df06464bec78692fb0e521c5c38f91cf21461c9c1418299052e3ce496f852106461c6c36f915d183e1c5c1e586df0c1a14842a485470aa2154c6308de108ba31ac7048c7325461c6260fd30f1e6e1c62786c71b1e1a3ce414b879505320a0c60f82831e720a6414b871f021e3afa961c71f18e2490465692c2a633199486e4f1985061c9c7db92d90e360c8c98793178e4e1c5c8b88521262e170c873869d0d3e3c6298dc71f0e2e183419185f706361c6c8b8931b0e2e379c38f91f90e363f8c10f9171021e022c8ab825726323ce414b82991d7d4c6e38c907126363ce4975531ba3f2379c08791cf26331c9c6f38eb31baa4c5a60fc7270e2e) (ReplayFast.packedGroup 6 0x3e4263fcaad047e2aba7a1c4970926360277ac5af191d3a6e74d87b71d41390e2ff87cb0bf9416e3908267006a3e7276ec7230682091476e4ea99d52416c721522f9a1a48ba721c7211c8600e471f8ef499d7347c9c04fe1877e3f828f7d1ef1a3a1c82764d1fd12ce33b467191a11d921c6c6758f431aaa441463f90cca2cb45943944c8d9ad23a8a730ce6105a20b5c6464e4d928625044c989951aaa13cc7264ddf8e420c1c0eb8ddea5f31f0c72f5311a6221c9a7c2cf8525f1485690a8c769947075c65152159aaa48526e2cf390c763712610ca8d259a3b2a8e8c729023647426bfc7291bce0c6c7584c4398863a746bf8c20a70f3f3c84252159cae441438e8c79242a31b27a6ccfd04ae3d3299cc1a3063e4ce2931d2631c393f6e3948e711fb54e16714814d1fb149ee3948e711b552ed603e802d1769424e2c49380987330e46464c61829a1c6c4b38c60991306546444f038dbe13ac2ed86931e053f7e6e18c79196135167178d449b7336e43954e9f9baa374a9c1d18f0dea363a7c8d12921cd4036801871a9b733e5c3698e929a13096c6844d4d9a9a4aa2847c72b195a4c1a73ac7c31dc53e561808f94a4433ce47db90570e4945b6390860d22d94db639481e5201d43f612b90fc9eef3ddc8488f7f26da4882997c7191c5e067c9978e749e9b022c8ab52f19c524bc29c0c6f11d061efc7474d2380be2f641338d229c1f451c97f8ab89a2b38a488e4d7d8e3e40cc8e6537f9e7218ec7f48724a5e30c9c7474c23a31a34ea983c72b260e37f2612c899012a225a616c5fb1d7618148c68f931a114aa63928c6d1be24aa28b9cd631d69391e8d99242a52f1ca418e828b1d6933ce10f930e9e2b06b4023813aa6ab1c941808d4c9a131c5c684935518d93a5e3908e971dc934366868f171d0b00e43904fa58e42077c7d24e7787760f4473b505382a2054c738518fa31e1bfc39350c38e3210043158d7aa4030a64193829726a6480438f52198e42075c90c4db1a1da36c279ecf7d123e3392965d2cb0e35344e0ea8d129b3b36743915315a62a1c927a1ccd31e8548be9178716a6e74dcc38f4cd399a63cf25dacbb521854d6e669935aa5bf183496f531ba6361c8266bc76319ad398e7318728a6a34d4439450e78c7a439a993c31d264d47568ea872897772eec39451f3a3e61ca283bc26b20ed3ff62bd8ffca043408439250b3a1661c8a97cd2f920a549be2bb926ea44f489c3914f21852a05448624d8f8e56363c7904e938e563a4c3e68e84a00f401c38e5099a1321ca26c6c71d1b1a3c6a90dce2f2435469e0f391a69f432ecc7d04cb199622ab26d4c71f029a4912741ce830e552f065e08bbd2199491e5e38bc321993fde2c98ff69a3b347487692469f873f0c6d48f1498831c6c392845f236e3e5c6208f0aa3ef47dc39152c1a5821c6a7e3c72100663f1a960d2c10e561c5c2fa85e90bda09446f38cf325821c5c94b871d0e5612ec2fa824f0bda09446f387290e3e043c82b87251e3e31ca679c7290e3e022c82b8cf30e321c94390933d0da6191425c8e84a52f17b41df92970e32022c38f52c1a5821c7a751c7291b561dbc75152c1923e225c67191a101164b0438b8719215622b404780910bea17a412785e10bda09446f3918d0e522ce482b8cf31d72043c3908a33125e36ac9b58eb31ad20c1418d831f1c8e379c394810f1b5633cc390831b0e4e35a42a4936b20ae1c9438c87170bd217848b98c2d0e4e152439287190bc230946118dcd1f6e4bc4838871a985b35ec616841508763ebc9bf8dcd1f6e11b46be91ab18de34547079380a2e7379c6d5872906361c9c2a3854926d61c6438b85e90bc217b47f591731b561ca418d872726d610e47a6937d0e353d36392831b0e4e10e47d7871b1e9a38a40a6871d211e11c47db8db923553d36392871b087239fc7a68dfb1a2a3f447db83dd0b7234c48068df71f9e40828b9cdf31af6153438d872525ae0f7478f93149c8f457c6568c75267a4dfc7f58e4707a210e46bd4e4787ba1c943938faf1bb22c5c5248ce51efa3d744bb8f6512e626347238f69160a043c73b91731f224e0c74f86bb16ca39fc38d89671d920cdc94b8cf10e3a25fc4d592451fbe431c941913b14aa16f46988a3d21263db411f8c6f24a244145289237155a40846658ecb0a422a3c93d53839a2a1acc7a651739bf61abc8b9538188b63c2a9bfc3bf0e354df6392863b0da63f426dccfd11a2a383a64ac2ff21753a7e74f8c951df931ce395872918e63a143938f391b714dee31d8e829f8f08447e34c7d98fa370a93dca8524f54de63e98e8ea6ef31cc3954eb9820e379c1908daa9b4317343138da09d7b1c9c75e876b1d71467e38f836b233d4dd63d38f14a55306f47614cb1955e45046584e2b8e3237dc63783d71c55418638d86d320c1397672e871aa26744cc95480d11be14d0e13e836b03ca4d0a74bc7a31d2d39761e28e5ca6e706848198d42a6e30c1c8805103860e440a9b7c6d31d293bb67768c68a42f1c8417f9216a6db2cc459090fb22c633bc55e536b8e5237547594f1f9bf61b4c78f4fdf821e491439a8deb1fbd4da679982770b123aea9b3c10f0e3d42fe85f8eb2a6cb0a5c14c8327255d412e7388dbaa38b17442eb8736999b1c9c1a78ccca58b1c8410892c497fb2ff45fc8bfb2389))) (q (ReplayFast.packedGroup 6 0x2fd61b58bf4a6f74dec3954ea19d421ca297cd2f90e4139de2058e769947328c394532f834e4cba611ce2918452ed60ec8bb4a127424c3955189a3121c7a66bccd70e5147968f2872aa0df41bc38b4dfd9bfa1caa766c2651d994c7e315931ea5e33ce49785327a64e1ca27fec4b31ff942de60090b6a1cf151c2c390e6a5a74d7c39353138c764d7a7cccf990e3d2f3e695933a9a733d9469c4bdb97b62f3c98992d29f333e644568cd91eb23df48d08efb12ee26ac65a92a512ce40d27bbc1911eed4ed69528cb4a2cf39ac8b34d399a7232d27ccc91f19ca3df44d58f99276a43d451a91a11b06068466c88af0e52433c8c4836d22293e667cc8cb5254a43344b38974a76b26ac48f8ce51efa3bec4bb8cb5254a259c81a53b399b23d62866c71d12fa395c86653b1817a018405150c987c21bf48e350f5923e33947be8f5d135633847b2896712e93bee7ae89771ec93e664be871d1eba3d8c7b28e5712d225d26e0c72704fa3702975c61d073245829d7cd51275d3d067a092ea9c671c5c7198f991df53cce65c8f3321e94bae97590c8a75f3f3c7764e4ba27e36247258e14a3771c6403a81a12375381636f8e04a10b3f3c2909084a62706e41839312a7374e6c39553ad87c218ac2dc4e658602041c73253ab8e4a1b4c31d937d18de1f0c8ae4bd797ae1c729d4c94112862f0425690f6a22f445c3934f3fa31a350a91ed23d14923cfa9d3d34f0e493f7680787269c631c7427e846b1c6140f638c903d1fba31ba9d2c7190c56326a66fccdf23414a5e3948107252d3f9e7358fe6a0df41bc6f94ef58b623bd29d1d18f0de2363a9d0c2770116087c129539f99d20db46b550d58e52077486a50b7981242da734c1a1063609e41a98e68a5fb40cc97e539d8e52075c807539b85164e2293aca491ed63db493a90c6a6970c5c9a54de38e46378c97d5351a6a21c926a0cd411ac93ba61d08ee89e271bd478953878e4643e436893869bc73f3c6f153998e3e0dac8174d01a31e1bd46805387a70e378a7bbc10f1b49346665683651e5d3c560918f149a7340d49524dfd9bfa1e6469c4fa79f4e346295bc19d256d305e18a83190e6939de2c98e7698871c845ff839b18863a7460b849a9c3f40846545257a4ae33b264fcc9f0e5148ae915872498fb31f46584dc18e4e071c1648ebca11f25fc4c34ecd83260d7418891dc9ddf3ccc7778ebb1d993dae7b58a4914a9394672888af19b246846304f1192ce40d2728ce511e2238a47ec87269e23053438f500d8e520c8493d4f5199c63d42728ce510e3e043c3944e518e3e055c0aa8e511ce21ca2728cdbb0ef21c7a76dc72300c208f41308eda9d631ca41838eb09d371c9428e867d1d354be697c8e50a5674acc9414c618e3e26ac6309282a54f44fc6c492a71c2934c649b92a09ab34a946788c6113513a6e74d8724a5172ca46ec829d0e49360e66c8ce3115e100444c515b8e56087c8ad4c8f9e720a2c64750d18da643449a7872697eb043c045917b0e35496e92d8716a683066c0d18734a35f46bc39253979ad247d286ac72906d6428a865cecf17b6432a67dc7230aea36da898d1530e3a1c648988cfb17af13f41f08e1ca19b262c4d051318e3213f48c7834f22612f2638f8729021e1c7c393872b0e520d941458bc9219a0c6c71b4bc98e520d949c750cd8e5643345e48a99044616345eb871f21aa28cc3909397160a1c9c394836505164e544be871d16723cf47ae8b65135629246dd8dd32096379c0aa8d8f27060d2c1a393410e2e225c30a914f0e3222bc7b08bf5031e0bec09581270e36259c89d891f23424b3c6c189411cae25d48fe9035125e3d8c94592a51ed24d6c51f90c71eda295c6ac5341a31a1c7438f8075223a1c649a08e2f07c234c46008465201a3c425e4d18d14664e5c582871f0e4e1cac3948365051643349ca897d0e3a2ce479e8f5d16ca26ac38d89671cae25d47b1898b19c2268495290c7149236ec6e98a551bce2f240f18f6b211e32b419b83391b1e4e0c54c834b1ab21c5c03a911d1bde1c647178c75226318ac1f08c9b1c3a0e8c23291292681356638e93830e3646343908615224e356452489670e361c7c86a8ac314662c6439389ab22a63d840c7812b024e44ec48f91a11b063b7c4a08a6b12e224bc159923722623d4459492831b824a2c8148e1e9ab31c6431584fd07c2453c64d8e1d0b0e0e8c6ac4e1f9e7e4bcc70f8aa5151e3dda9cbc72b23f21c7a9cac72b029a4e22866c7290e3e043c8664c9b8e3213f464d53418e3213f49a050cd8e4e1ca418d872b0e3e1ca41b28727051638dc6d581e50e461c84306918d1bce1c7c2ba86030c561c6403a87170e3e3fa48668724a72725044a184ab095e1cda9c8c7251f8a4c5279dcf3b0e4947163948ded202d366e8ca938c9a171c8403d8def1a1606d47e651ffa3fe1ca265eccbd0e5147fe0eb91fe997b0c840eb91f29d43075c8fa532ba6561c6279dd0d71e761f4c7504cbf9f861c647d78cbf197932ee393852b18a6314465d519da33a366a9c0d3810e553a5e62f8e96a45b2ab4557823f245a47129c6c72906364e329c7c72903ca36ea698c3e10c5634c2601cc0718063f443948dd51ba54e360f28daaa71731bc80183d909c540b672a902ca63f162c98f53898e560d3c6c750cd9fc61c6a7c8cc6b1b9a) (q (ReplayFast.packedGroup 6 0x375475a5401a0da41ba7d1c1491f45322617e834304d632229ffd35b14794ff67ae8f6512ce3cf29fdcb291656410416e92c8a0ef0c1483b53f99b124fdc95f4c3d987a45c270fce1f25e534265e28bc3177a1c5c03b8d08a7ef231422a88c2a7eb3d449e353f388aa41ba911c9871e96488c94953f1a7de49c285bc995216e264a655cbc7178a32aa9f7cbff180246d2604cc07181246d29f6cbbd177e32aa78ec7270e563a1c7d6918f1e393996394831d04fa399290dcdab193e36b479c8e9a9dcb3b943904e2394664bd471192f2a7c34f8490d8c989e234b2c7888d58a013458c5b29008a7d74a546375223a48e4b2282dc721006a099c0df905b0f0e488a78aceb51e2a49ea9f4c349066930be7858fbd185d4ba62ba92e8a7cf1cac37891d2a7cb1b542bc85a09f933a147e452e7a5ce4e529f1d23d15192fa649b8be8a7c31c7437e8fca9d830d047604f1581de3c5476f4c05980230147e853c792fe4f1a9efc28322c94f764568cd919b64ecc9de903f1dc14f6e6ee906e9dc34a4c7704cc39d964bca98ec7250a424c728aecd0f22ba330c81053d9a5c240a27d9cfb315193b864bf89871dc233c2812d2c320494f5e5568247155d4c7e51e931ea78f4a4c9e353d5a5264b9a9e9d15d1a1d305660c8c14a63f43d498f53d1986a31729e7c72922ee398a770c96725213ece9858fb29c771ca41458e3a9f4b1c9439081bf1f4a3b82661cf391d3d44c68939130a51f4a3c59c8cc2a79b30046028c0927554b160ab81551ce13b264578cd912ce25c44c3871b0e323b2462d8d89257d4f0e93f93c325894dc69b88720a363360c8d853cb9b0648ea9e4c5790d9148ee49788ad0e2e225c8558f4f1e51423e38d8967096a25c48475305843e095c9825147a28e2c2a8d9d1b3227a114c9215025a602409491d53c7930e4e525eec7190e3a01945ee53c5837e07e2955d2ab25e93706393831b1b812ece3948bb71766042c7f353c39bce3e4c12685fca78343344b49034a5ab1ca41908ea29df728f477d513198d644a429690dea72317f46f3900e97bb2f748a55347880244525eacd3317aa36c46a94f23947e388a5f1c11b0e3d3e168118b211f09359e3798d6697cb2f945f18134a2873ce431d8e3722861ca29c4caad155e450493885d9259947de6769291227e4a727d5cfab0e5539f638f8d3b0ee239f287cc61d21f13ca6949894312821c644568f2923614a8e5948697165546d68da8e590e41303670f9236a2db247c6714d83925e360a98fd23b1c3f292452852b98e420bfc90b91011f264ae2770cc691cd63b827d3cd69217542c638d872307961b541cd83992161350e7178d42a10f0484843539d8c2a453a64ac27d0636075c64a51b1923e3d2a9a8cf390c764d4291cd279018e36ba753c1bb1d4d3a161ce8e84a3a31ca41b591d0986f30dc3934ce399c64a8491c91b11ea14e564b3871b23da4a0c72b897f25213c1e8c7834f1e0d451e8a38fdf156d414e38c88ad21563d3a5f4d03f2541422614681c921113af6393831b1d79440e8818be921d54ede9db90530e3a4e549ce87231f4e379c39481d71c3e1c845fc8521263e4edc31f857522da3ce474f810f0e3d45b68b68c0d2546169c8fb871aa72b0f7c7db4fa7a63e1ca418d8f391d454e7631d872b263e4e747d3871f0e4218ec98f8f391b1e0ae49db90530e3a1cac69e939507be3edc63887290636403c0878eb51ec204ac0c88edf0e2e39c467c84070c2a0e648ba8d3322c13e9e82993b70e3a18ec39583df1f6e31c498f8729201e078c656871ea0a74c7c9ca8e1f276e18ec79c872b069e1ca49ce900f0e42379c0f381e320a63e9c9c48f230b1a1c8c6fd860d244e169c301918d268d4c7e31d872b0e520d9438f53958e321c7c31e863f1c3e41e49db863b1e724e543348667263d4e56394831b0e560d941f0871d272a1c8c99891ff0e41387e31d872b0e520d8c9b653b78c761cac3948f39276e387c75183650e3d387e38f872903c6079c70f863b0e5619ac3338f3906ca043c6568dd3272244c488e8e2f25aa1c6a898d1310e2e10142038fb6a2631cac0f381e3195a043c1b28d8f05721c6c70e8e2f1cf6350c0958edf22614e4631d863d1c3e1ca40eb87211e721cac1b2810f1d3e079c0f18cad23f219ac333871b0e46148470e86df272238bc96f8e7a9c3f1c6c31d872b069e1ca438f83651e7205347918dfb272a1c8c2ba93b71d464e7408791f91bce1c84290860d1d3e387a9dfc17721394ef696590b8a7771cac1b29394a773491c9254ee58a42183477253b786361ca28d2c40523494cd618e933499b33364950923923624c0a6c1d3b3126e48e448f9302a40f481c3914d39923e3d2a903c5210dbe481c7f14f5f9ebe34e29dace4925963d9486693b49ed739249658f6521724ed270dd3b31c3548ee536923aa5e729b4979523794da48da8c9d1931ed543d68c98a56a18f431c7b54efba18e295a678c99f19e14a0e4cf92829e7b3cf44ba51a19e7a25da7aecf3d1eb93df67be8974a5973df44bb4e499efa3d728fed1fd1c9133b68fe8cec9e9747f44b94ce399c63d2a7accce31eb1336666c8f4a9f4f3e9c39552fd97624bf2675cceb0e553f9e7f38728a7430d9c9d0504ba0961ca2669ccd32595381670287229ccb3994394534ba6961ca298cd3190e51) (ReplayFast.packedGroup 6 0x30865198721263e308480453cb8e2e1c6485588ad112e25c481f93caa47f48fc585904c9fcb1c643158fe4a82335a49184f638e4e376458b92ab1c463dd480490911caa3d8ca0e52439ef650727b1ca851ec541363938b171bb241326abc71f22a6355a9accaa1280a352c9ac4c819b5e320492152b19bee1a1c9584f9f850a4592958d2b11bed3e567ca87289e273c4c38e543984e650e25e3cbc3178e3e7a628c72904fa3e3a718ce310e39506e5838f7521222c5c392941b151a406c5508c5099632c1c3928bc7178a32c4a084be3a302328c5f187289907100488a871f230250b2a07d40f190650aa99ec62b0b124cf28c0d1810e3d4d669018b3126b240e2a16c72923a20c8408d8dad0f9e379c9ce4c4f8e520c8408d8c4ea16f33644b888970e2e261c8f69283216e50b2814c72926a64c62741c5791d05394e7298728a8673df47b24da7951a369a6ffd43718ed413e5838f591efa45b481a92a51ebe25c44c391ed2326365452490251eea4244392901b22c6480c7c1904f1f0e2c2c6b591491eaa2a846ff8a8d166250cc8145435842250d2628d1632292480c585904f9f06413c7c04e538636475a5fccbfb17f2101c729541b962e1c9c5838725155a2abc8a08e550bb243a4542941aa17b42f4627ce711b59453e30a871d0b1238c46e6914e98a7314c6278c509e03101c7804d658bf2101c6b2543984aa094a6d3caa11b4d40b61eb8d7aa81f387c7ba940f285240b480d4e6f845a08ac7374f01880a347a628c7270a5631447804e31897a38c2982c08b2609502e550940aa2b3225c8ac8716a86f24bc44b891f1ea247daa17c897285e1c5aa1ac033278950be38c88ad285d502ea029163160e1c9458b94291652480c932940aa82349e4a085053912e414c38b52cd918a230c89f844f25993e1690f8f849e6b45fc6068e591e6950ce5948e0b18ee4bbc92b5431a2c650763938b17283947de48f91f69f1b32ac6049286a2b31c6445690ab24ad401606390049c571c646378e2b07ae46448ac8d5ea5ef2c2c97b8f8d1bb22cb26d3d163160e3dcc8a48f7b1b4d35962028d649b1336247a051f7912e1c5c8fb9290a85f42ac65b51f7a05633b48fb8c071c29305e6f58c171d69451e5988dd9228d4bde3938b1925ed50b670a8cec9e2f10e478b51519ae245429f8d3f118f9369e5838725161650248278dff1eaa369c9cf542b9eea2a14a14940f151a406c76593ed18f950a654c8f7515425014a074bb58e5612d49974f2b8e56164479551e78e5616248f3532f8e56162437a91829b671cac37a8db2a4c718ec9e451d38e561bd48e94e3ba34242e26d9c5791d0d476e79e90cca7931b5425a86f3279150567aa939ea8173e0ca058f8716522cac67482e9282a3d527b1ca8d22c62a847b1500ba1222a347bf8ecb1f0e4fb49f78d6b18fa402aa06caa1239633147bd940c9f033e1c7c04ec5852e0a64762871ea7ff4ffc5284ec59bde334297bcf8325ed46a631591a8a83f17e45615427a3fa47b26e8cdd1284e1ca4a0f92d6a84f1c7ca1383650e51509ea1385751d8a374431587270e3e476c6d9938f1c76379c390860d0c06463471651db8e3e046c39454279d8a509c38e91db0e51308655691411841509e6e883e10e463b1431587270e3e509c88e819f0e520a2c9c192631c5a4634249932e9c4f2cc47138bb4a84f1c7c08d87289d8b1c9c38f815502ae3b148254ed3a5323b4aa12d0791cd93b1638f811b0e51507e38f814d23b52ed65da941ea83b480c6ec941c9c771ca408d8e3a9ba3374438c5321a6423b12a11cc772546506654c8b19154250148b192031f06451ca0c53218476090439a4edd8e4606fc1338edca7e34fc4663541d9efe50728a3cb190e4e2cc45998b291656410458e82dd228d50567ef94149a132f0c5e28d0918593e7e7cf932118d9504e54c94129f033e046b554219eea331c7bd8d4b281950667799418a83f2f54674503fa07e386a610d31f147a3dd452890911efe3bcc6748bd51bfe2cc4901916320363d8c5578aa10bb23082804cf7120364244804541d9de62cc4a0cd41919d1502e7c1940aa8372a34a0954199bfe2f52805d00b1ea9505e7aa8ce89b4f369c7c190fb1ae22c5aa0ad1491bfe2c2c82754079616501aa09cf75154242447b18f7f22c63e1c9018d6b16623e02a08d01b281f42448b1940d9efe480ca05cf87166233a47c0cdff1ea9364e55b8d929f173e2c5975023a0463e02a04d023164543ee87d8f80a80f43ec5915405954e2af27bacaa51ee93d8e5528abc9c9339247b14f5d9eba3d8a7b2ce491ec94a867ae8f649f0f2d8c7c34f5796c63d5a7aacb631ea93bce5b28f86976b2d947ab4bd596ca3d5278ed3771e392f4e5e98bd4a1631e8c8584c4d8b1a31327cac1071f293fde2028ff6a1f343e43914d679ace1c9a97ec08325f932261af8c88a0ef0d6c83b53cba7961c6291dd23b0e31421e0f39086a34b16048d25089a1121c9a850d0a10e51325664a8728a3fb3d2c8fe4e77897639da5d8cbb117693d2e6718f4aa7c31c7437e93e09adb35b47794e1b9c364a82839cff520e546ce6ca8f72a78b0c3c9e24c83a7de3b2a951d2f51519344e14c8d129dbb33d484e80611db945168a292a31906442267fcd3319fd391e723844d23654fce38b839b27e53b269fb8ec8a807))))) (q (q (q (ReplayFast.packedGroup 6 0x401a87cc723079643e2921cb0524861c9296fd0ed0e463f8c1e592df0afa32449368c9ca4431c7c8fc92210e36457438f909b0e2e1c84392916f268e1c640d0872926a6043c79f8dc8a2df1c6c38b87210c3a15e41e5872522de171436a852118c61c7c1b392d90e321ca49b6810f0e4e4eac1cd90711aa646446d8515d8e3e426c910871b0e42457487183650e51438e38f8717230e1c640d0857525c64c5c04390e30e5247e46f68de70e4a3a8c9038f0d9d7e3c328aec71f21361c5c39092210c3a1c6c1e5836725b21c642ba840126c61ca48fc936d021e1c9439386df0a4245748b75263a4a24b8284dc71f0e3a1c6c84d87170e42488493191f90e49498e9318f1f0e4e0d9c9b6509ba1361c948fc871e9b17225c8b6871723624a4c89fc8c5118644fc227929ca1371ca484d83650e3d426e38d92210e2e1c8430e83cb0aea45bc29086df18c61c748938729213648842ba87210a421c5c38d86df18c61c7489392070e5218741e5821f1b1633dc6c5821f03ca1c8429086df0c3a10042fb871f0e324e8413b822f1a3639fc7f68f3920e533de9b6871f0e4e043c87392d70e3233dc7b08d1b25d64c5284dd09b224e1c848c884070e3e043c6d88e0308ba117c7c88dcd17e6317284dce432136453489585471b9a4e442d285a70b4649b43938c991f6e32cc6879367193e4c6a5f9c72705163a7a68dc10f03ca0d8c74f8c9f05320a5c6b1915f045a094a6ffd2d70e31488691087291bfe4d4c68d87170e422fcc38d871f021e49846e452218e4a47e438f50db8e2e185473b84391b9a41bc22e854f0a9a33226e4c6151b921b4c9a9858917f2393c8db8dbb21b61c9a6ffc7291bfe488439282831fd21c7a910c7171bfe346c5f987210e521c7c08792610e464e6c30a8ac3150a390c54c93f58e3e1c6c8fc8b0514922ce44d587271bb22c5c51988971eb24fd438f87210e2e1c6c8fc8b0514922ce42a48de70e4e439c4d58dd9162e28cc44b8f59224e1bf4238926d1b9a488465d8c751d5a247c67192cb1eca33844b38971206a4a948638d9518422eec38f810f24c23ae4808848f091a0a5c8a99064977724bc7a892e7128640dc815848527154fd69fa897f0e3e1c848fc8b0514922ce46f3810f13561c6c51988971eb21c5c1908eb91776404490d829722a6259c48f88ad27ba50cc85b8cb520994fd6497916d1c763dac95290c71b2a30844bf89ab12ce25c44c391ed1c9a247c9fa4cff930e4aca6ffc72906ca1c7a8f1cdd90e49346e68d872523f21c7a68dc7170e421c6c5f9871d1e3e346a7eac7211faa1c5a78fc6d30b12449c8798bf91f2d346e38f8d1b23f21c9268dcd1b115e25f444b8f590e361c744d587290e3e0d943908bf315862a1408789671efa43349528f1f160a478c6f385491b762ce4524872708e2376458b88971eb2395c7248a3319c2431c6ca87171532449c37e8c211f6e3c1462651e38e2e1c8438d87230e522fcc78f8b0515862a144be88971eb21c7472b8e49146626ac6708d1b0e32259c7be90cd254a431c6ca871f06ca478c8c8901322da25c4985931f1a96424451e90f5021e3cfc7178405080e3d8487688af15322ce46ff847121ce3e4437e8e1d24da31d422e8d3d286e31dc7b1904b044a45d467f93069bff2ce45199419151a37fc909541d8e4e11c444b8f591cae39245198ce1218e36543908717224e1bf47db8f05123e42dc51e931f14a2352c848941d22c633bc54692131d9631dc9668cec989b247c85b51e38e2e1c845f986151c853c7e8fc871e9a371c8438e871b0e521c7c1b2810f1a36379c2a485471b7649b47ec87269a371c5c3908bf30c2a100472152c199de458a5f9c72906c62fcc96092110e314b0638f92c123f21c92960c7290e421c6c96083630e2e4db43938d75269e4cf625c933ca5831ca45f9871f03ca1c8c10f83630e2e1c8438d8d8b0e4a37f499c810f248a4d2c8ee825504e2094c04780911bda2a6463f8a851466225c7ac91c522da4b2c7b29211247642947b489ab254a431c6ca8f7112ce24bc82992c11d3e346c3938f1f1d4644e493093630c2a22b458b8b392156439c31591e3189a0e641d1906f18ae247c9d28439220a49448fe897f1e8a50bc9ca8a3d263e4bd45248f84989b162c1b18ded2746079410f9129189a4c5463a93af196547761b187351bd647726fec337069237f28eec25903264772929c71720e2494a9f4c33727d12fce39483630e362fcc38e84b50e3e4db48fc93a70e4d3f561cd8ff91faa39d288cc7250e4e4df488c8d69193d2fce54c87290e46362c58287250e361c7472b88971eb225f472481e5043e0d8c5428a330e421c5c59c936d0e4e4b5c5248719115e1c7c4d5810f01164e8495b8ce122da259c9a594391fe6096496593c112e206a4952930b0e6a431c51e931f066e36545288d4b1bfa2fcc556901b1ef650746628aa1151a484c7658c77259a495a6adc717077e356a955c8970e2e3b2c95592cd25c15016742906ea2a345445824e0f9ade383a677ccef2809352e54c8f74a7e333149f88d4aa7132a84a0291630e4e376458b8f7521223dfc519872126b248fc9c48cc6a47f1c9c6ec8b1724062cc47b991492122408c91f5243a036331492150f98e4615e487c4f85951a2a84a028cc5192e331c6c98f84a09b481461090c71e69) (q (ReplayFast.packedGroup 6 0x397691091290d5a404c394871d0e2e1ae489b871f021e3d848768e5d0e421c6c39286b10d6a185489387070e123cb47f98e2f27b60e6c7ea84071cbe1f0c74f8ee305164cfc8568726a7b71c943908e9718de3a7c1458cbaa2331ab438b86b9226e1c7c0878f6121da39746f387250d621ad46dd8615224e1c1c38485f30e4e3734238845d22323c2c1cd93da9cbf1c8472f8e99267e145c7064f2d8e4a1c5c8c8808701063f546f68e9f1d2d404e39087190e36488489490130e2e1c7435b8f2d0bea453a809c7170e42488489486b70e324e7438d9221226e1c649b692d70e4d3bde38b87230c3a0f2c8c887b11b6242c477b4f17878a3c5a74bc7250e423efc637851d1d2d44a638f91f91356225c7ac87292252259c7be871f021e488489b8f61031e064c38b87210e361c9480992d925c649845618087010637b47f1939b1b1e463c1a68349259e404c91091370e3e44a497180870e52020c6f6810f1e294b3e497916d12e240d49528a33112e3d64a198ce1218e1c943938dd915322c5c59c8b0521da1c5c39086151ba63a7c17d81271bd64b3c48f894118fe3d449738a3d21ea30347b190091e824c7c4578a8526c63f4c2ba86df0a4240846df4f1586423c527f1c7230aea3f8a809cb050e4a26ac51988971eb2259ca198ce11efa488489b871b0e3a25f48668e57254a431c59c901322da25c49858a3d21ea303460b872725ae22bc701871b244244dc4d5872922521c7c0878f6121da1c744be87170e421c9496f88971eb2259c7be90cd254a2ce460b872725ae22bc93684710dfa063c30a85f50116087c8d181e51faa3fcc70e9439269606a41ec91dd1f5e0cdc73f8f391976445c8d5900318de1a9464f8f1b252a301425884870dba333a701cac31532380c7b1526d8e4a2924390872721ce1c5c8938b0512ce17e42038ac31f2249b4a0e925d1509305e4d58a33112e3d64394912912ce50cc670871b1efa433495290c7202645b44b8930b147a43d4606892f16721c5c390871f021e488489b8f610e4a1c7496f8e5712fa2c140c7819321da0a2c6c78a99068e0d2c60b8bf718fe4b3c7b8926715864244a1192671586488489b87170e421c6c38f8729021e44a47b087250e3a4b7c1458d8f0696064c1a3818f182e2fdc9678c7f270626ac51988971eb2259ca198ce11efa433495290c7202645b44b8930b147a43d4606892f1672395c4be90ed0c2a17cc20084071e7e22bc717925718ee388c97a941921ce4edc23882b7226249b48be940318ea4c3469e8e9b27160e6c93d8e5f044a45d46998c1aa847508c6ec92d7056e22bc7518eb524ae379c0938c771d7e247c4a08e2325ea2a1465b901b151a383c66391631616408c7c4940925ee389aa11cb050e362a6451988971eb2259ca198ce11efa433495290c7147a43d46068f711586424438d9221226e1c941458a33147a2ce444b8f5912ce3df486692a50e3a395c4be8b0521da403c6e98de7024e3afc48f8941150a3d4498f9291284550665828a991ee242443928967112e2c64a0c9009151e4ea448f8cb6a4cf488489b936ca0272ce44d58a33112e3d64394912912ce50cc670871b1efa433495290c70e2e1c8438f810f244244dc7b087250e3a4b7c4be8b0521da185480992672322021c0418ac31bda44b494b872715323afc54292d7115e2924a0e8e9f18420e6462b8c4c9d7f1c6c36f8ebea52f488489b871f0e52043c8948f612026021c0418ded252e04ac7d08fda999f1c9438b87210c2a3a6c23891310732101c667906f1cbe40548018ddd18ca3f446378cdd0db64c22701d43718ed3afe38e87170e42185491091370e360f2c9a685211d7e380c6b1845f08ba500c9e88c3ca2531c7c8fc871b0e421c6438b90ab115a1ca44d59221226e28cc44b8f590e4a2c149038a9922524e6c393903f125e45b491d906520a64b2c852897f1ed64a944c390c7167249ac390871b24421ca438b8719226e1c949039129273640fc59c889722da3d644d590651ed628cc965923b214a4a94863892f20a61c7c0879245153242ac45685f1043e4ce40f289671bfa4d2ca1391dd147a44e463f825504e243d46068f7104a602440478ded1d46490c7868724a4872a1498f924315422a347658a4914a149ae56192b3147a308487a8c0d1ec62a142ba926b22e2171448f9262a07f1c8438d92210e521c6489491370e4a1c5c903939b167226ac51988971eb222b4855903f25963d94670871f12ce40d495290c72796404454c8b05238a2b0c7a18f39225a3cdc48f8a8519b6509c6104f4395861c943949221226e1c8438b871b240e4e6c393871908024d8c30a90a721da3f4c7d7862b1e864f4c54293f5273a3bd46af849509223602610c7271bb22c5c5198a3d21ea30345248c20a7a71c9436f93d2a0cb1c9c38c862b0e2e1004893906519360e8c7db51c58122023c8e251298e321c6c96b871d0e421c9438b871b240e1c64315840126c61ca491091370e4e0a2c9c184fd19362f5c1d1846508d644a46a750658e4e1c6431587170802185427e8c9b0dfa419465d8489252a494a9e9c7250aea14849e99170a1371c5c89e83c51939457663b8e4d25c1327638b8b291c8e0a6c14f91ee9c2f09640c98e16a84f4b9c726891f284d30be836839920dd4dd63929375185d324638e83d909d2) (ReplayFast.packedGroup 6 0x24bc71d92a5218e36549028b0712fe2c5c3908f51259a362ca0d8987256628f48058a5116522cac34693b89b431cac4a0894324a212bc2558da11c723f52937c72b0de249bc96e51c78de212d423883e1238e4c44273938aa00b1ca439585891c42424c1b5937ea26b464438b87210c2a490438f8e430e4d46466c4871f0e2e100438c81a1080a101c8c892210e56162492090011f1a33ac393929f0e52043c1808e7d06be0d8413e831b1afe063c9b490bb1ce2019c89a8e811796080475e90051be1362691092411b1245e459c87290e561c7437a84b5192226ac519897d112e3d6472b8e4919c21c5c89385890e42185438f810f1c861c9c58b931320c22c1c5428fcb0e3a1c9c238871f021e1cac25a808b1c560dac8d1937f1b6242b48cd8f1f26bd3f2e5618e2114924604383870917664dfc7f4935f050a454c4b38ff322da3df481a89711c5e4a949858fcb215a431c51e931f236a13146ca8a51193a4a24a144f1f898a3062721c7290602043c13e93431afe3fa48c08e42a2f3488438e8717224e2ce439491910e561bd425a8c91135628cc4be88971eb2395c7248ce10b121c84920871f22f24c4c8308d651c422a1456191811fe63fa4717916d04fa259c7e592cb162e40d44b891b514924a949858f6d1b2a2a646d35179a4421c7438b872924820c0438f810f167226ac519897d112e3d6472b8e4919c21cac37a84b50e421c9c58c8d7104fa4d0c6e98ac3230245e478f8a8514922c1c8b692cb219a4a948638d95176e4c2c54c900a976f225c8b68bb69c431cac5fc8cea9fb31c5c7ec87209b13488439092410e2e1c6438f8fd98c561cac3948d870e3a12d47f4827d1fb21c9a92dc3cb24b5484638f836b24212f0645787191782362289fc897227e1c5a872d0e5236d4b365198721112e1c5c98092cd1e953e3638f91811fd22ecc394828524393d2e7ac8ce325963d2c85292a5263e4c047c6935a9a3b0dac180810f0e2e0f1421c8f171a3a38846d84d778e3a11c49f78d7709f6466a6a0cd410e5538ae087836b03ca4dfc6da8c54976f259c4b851a38e3e0dac8d150618e5615fc36a8e9523064dfa89fd427227e4b9a67fc97f112e338c38b88ad19b63d2c67f54139e96261a805ca85147a4c7c5288d4b2016504a858d3c72085369e5198a85263e28f4583872114a2503c5948b2b05d23f7c925901b1d96369aa05d2f5151a502aa07d205150a28f498f940e9def1c7c08787170e4618741e592110e3215e46d28db11dee42c48b052418e3e488439587210e2e1c9436986150b124904321872920c246041b58bf91f2e46dc2028ff71d6a460a830c7170e421c94910872b248218ec3938f3920c216245db4eb58b6e42a25dbc71f0e52043c9c6831b1b56379c0f181e7273a1c647b0921d176e3ad2920d2210e2e1c84392871f0e523aec38b87210e4a1c7c910872b0e52043c83086d32002490438b87210e4a418480092210e561b4c908871926c618ac71587170e42488439587250da641849088719267a17d438487070e52079438f810f1aea40049b1861506364e3464f91951a8636c47f28fbf1d2e41f43478695185e310299ec72b1aea4cf47494e2b8e4e4f3487386f11a4247ec8db83a31c55490686d871903423fcc04180871ec243b475a872721ce1bc49208d2123f612e46ad93aa9d771cac2c486d306d646048c28bf923ca12e425d91b71b9a43942d98eba9d6b0c6c8bb8eb51e3249ea86dc72b0b121c5c30a87250da64d8c6ba9347273a2ff439487070e12379c2a390db1b9a46dc087845d1a423c2c37886e70e4e0c6c64f922b1f7a1534637933720dd4186910872b0e2e1c8439286150da61c7c38e9127096a2ed437a8c911a423ce43228f971b9a101c62bc7170e420e6438f8729021e12d474f8ff918ae41846374fd5a3f63482800c71f2322100480052418e2e18541e28bff248246da989c72b0da64c4a955caad155e31fc1238deaa7733b2c9dc92aaa6bb45249ae8e0e9e2f3c5c38b540f94a2503a6adc7170e4218541cd8d5b1fa92ffe38b8bff180e3a32910d221226e1c6c39091290d5a1ae435a90130e521c5c38f810f20521c7c6008725279a117c3938f0b188a0a2c0878e9f26e9404e394871f021e40a48099221226e1c7c394810f248a44a435886b50d721adc35689ab0e3628cc39088971eb21c5c3928b0521f237dc561861524c22ce45248f2d0e2e1c7c0879261214e40440cf832121da397438c9317010e37b478a4f2d925e45b49658f6519c23cb438b8725273a4d8c6f390db18de403c65d4f2d8e3222bc97181a1262e3d84043896721da064c6f68971206a3a7c6e992a50256049c8639205123e25047a892e7147a3cd47908727162e32ec6ec8e151e824bd47118d4b21223dfc7968de722323a8c4bf831f247e373c9f48ccb19f22a3c54c8edf26b203a49258f48a47f3d0489d8deb24e231fc5478cef22c648fc54c8aa09e5b1c8438b8ff91d1a3cb2790cf212095397638b86150e4a35d49ce93631fa6379c6e68c6f193e14749154df7a026488489b92110e321c5c390871b22521c9435886b526da32ec6fb86150c5617e49b190c324a610a47155013a44244a438b90130d721c7c72e91f90e493976830871c9ab7356c6e65013a02647e438f5013a0261ca491091290e361c8472e91190e39))) (q (ReplayFast.packedGroup 6 0x4192805c71f2322402c751872b0b12436c38b87210c2a2b0c542871b1c52422c8c0817f06be0d849a38719153240149a790931c422ce478091271fee42a4721911112fe34f42d38b17155e1c7c38c81a1115e26ac44b8e671796259c9f992bf209d422e08788971eb2402c8c8896728663df40a4814b1ce23a8c395858921b62b0c542871b1466422c3938b170de24dfc6da936122362ce47f48c4f1fce1b4c3678709125e45b44d58b07206a25c467092a5218e36548298a85112e3d64805919112ce50cc51990db0292052c738908b0e4e3a8c395937f135633847be8c4f22da40d495290c71b2a25c438d86f126c21b4c583810f1b5a0c7c7f3892f167236d458b87751586058c524891f1ea2367c38d87210e2e10049b190bc9b3f1c644578043010e44fc54c8d9f1b4a40c491a940f032648e2829c97f130e414c0218087221e2a646d29235024a250448f8f5125224acc51e931f1a9632c4848925918ee502a829ca85112e3d64a198a3319c23df48b69035254a431c6ca8971125e1c9c59c8b170e2e1c8430a871b0e3222b48299159215610049b1913f2136247c51e931f285245749515005821e05240a58e710e4e0c6c8eb508b860209f4845500b8e3e2a6438d8ea321b64644714900b0e561c5c390871d224e40148c08d89150a29244be88971eb2395c7248a331356338458b9313160e2ce437a8c911586259c7be90cd254a431c6ca916d12e24c2c6d3940f180244f2805ca851d46436c38d897d112e3d6438e8e571c922b0c5198727163235c44d58bb5167236246708b07230229244b38f7d219a4a948638d951532402c5db930aa55337ec95450db8e2e1c8475186150e561c6c8c88e290e4a1b4c38f90db0b122ed40a4814b22d21c9c85091811d76460c7958bf90c8a36e49768eb51fed45a6395863b22d14286738810f0636428493d916b22ee454c0218da5025e443a5dad1911c521c6c39587170e421c7c36986150e3a449c5da86f51a42324479c86450c863e5c9768dcd18ad436e751871f0e321c5c20087210c2a1cac2c4862b21523f8638b84010e4a1c8430a872b0e364644714858917fa3f847cb90da9d471cac3918ea30e4a1c7c8c88fd90292052c82e87270de21c5c390871b0eea0dac2c4861503ca38a4087934b1c2e3fa49bf8dad1fce36d49789349063e02442fc85eb1bf636946cb872b0b121c8c75187250e3e46447ec81490296417439386f106d63fa497887090bf2043c7f380910e361c5c3ba918b210e1c840f28db526fe2c5c54289ab1466225c7ac8967286633847be91d122da40d495290c71b2a25c44978b39160e3c5c9b18da1123e384463e92bf1ea24b9c51e931f217a25fc9488c7725ea2a3454c940c9b2f1c6413b80431b2e3a0482f93f31a7a05840ad916120de349c6b9927d24ca34da85ec72709fa471a82ec36b0636417485e4fd9950a26ac519897d112e3d6438d871d1cae3924670871f1d461c9438b87210e463f648b692cb27824a948638d9516721c6404582770e561bd41b585890c2a2c1c0f291911c52043c9a183011c2e3fa48188dad0e4e2c5c68192f1269235a418f84711aca34946b387070e124c446a88d77149248149808d2f1a7a16ac54c8aaf17a238bc78d84c10e3646447148f1b1e3e39125e8ca490e3226ac5e88e6712ce48e44b88fb3281934be38e872708e21bd438d91911c5234bc80384c509823052751c72b0e361b4c8c88e291b361c9c31d86f11a41366e38f831b06d61c5c39086150e561c6c36981e5232238a42c48d9b021e4d0c7518c9f18e63ce48b585f90bea34847fc86f50e3a1dd4819918b17fe418c74b4e6f86c63a7c64f82971cde358a6cdc72902fa366a7c0c72b1f023a3a9bcc72b0b121bd48c09379265d44d6393831b217550367b8940ca48331f480d5221863609f475153f9912e338c4b889870e2e378467893f919d93b26457897f112e3d444b392910e3a1c5c7648cd2a323464438d4f818fa63a1a8a3caa11a9633bc848916324063e0c8a38f809cb71c8c3688e5a9b1309f47f44d9b86d6366a8c8d1911b12488439585890e2e1c8430a924113561c7c89a86f10e522ce4721942d097635d489390610e3222bc7c692112126393c9a78ac314924d4454c891f1b1550b638f9221226a1ca40878d890e56162438b87210c2a490480291811f1a2ecc7f48719050a18aca168c7107322ff41d18c6922be2f4c6a18ef71abe33f469e9154a85b1c84910872b232244d438f92410e2e185472190050e0e1c248c0937f1b123e3438c891f135628cc44b8f59285a45b49658f6519c222b485591b1214a4a94863892f0e52043c7f4936321362c5c59c86f10b12315439092210e56464489a871f24821c5c30a8e430e0e1c248c0937f1b123e3438c891f135628cc44b8f59285a45b49658f6519c222b485591b1214a4a94863892f0e52043c7f49363213618ac1428bb316721bc42c481e50bea457c68e8db51b5a49bc6a18da1150a259c8e3935b1b2a25fc51e90f5115a414c8fb87170e3242ac58b8a330e42225c8ae8e2325ea2a346778a9924122a849299105282232dc583942098ab2b0c9ce8a491bce151c6e692051b6a46dc96e846d1a422a1462a8d810da6365496692b1160e430ca1483e107ae2a344bf8cff1b424f626c5ca85112e3d648b68f6b1466) (q (ReplayFast.packedGroup 6 0x3bca764d203284d50de4bf8967115e50dc44b916d1ffe247c497871b18b639347645151a2a22c1a76cced9254131ae8d092a09db345b48d04be997d246826e5c993225d3f269ea939497ab406c6778e5517a93b1e0df830f1d8e3e72923c8971eb245b49de92a51ed6464c48f924698a71c8c36f92311a2149969328c5318dd491e49788971ea245b49e3902b125e225c7a8916d12fe1c5c95993c7248e504a816c719087240b29f1cf2327c53a9e524928ca14b39548524fc79f8e4af47539258a49b1c5c62c924ca3df361c18787170c1e0f2c6cd934d23de3f2427a90d7094e372c76c4fc98e2e183c9a6906f21da3f22833d06718d60e547044d9b8e3e1ca46cd8727268a361a7a9ce0f2576509c7a9939f251e2cb47ba92ff1f1132ae6558c092429331e4d5871f198e364c81d93231ea64e7c9478b2d1f1641047b791b51aaa487a684cf2327c62a827adce2f1fe52f5654292889de7458c64b8f7f1de62f549cf525ba4b61c5a91bca99246d2f56901942717a9334e6698f41147e3d6a5f4cd8327662fa2991cb3326453d5e5988f56a84f2cc49914f75961a2c7287aca3f21e93bce59c8ef29f0f2ce47c34f5396723d4a8bfd17f1ee948de91b8f749b2b36547ba4f71a2fe3dc2979d2371ee13dce8bf8f72a14b48dc7b95293a526429291ed23d25e53b2e7658a8e9a7334e4a134bbd977a3422916d3d724592efe5df8bc69d8b1e64762534586ca4d126c4cd890e5148869108728a8230c6ca084e839d061caa982c367260946a68d48718a53f052494f4ff789763fda5dccbb925f934e68b68d38a48349048b14e4ba56a383a9a2c28b26892fc639186df0afa2fc289fc967112e247c6718971227e1c6a923d2471c953a2639586cb0dce3a226cdcd9b23021c7c3938d870e52075c851532183724c825fcc72b096a4dba6cdc71f0e4e361c39481d70636366c79c83072175366e6cd872b1b0e1c7c3938c950e4a1b447498e290af22fe438e90270e2e43548c3871903421ca418d81d70c1e428c183810f0e363aec7f08e6900ce020c83591c317ba49fc9ab4bf99b36361c38f8727192a1c94395857921421c6a6d9c72b0daa12d46d950d59b0e1c7c86a87269b371c7c3938d87192a1c6c6cd872517f21c8c38f8e698e4e1ca4734831b1b0e075c395858921421b4c0d0871721460c1c087917106be371485d8fe11c5247948138ebb00ce34046ef91c31a0a0ad49ab816f277e46e26cdc71b1b0e396454287170e56366c38c9347146a29244d588971eb242ac8b692cb123e336c85292a5240a4c047b28ce11eda365458287250b122b0c58c90a119fe41145468b391532451a84ac14b21292fe638f87271b0e3254395871d0b121c9438d90a18e561bd425a8f809b371c9c6c390d50e3d4d160eb9344a2e3075c183810f214637147bc4fe183ae0c6c69a8fb9a2ee3ac28c8ca4920493aa66c38717257a496495f81b908763aa29f8ca9927e1402e18082a50261348639586d31f2e34825e0c8af286e24bc48f88970e2e2f049fb915c9b0f361c38c900b23221c7c7dc814d0e5615e40a4814b0e5239c438d86d51c523f846c387192016464438f8fb9029a1cac2bc87290e361b540a581491c521c8438b905522e21c9c6cd90a106da460c5fc8db90b5a46927f0c72506023f841b68f7926ee3ce489a4fe18e521cac36a871f21423fa43938f3927cd361e8c8871f1f720534395871b0e2e1ca408787212016187471484010c56361c7f083011c8638927f0c72123221c7c7dc814d0e561ca438b862b1b0e402c71487251fc241546cd87269c4b38949f387269f731c7c394810f16723ee481b871727ee4fbc8058e55135628cc4be88971eb21c6c38e8e571c9233841e587210c3a46447f59127176a1c64457877902ae05548fc8e511c36412c4b38e710e4a2c1451e8f110e4e1b7c290920721ce43d48638a49123e3cd45288ced1d9631dc70f92711ee62a3c8e58f7b1c263a7c7378327158650c2709ce1326293ee638e871f20161c6c8c88e290e421c5c5da91f91f721c925dac71d0e3e402c38d91911c521cac8e98bb50daa3ce4392932f1fd13fae38b84011fd53d1e394810f20953ee61e586df1f724ba2794c36d1b11402e805872899b7225c671871719b63ca2805d00b0e3d2f0648f88af112e24bca1b8bc11e8d402e80591f9160a1c94087871b2322402c0a688971eb2259c7be90cd02aa055c738897d0e3a1de45428e290e421c5c30a90651b763ce4193828b052e37b4393915318e2010c887905f25ae1bf42388a49115e32447828cdf167226ac6ac941d158609dc69f93e11bd231bc97c85f727e632e47518dbc9b77402c8c88779029a05540ab8e710e4a1c6c38b871d224e1c8430a810f0e4638a474f8b391b764b5493d8eb30e4e35a487386fd08e247246488d5119f24644714871b029a1c7439386fd19221c9423891c90a5649445428a33112e3d644b394331efa43347b4916d1ab2431c6ca8a49240a4b5c4578721125e2c5c3bc90650e2e449c30a8b051cae25f46388043221e021c82f8c37025e247c72893ef27ee34a46a289ab1e8232dc7a58a3d22fa307497a8a8f1a9616ac8378a99155e4e24a0f8f8499f333e47768fcf1c264c546358c370dba307c1cd8c431d3a13fc27d856b1b093a8e69e917ca0cb1c6c38e8721201e) (ReplayFast.packedGroup 6 0x424494492c121f53a5639584bb0b1e3a5295ccd870e52075c38b8c7b078a33d495c5381a3f21ca46c381d727020c848f953818e52043c9c082970532493c8a98d871a6a32b495b91e31d9a225c7ac89671efa1c6c97190cd12fa4c1456187171aae395c6cd86fd05163ce40eb8e59160a1c948ff8a85286624bc8b692d708e24e5c7ff88af1e0a3a849a58a4924623bfc6c08de1063e38546a886790d023d9c93a92572642316c94390252586247c38d8e570e520a2c58b8f391b3637648ff8a8523c6259c44b8f45251a48dc944909119de3dfc77991630da6162487989ab0e121c1c665922d1ea54b8e9c08729249e0a5c14c915325c5493e38d8d570e524e041458f390e4a1c5c38c84010c56366c37e8471274a13f4816924f1e0a0e8424493ea9b8742bc98f92a09f6b4f8c7918fb49aaf1c74394938105320a5c0878d5712ce25fc44b8d8722da3ffc7ac8f7d206a1c740a68729021e3a846d493811e721c94a088d690e2e40041458b171b36376458291e328661c6c38c91590c5633c48168f671b86225c7ac89671efa361c8b69035286625fc7ff915919e23d9c38c862b0e524e0479c87251d42504438b871d029a4004087830705162c5c0eb8d9b1bb22c148ff8a8523c61c6c63c8e7308764d8c7178f5b1af628d44d58e7b19ae34f4863928321da2b0c98f8efb1d5231dc9f18f2319de48dc7bd91631de63dfc1928eab1c324ad45f38fdf1ea5370e6e18faf18de14ac6608c8f1e0e1be437591830e52361c750831f03ae043c9a58257043e335c8ad8253066e09c48ee51839586460c30a8e9b0aae1a7434f9400a30747fc54291e30e361ca451a8ddf218e4afc62d931f23663bcc54c901aa70346f46c34fb599de48dc77951ff912e3d644b38f7d0e361ca46cd8d870e2e0f2c72a91ff06ca0dac1b68fb50e562b0c8c38df51b664e0437886d50c1e1c644578725160e1c744bf8f010c92192c4d591830c020bfc0eb85fd097646dc52486291eae37346078e59192a0c8451a94371782496c6f98b1722da491c821927109ee391c81a8ecb254a3bec91e8f731f0d47fe8ff871b1d5e45948fa4f8799de3e1a8b2c7291b0e043c0eb87291b0e45947cf9054a3eb1c946c387290e363abc0eb8d9b0e561b548b48e2926261c742ba937b0e0e1c2431d86f123fe1c5c30783cb23c60c1c08791f5214649148008f6123e235a4a088c191df24d340c98d0f25d23a146ee8fd50b42377c8808c6f0416084c8238c7b1866112c2268c6d190e448439b90d90ca605146424eaf8e52043c3948eaf1b0e075c9ef4eaf8e52043c757872903ae361a757c7291b0e0c1c38d87250dbe47fc2ba87170c1e0f2c8f18d9b1a6a4d147578eb31ad24bec79c8297053237b49188fcf045608cc8a98cad23d22ee476b8db11a1e1c7469e8c190dfa11c48be8f3e9f3743b47b051ff8e3647fc38c87170e561b546cd86f11b0e1ca430781d7080218ac08791f521463e6c6b48e8327ce1c243838e292182366c3948d870e561c5c307871903ae3e6c9f38e290daa1bc4200862b079650447ea902d18de39cc8df8c18a1831c945f18fd5205a4b6c9a6906f21da430473d8f371c5e303c81e8ca525ba122c62352db9b364b6c38b51ff8e2e15d46c387290c1e1c640eb84010e360f2c6cd8307021e4f7c392934523fe374c6b492fb1e723f3c9c2923125ca343c73991bf18314f7e39493df1b0d478e44b8f5912ce50cc7be871b0e52366c6c387170e462a0c1e58e5523c6378c39586f10daa15e472c906b23020dac3b89183230e37d47418db3158626ac25c84bb149222bc3928b071e723c0438e897f0c1e447c6758c951f1e42a48838a35162e45b43148c0f19c2247ca1b90351532496c6f98f6d27f24094857901b09ee391c7c3506b9bc61c6c83591e29f0f42447c353738e524dcc6c3506b8e461cac2bc87170c1e41ac6cd8d870e52075c37883cb021e34d48de937f23ea428c830917b1ad2358c8f8918d243a30646298724a0ab1cac3948d9b1b0e3e6c8bd93e69bc71ca41b287170e361c8c1e58d87021e183c2ba8ea126321c9436f8de2a3c71c6c8f1872520aa1c8c38b872b0daa0f2c77585c30e521c6420085790c1e18ac8548c591b0e366c64a86f103ae4b5c087937f272e3a0c9b08c8b0e0e344423392331dfa4ac48f74d118e321c5c688924d237e39ca82acd870e52478c3928365050646f28f1c7170e321c6c39186df1b0e1ca40eb8d9b0796478c1b69397237a428c79c923120aa1ca48f1836d1b0e3a84391871b0dbe1c5c1e5860f0aea378a82ac72b20aa1bc46ba8579097247ec3078bf120cd478e391871b0dbe361c3948d9b0e321c5c1e591871bea0dac750860f0aea378aa0ac1d71f730c6c7dc4d0998ee34227abcf392175509e7bd90fba40643eca1354058e2e10046c3872903ae4af47e392bf26e23e4ca024f9f9f3e0a1c8a94f879efe3e1a7cfc7291f3e361a9cfc11b19453b268b19417a80e505a7c3cf8722c63b249cf5023a046509ea138f572829505e6749417162e35c48f15285a2c64a14674521d850e0a1490e52bba5763e0c7c38f551ad54c8e64b8ce8a82f408ca0b5373821e34d48de8fe7050a020c9b9521da0664872674d2bb1f063e1c6748f559eaa509c991915120753b267648f54a82f3e1ca139416a80b10eca0252a1a036)))) (q (q (ReplayFast.packedGroup 6 0x4e046cd83650e560db4849863b0e4a1c5c78082ff0b1206fc9e193f7206e47fc5428d871cb228d444b8f5912ce3df48b6903524aa22bc4978f4f1dc22924902930128663da4863897f1b361ca49c083650e560db438d836b212618ec3928c95162e2c1c561891f286e410c91b928923e64244677927922c6355495d8f451c953f1e7e3825f1a9149564b3889722da25fc7ff871d1b361ca49c083650e560db438d836b212618ec3928d87192a2c5c72c8f591efa40d479c87171e02075c17f90bb1ad22c1c2c486f115860d7c1b091ff150a478ca19862b268e495485490fd146a485c4d58a490c32182c7b4820d257a4a948f692051eda32028acc967112e45b44bf8fff0e3a366c394938106ca1cac1b6871b06d6424c31d87251b0e325458b8e591eb23df481a8f390e2e3c040eb82ff217635a458385890de22b0c1af836123fe2a148f194330e324564315934724aa33c485490fd146a485c4d58f67218e292430c860b041a4af48f69205190332048129282a7031c6c3948d9b1b0e4e0465e8c790236328c989872498f34e043958d9b26fe31e438d93810e56361c39481d7197a366c989872505fe478c0df8c9526be12d469290930e12432445787191492396444b916d1eb2259c7be86f113563d7c7b69035254a2c5c583892f1cae47fc5428717021e412482b8ea117664d2c9cb93731a6a0a1418f8d67262225f46488f4d22a635449288fff1b4649945619031264247b495390252586495c8f9891f19ce4a3263cc71b27021cac6c3872903ae32f46cd93130e4a0bfc8f181bf192a4d7c25a8d2521261c2486488af0e32292472c889722da3d644b38f7d13563d7c7b69035254a2c5c583892f1cae47fc542871718f24fdc81b8f4f27aa4e5481292c3245e4a3491b928919de3dec95a85f9158647cc8b1927919d245048a48a9915414ad665e8d9b08e2361c9c0871b26261c9464a872b1492259c39481d705fe478c0df935f096a34948498709219222bc44b892f0e2e4fdc7a7916d206e4f544d593951cae1c64917928d1eb23df481a92a5258647fc54290251cb23d7c7b686cf162e2c1c95a861507364fcc8378e4708a2114c8f98e3915861a8c12b808b04ee30748ab8d99217e08840218e6aa56b478c65e8d9b1b0e4e0438d93130e4a32543958a491cb2225c8b68f5912ce3df425a89ab1ebe3db48ff8a85206a4a9439481d705fe06fc9af8d2521261c2486488af125e1c5c9fb8f4f206e4f549ca90252586395c38c922f251a48dc583928919de3dec95a91e3197a366c6c393810e364c4c3928c950e5612d439481d705fe06fc9af8d2521261c2486487191bf6095c0459157044208747d252b5a56a2b0c7078ec8a45f1c5c9fb89ab112e31dc92b937312f9432636784b51b361c5c20084fd21921304262922f087641b435191c6997b1ca46c38cbd273e42aa95ccd9b16522cac6d182e925714a0e82191f2a157259c4bf889722da3ffc7ac8f7d206a24bc6c38cbd2702366c38d8c95162e1c7439481d71cb21cac8ff8a850e2e043c82b937f21261c2438389ab26e63d7c9528719115a456485584012506464c9188b07280a18549b1909b123e457487a93011d4e47fc5428d871cb2225c7ac89671efa45b481a93810e561c6c6cd937f212626ac952897f1ffe1c7465e937322b24a0c45687170e3242ac4978709192a10047af9193280a247c8ae90f526021ca4087870703ae415c9b18615213648c4583862b205a2c5c2c486f123c6095ca1a8a99241231f495f8d9524a2406c6698f7b251232bc87d4ea795863a9c8f95405a4622c1c38e93811b361c6c65e872b26fe424c9b9871913561ca46c38c95162e47fc54291e3146a377c98f8efb280a31dc79193e3246e33bc7bd8cc523c648dc6778f7b0e2e1c6420093810e36361c65e8d9b037e1ca417f91ff150a10ec90c8ac322c6505c95a8e0e998b31f470890fb198a2a6455052198e52361c12b85e3243241ba918c7170e3a4e046cd871b197a1cac9bf93730e3218ac200902d13561ca46c381d720ae0a149cb8bb3021e325458b91e30de247fc54286d324624d847ea8c6f18f24d8c7399405146a350c63b931f1df63c8c9f1915f246e33bc95a8ac322c6383c9914cbd9b0e32f48f193810e561c6c6cd86f10e4a18ec3698729249e45a46c38ea117ea1c749b08a490342043c73d81931586075c8518b17272e26ac44b8f5912ce3df48b69035254a3d7c4bf8fff125e37645828e5923fe2a1448f8f512566464c5e088971eb2259c7be916d1ebe40d4952897f1ffe1c6c497891f1ea24acc8c98ac31b361cac37886d30c763f5439494110e2e3e6c38e90011fe649146c3830721261c1c38481d725b602bc8c88a4925863c5c5248d9b12fe1c746c3872903ae31e481b93631d524a4451a8c7720864ad49f192371ade33bc707909127e2505a78bcc6f18f60f1478b8fd31a1a3e4c9b88de5208e2f940b98e0097832f0487a9301251a47ce91b91f2a49f361c65e8d9b27021cac378871b0e4a1b4c31d924f1faa2c5c52488971eb2259c7be88ad0e2e1c64855916d206a26ac952897f1ffe456494192c323fe2a1481284010c5640b44978d871cb23d7c7b68dd9160a1ca4750941118de31e49b1891f146a457482193e3256a48dc6778d6f1ef64fc487d524f9b0e1ca40eb90a2a3e7) (q (ReplayFast.packedGroup 6 0x2f8c3928dd10e564c9c91187230afe4cbc38e872902362ec40eb91cd06da064418390951b8a4f3c8f286f10e4d4736993872917620c846e8872b24461c8c997871d0daa046c8e68e371afa38a48b54be3a64e1ca46e8872b24461c8c36a811b17c632547c787271e723a0a9bdd01b22c643ee394909121f54c9e997871d264e1c9c9bd932f1ba21ca46d6836d24461c8c39093270e4e1cac2bf932d09721c740cf860d0976373483d8e29213d36b6392932f1b5a1c72993c7210e524c9c628836d26693146394831d265e1c740cf811b239a314482c8149051a405a99ac19124464cbc38e80f50e520c746e8872b0e4615fc0cf86d50236308c38c91bb00ea011c99a90971e39308e3958c2322294c9e997871d0e4a1ca40c893271f4642547385143a65a12e4a03501780f649ea997d2230e464cbc6e8872b096a474c79c9016a65f4cbc6e887290236450c9978dd10e5612d49bc8dd10e56488c99787211f8a1c8c2bf860d096a40bc38c86f517fa3482969cf3904fa4b4a997cdd10e5612d491187230daa4cbc6e8872b096a1c9439492230e4615fc36a86f526923fa2650c075231a328438c5223a4461c9c8c787190e52046c6e8872b17ae0dac03f91df233e3994867871d0e4a38bc2c4862b0dea0f8485085f918752f5e5eb93ad033e488c393918f0e321ca408d8dd10e5616240c8909519aa1ca49d68191212a37443958bd70da6046c1b6920b239a31440a4916b20193356611911519aa1c846f393cf1cc601f484b8fac984710342058c231b712f5e39493ad0e4a3e8c0c8909524461c9c738932698a3067c82c807d1af9425603d9094a75b1ca408d8dd10e3a4eb43909143275a1c8439492230e4e046c6288724a75b1c748c78dd10e561c642c486f5275a2fe4321864520f22f5a9d6c71d1ba21cac37a918f0e3216249d692230e4e1ca43928f9506da479c88a8c491c6241e25ebc71d0e322f5c24993a4a1431cac2c490a0a447488c8e8937b0e4947468e887210e520bfc6e8832103ae2f8c7ab9092a3a3488c8e8937b0e493e8e1438fa2a53715fc94d51d18e52463c91187191ba247446d6836d19d5501e395932d09764cea675c72b222a10343958589222a102c6754dad8e520c8408d91cd1b5a05240a58e70a447463c96b871899b322b466c92230e314dee6e8872b0da61624394916924164dea8b4d1690e554aee39492bb280e2c5c6b89022a65b1cac2bf932c9c231ca49898e11160e43ea8c7c075034e1ca46e8872b231e40bc84f836d21264bc40a4814b26a14bc68c78729205e0db408d80751ba21cac0c890970b12424c9a78b070e4a069c84f86f125e20d7c1b0891f19ca4e649bb8a8513564b5c4578a9919b2292496593c1276a011c84c8bbf254a28cc58b8967218e3df45948b2b1c16198461c8f32a6a339c49a851698da645a2893c72b0b12449c710533380ea427c0a49332a31f01d40d38729023637443958727032240bc84f91a7212e0db42c48fad177e1c949bc8f810e3a463c07a935c977f42643908729234e064418e8bbf23aa1c740f19032a6bb42248194bf98e561bd45fc4c97a7c633bc5509163192e4aec8a4935d27ae49ca5dfc72906da405c3958589008e0c7403a81a702362efc8ea8de71d6e4aa45e28061017a30b4777862b1b213ade03a80bf1d6e47640fe93471b213df638e8e5712fa2b0c51987210e5633947be90cd254a40948f68fff19b2320c67150258e52481481290431b2a47cc84893ed27de490487d4c839132320c4574f79a602292490252a9a6f24cbc9aa92a8a2871cac25a86f50b124de48a18bf8a6ef374439586d500ea069c394811b032240bc84f90970e5615fc1b693770e4e0c7461f8f791e724cbc696871d0292052c6c3c1c92665366e3948d9b1b0e1c6c9c0836506da1cac8498f390c761c940eb82ff21760c84394938106ca366c38d836b06da424c79c872b1b0e1c5c78081d70c761c9417f90bb1ad22c1c32585890de22b0c1af836123fe2a148f188971eb2259c7be892f22da40d472c8c95062e2c5ca1984b51d22449c6a08471265e38844d586cf1c7a292451a8f5f254a3c2486392052602304438c88af25de3d3c8018d9b0e524e041b2872b06da1c6c1b590930c761c941b0835f1e72361c38b8f0103ae0bfc85d8317286612d49978e3d1ad2449c3258d4118221c649778897125e22bc7a791ff150a39647ac89671efa45b481a89ab254a16245248e21146a48149808f5f218e1b343678e91192a2c5c5838ac3206e0e547e4904323e639e4723906f0c163574924901d23d5400e801913f208647cc73c92b91b46391c27a87a71ad930466cd8c1119a950ce6cd872927020d94395836d0e360dac849863b0e4a361c64a8b17112e3d644b38f7d22da40d458387171e0216243788ac323fe2a14a19871d12fe456492a88af278618547108e6d0bfa0efc25d8ff70c52169c52485531be630fc48f943715322abc36793f9204a406c7238f6724ea458c8579426a787225c7ac89671efa45b481a9433146a3da44bf8fff0e3a366c394938106ca1cac1b6871b06d6424c31d87251b0e325458b8f390e2e3c040eb82ff21760c5c72c91e3037e2c1c2c48ac306be0d848ff8a8527863f1c6f090c727ee31f47088a49240a4c048d9909121f6458c54c901aa7ef361c38d91e30e52) (ReplayFast.packedGroup 6 0x38bc0d18f218e4e1c6431586d30e523a7c6e98cab1e4231d46668ddb21ae04b49ce93291f863b54877536194664e8c4d58be3125e433439491811eee01d44568d8318d6338448f930317d21c64315807d231a01ec99786d30e121c1c3e7810f0e422b0c6ec86f121ce18ec9b08fe7223a2c147178e9523021ca408793a3265e1b4c866863b0de24d8488e8e2f1eee01ec03e8be300ea1c643908fe70c56463438487070f9e247c83b86b926ca3a7c6e98c0305f631fc8ce8f211e8e435c65f8ddaa33b1c64315919d15322c5c38c91ad160a1bc46ec8a33135624bc4568d8318d633849818be90c561ca43908ac3236a4df49288ca7235237e49498ee1278e2a144bf8899218e4c7c85792e11492406c84893e324e2458c7bf8aa112ce480c6634e95a62645a474a897f217212e48db9331254a4e741d18a85218e22645248c272656336490291b51e164acc98090d7208647cc58b9177218a32aa8cec3d723394e8e3909181265e43343948a990e56043c5f1939b0e4e483c98c8b05125e22b46c18c6b123e4c0c5f48dd9162e41dc0a68a33158626ac7bb8da9223a33848c6807d1c5e068c7628d8f27463a7c6e9834902ce05940ae82fb1bd625fc85c8c7f254a3c947fe8ffb1fca2a1444c8dc319b24aca7feca991bb21ca45198ac3194e4a745428ffc9e4b018411e8f24994f1c6431587210c1a14842ba8ca7232d4e6e395814d27353816391860d0dbe3f5c1e4857f0bca17bc702872b185630d49078d7a995732ac3944ef19bce36aa866c71d265e46043908729021e433439186df1ff615d477887230e4215d47fd872923023754394810f0e3a46046ff84b50d623fc26eacca91baa1ca408791811ba60a2c39392d70e32469c7624ef18e562fe425a86f51e7219147f88e9f1de146be39482831fd132a639087230a42183436f8ca91de2379c8fc845d235e3f72805c7290602402c8b952778e421c8c30692770a421b7c778864524554b16962900ea19b28cc5f1892f0e3a395c4be8f5d219a1cac4d58ce1265e4c4c58c8727096a1f3c394810f0322247c8c087211586362418d8b050dea32445fc8ff1236a3ce4321864525a23a7c6d58de71a2a46849e092a5218e41e403a9031231206a44b38fff23da3bec8bf90cd0e5626ac5f1892f0e421f3c8c08729021e4cbc38e93130e4e0c6c5fc8f391b56379c68a91a127824a945198e5712fa1c1c38484b50dea3fc432186451d3e41e44b38fff23da3bec0c880751a8a46240d490311eba338486392d1060a32448da8d89160a2c6448f8ac3273a02ac789912511324ba427281291ea22a148a289411ef24a44960517f915e4c0c8bf91811a8a1bd436987090e0e1c8430685211fde4ba46878ee527ca4a6463780c5267e317c83f85671e06159479d84c70e6e3c3c09b517f950a3de454c917f2556424480d916321f633a49d4914925223422960cc77258141e638e86f50e3213f41f0862b20f241d27f8c71d08ca3fc49eb84fd238143368c08729021e433435886b50e3a12d499787090e0e1f3c0c88721192243748078de703ce078c65692c719a23d84717918d19421c648d485df07c2358286ec71d096a2f8c6488729021e4d9474f931903221c9c23892d726fa1c6403a8f61234e46246a290dd19a205540ab917d09ca4cfc0f1927b191a46ac6b38c1d1f7636142da85ab1dcd43368c090cd1bff1ca46bc80751bfd433639490cd021e06448c0900f03ce078c6568cd11ec237fe6ff8bc8a19b1ca4087918126322c1438e8be30e4e11c49978dd9162e43344978e5712fa3d740c8891f14661c8456189ab19c24b5c87386fd14921c644578c931e0a01d47b091a723124c0c63091b524a2476c4b38ec522fa410c7b692911df63a7c72883df198631dc5fd8fb5263a2a12974c7210c1a14847f792e91da5433679c8729021e06449979181276e1c9c31f8e511ec24b5c38c4e518e3a1c9c238932f1bb22c5c394810f23024c645828e9f1466395c4be8f5d1356338456181551ca2055c4b38e711e7a323486692a525ae1bf438c8c9323924624295917d18de16ac7f78a99155e2a146e153b78e52043c9db900f1792079c0f18c0a98c3360c63052c19e464f8c91b92c09af306440878f2f1a8a35e2655c31b24f53ff69e38dc29fdf1c843068fef0be63ff46e64ef18e421c8c7e292270c1a14847784c6198c23cba7fdc6df0c1a14847fd51db93564a944b391daa65f4604392932f1b4a1ca29bdca9926f54b0696090fa9987330c655923c9e4b034c792532fa65e1ca268ad16d1a2a360a745d2d70e321c7437e847107b232448be8e8aa65f0db438e932f0e4a4d0436a8d75a3f24b4c7f453418e4a47e43954dc3a18e370a950d04325e74bcc66192a0a7af139c0c890dca65f1ca4997836d1b4a1c9263fcc7f27ae4d029ced39d1aea37326d2c191021e3fa45d98da5050a37ba997d32f0e5647e43924d1591324e744574c93a5ae1c6438e84e907b232446498d14a65f4cbc8fc8724a65f1c94997871d0dea2f8c25a8c91153228cc4978e5712fa3d744d58ce10e461c94644836d150a2c1c56192d70e3222bc03a8d8317d24f0495290c71c5a3ca43924e2d962e29240878fe9234e40c48c48e2d1fce06a45ec89671ffe47b481290e925163b6c6d7532f9e521c9a5f1c72917c64cbc8cf871c97c7))) (q (ReplayFast.packedGroup 6 0x1c9c39090cd1a761c8c2ba860d06ca3fec7bb918d27213fee393828b06ca34ec3918ffb0aea1c7425a86f5021e47e47f887251d3e49da7fdc7270e521c8469d87230aea0d94145810f23f21c947e28ffb1d3e32a45fe8dfe9a7734ec9a790cd0e4233ac38c8075224e06845f18729213e38a49968a8517921624849863b0e4a3ea40a4814b1eee0d84180810f146626ac49788af1b0631ac6708be912ce40d495290c719122c1c79c86f1158646ec9998e7124f22a640db8e53217629247618b17062e409461c914b02c6056c4bf8dcaa4f31c6459592790cc2010405f8f32a24f34ec39090cd269e33ac38c871d224e01d45f1892f179226ac8408a33115e360c6358ce117d24f0495290c71cae25f444c941323da3bec6d98a85263e06448ec8729212618ec3928301021e1bc42c484b51d0e1b343678c91160e3ce4561896724ae247c63b8f2327c648dc677909122c64aec7078cb71282250c81b929d095e12ac7088d17162e35fc5de534f8e522f24866872106ca4d3c7bb920f231a445438c534f979234ec866871d096a4d3c39282831fd134ee3948bc90e4234ec8668727021e26ac8799115231a3ddc611827d060235fc94d8a850b12420c793929f1ae228cc9a388991db233841af836126a645b47ac840b081a18ac0c88ac31492370454c8e5303ce078c738903300be427c7198bcd034244cc92c88ad1d7a35440fd905114ba25fc9de8f6d254a4d548728db8a6ab2c643938b0726aa409480f941323d9308e5198be3125e2f248668721268e226476c8ce106be0d849a9916d1eb24454205840d021e064458c87270b122b0c3928b052142308c6dc8f9712fe4ef448f81a1033612e48db91e51d12437c9528f51115a4cec6e686ed0b52431c66c8a851e4e29245578a992566182430990af263e4e4c80d916321f6325c9fd92e09a77043c0c890f30e4e2f242c490cd0e3201d40d08f771a760d841af8e29029605247d690d1060235fc38c81a100ea064439391bb1b0e3af48998df121a64da48ec50d1a1e61c643938bc90b1243340c881a1021e01d469d8e291f5a483c39290d11f02064438c81a1021e01d469d814b1eee0d7c1b0872706364ccc72090891cc2057c8a550f38e4e2f242c490cd0e421c7425a8fad21e63454718862b284a3fa48f38c4920a134565f187211792162439390f30602433438e84b51f5a043c6bf8d150dea3ec44d58a330e3201d47f490a126aa353438e8a492342139c9869325200d46868d093c1254a481438e8db3150a428472b897d1eba33848638c9116321c9c56191b51fbe4c048d9902b22c62a6480d4d4d817e02f46a64fe986ca3fa2879c71d179212d437a87270b1243347d687210e4a1b4c85090f3187e190c32294250e3201d40878f2f02aa055c6554bc997921cac3948365235d5096315942497931cac5f18721219a1c945e4872906ca376458289ab14662b0c630814d27762c5c7bb810f20ee483c8c6807d223a3b146e98a990e3222b46c782fb0c564ecc6c1816702ba31fc736897f277a3dac4c98575254a2a144b3912f1b85444e8c691130e31318651989ab17c624bc38e8e5712fa3d746708bc925ae22bc5f48d8327824a94863871900ea1bf423887251bb22c143958ac306ca318477d8e8b234e46240878d791e5e46d468c917d1d8a05540ab81e31956323458b91c9149216ac8218a99155e4bca5e4c72917921c9c3958365258a3cba9ddc72b05164eea815c725160e35c487d5413923e504a66cccd920564a02866d0cd265e46043908729021e33347788be3125e247c6728ccd205634c463591a1265e410439490cd230228cc3908f6913563ddc6708075115a4c0c94992a5218e45dc6668f69219a1ca48c08f7700ea463403d932f0f9e043c0c88721029a41dc35a86b926ca36a488e8e2f03463c848fc93cca2ef45dc3948da5279945de39491811eee01f403d872722ee2c6403a87190c5646344d587cf021e28cc3908ac31e520c6c54c8b051b56379c4b386031f9218345428a4920493bc63918fc50c1a15d46d28bfd279a3ddc393807b00fa32848bb831b1de12ff639485750a42183436f810f03221cac0a6920f0e322ff4873872b0e520a2c290810f1d3e4edc7fa50e78e4e439c7c893149ed32f8c497891f19ca33348158d3118d6468499790410e5243348c08a3315861cac9078a99115a292498192931ed21cac394810f26322c149cd8b1720ee05344d58f771b524474952807b00fa068c86392051bda363c6e9834902ce0bec89d93c718fe4a82666c729219a4cbc8c08721199a1c8c36f860d0a4215d46d28cfb1b3a38d466687230aea1c84306932f219a1ca47028fc5021e46040a6920f19521c645fe8f910e4e0a2c74f4e358e561c1c38492771eee1a7403a8ca11c6a375c38c854f0a9611147744f919f223a7c63a8297255d333666690cd0e5246049d18f7700fa01ec9b0872722ee2c6451989ab17c624bc03a88ad1b0631ac670891f26062fa438c862b231a1f3c087872115863f9c18d8dd319562a645828dab18ea052491290c51bce4e744b38fdf2592492c0918603113240d469c89410c1a4a9477d8f41150a431c9808f711e464f8c5ea909125093336866872923024e8c7bb807d00f64d84393917700ea46343e7810f03224cbc390814d20ee1ad435c8da9223a) (q (ReplayFast.packedGroup 6 0x33f4391538f8e32488496b8d3b233e1ca2910c7290e4e34ec1b581e524421c9c7bb8d3b0e520dac392938f021e1ca29c7d38f271a1cac79c84b50b121bd49b74f778e3a34ec394836b00fe3dda67eccfd261d34ee69d91e10e524d14183810f1d4246049a981d71cb201d403d918d00fa1c6488a8dc5282a424c3934e599a761ca40eb8e591d420d7c1b0934526a646048668a85021e0c1c01a819123c2099c4d58f9915862f8c9068cf51b8a440c5ed840114923db482d8d3b268a1ca48f08ea1241a099c0c88035060e043c8818bdb23024d1a82dca3520b6377c8708de5160a06d48a080612762028c45684411b06448c2c48fab1c52427c3159198a247448c850871d1c7640cc952909f240a38bc98091b3212639cc58c90f726f55056a0a8728a22b34ec0eb803504ce4d1439291151f392f6e09981d717b63b3a67ac03504ce1c9467a93c51786018476e80d10145483669d872903ae3a841af8361268a4d4c8c0810f060e00d40c891e104ce1c649d88cf50da63714850871d241a38a47494cf58e4a06fc9e28cf501ca04e40a18beb1d824272750d0cd0e52043c69d830723c24d1475086d303ae4b4c6e98d7521461c9c8e78d0b1c5e447471491689a1734ec394810f0322342c5f090ea9a1701d48c69345021e34ec18381d71b8a1b4c01a819104ce342c6f781b517de443488190b519ea435c63d8bdf1e1639cc7d74ea18e52043c69d8307006a478413393450e4a075c6e98ea11aea2ecc9e28285255e07fc691910aa19b1ca40878d3b060e00d48f08267268a1b542bf90cd03ae371496991710e3a36948c0918521e234ac714920d0e324cec8708233230e01ec03e8df51f721c9a8c3d20d0e3206448c38ed09b4b34ec9a290cd25a645c438e8729021e0c1c0c891e104ce374c6d28f7726264d140878d3b060e075c6e2857f006a183429090b521ae33242a88ca0a627342c5f090eaa39f1ca49a28d3b239e3ddc989871ca19b4d142bf86d51a7600d48f082670e4a433464a91f91d8e1c9c6ba91812285433639290cd0e3135d63948d751b4a1c728f0c729135634ec9a28f9915862f8c49787230daa478448f8191006a0c1c0879103026642d486b8f3d18524604383870924522c1472c81d71b8a4b4c6e990a322e22f843938b170e3a37646838f7700ea37bc4568bed1b0638ec9528a4924ea38fc39186d51a0e15fc7eb8d47244e3f049d5869d0aaa155c6338f309c7f28d471f8fcd240a082c61290a5203e4a1c9ff52298e520c1c01a90b5021e064491482a12016459c7bb4c299e7a1ca469d8307006a043c48f91e1268a1c8c2bf89ab1f322b0c5f1892f18522c1472c81d71b8a4b4c8b88fab21e234ac38e8e29267628d4759836106be3ac43918d3b1e7a4d149698df49d631c9c58c831b1d620a341478def213e06840cd88ad1c0e360c9818e3b254a431c524920523da429472690b09d671ca469d81d7214637d439352d38e520d949b24c299e7a1ca469d8307021e4d149148c2903ae32546e290930e4d3cf6394810f1a760c1c01a8191268a1c8c2bf86d50e4a48a46148f3d2302459c7bb871d25a63acc71b8d63037607ac83490ca9e7b34ec392922918520644394810f22060c1c8f093450e4615fc36a8f3d18f639dc0eb8c9519ea1c9c625932d18623c9c25c8fcf1b9a38fa79ecd3b0e4a48a46148be3125e0644394810f12ce3cf45838307006a42d4099891f23c24d14391857f13563e6472c81d7192a43343938b17115a4cb46c19303096a12e48479035280e4acc9528a3523263bec84993450e4615fc99684b9280e28d425d87291a762b0c5f18f391a3e3e9c524840d208642945948b2b227a0a8c33184ad24d2304c6e351678e5201ec03e916698531ca41418c289c0f2ca45958e0722120b6487f8ea4a3db28d469d93451f32431c72c8ac3240a4294821908f23d942965419301214a1c8a9b2c729021e4d948de50a5a14a4a2487d8e55203147869a287230afe1b543948d3b0e3201d40eb8307021e473c86687251b8a45c438e81a11eee478484f51718afe1b5439484b5262645c439350cd80ea4d1436a87291a76325439390cd23023ddc6ba871ca39f1ca41b28729021e4d948e750cd80ea1ca48668729268a34ec25a93c9265a3ce48e750cd8e3a483c0d0932d1c52427a7d3c1d71f4d4d169a287289853043c1b291cf00f630a29a2c72b06ca34ec08793450e4e433414b82991d8a4abc69a9384a19b34ec395836523794e169c28718a39f0d948e74d3b9a761c8c86687211ff633ac8d3872899d733ac9968db30e521c64714871d00ea068484f51a786ca34ec3918575219a1c848d3920f22263dda8d3c3651ff634ec391857525ae1c6403a810f234e3a2c6bc8d191d8a078c8fc936b19521c927fdc729219a34ec3918ffb1b661c743958b190e4e1c842ba89ab0c1a0c6c0c8810f27fa09f418091d71afe079c0f1929b20f640cc73e53fd94662f8c49790cd1a761c8c6d993fd19c21c842ba872b0daa42cc5248e550c1a2a0c5618725160a481c72d891f11321714672916d1ea249449de8ee1278e431c98f904323663f1482090fb22c62a6480d4fc58e4234ec3928fc5160a1c8c2ba872b0daa42cc8668db30e3a39545418ac324ee46d494491cb22c643ec5958f6f0c9e2f3c8dd4e7d8e32068473e4ffb8e52) (ReplayFast.packedGroup 3 0xe3e1c6c7bb8d9b0e3d3dde7bb922108e234ec394836b0dfa4e3c273810f25594e3e7bb92210dfa11c469d872903ca0dac03f938f0e56467c67987230aea0644087936d23f2483c6a287251c3a1b7c84283d91b6e1ca40f2908d06d6344c92f4db78e4218346db85ab239235a464f8ca8a33f488469d87290e32467c96b538fa44234ec39481e51eee0dac25a938f211a4dfc5fc91f91766474c67e4bf99eee1ca40878d3b06d601fc0c88d4524424dfc2c484b508e207943928bf9241e33cc6c6872326ca1c84900860d1d3e351c261938699fb))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008804000040090000000000000000000004080000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008804000040090000000000000000000004080000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008804000040090000000000000000000004080000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 79, 86, 172, 175, 186, 206, 215, 219, 234] 0x40008804000040090000000000000000000004080000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
