import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1288a0)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be35c678c7)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xee15c1b817)) (.fork (leaf 0x1021c437831) (leaf 0x150870))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1005f93f0)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcb58f240)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1346614c0)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x5602c)) (.fork (leaf 0xfa1b43284d) (leaf 0x14b866))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x12c8a8)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbc5712e0)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x125643484)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xee19c2b847)) (.fork (leaf 0xee1cc33837) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1338b6)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12581a)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x14167b284)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d21a432829) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x12a824)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xb355f2bc)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11de34270)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ea1d439835) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x105147) (leaf 0x105e04406)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xd2d9e33a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13a66d280)) (leaf 0x1da3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14620c11803)) (.fork (leaf 0xfe1bc3582f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xfb5ef25c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc3d802fe)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12d653278)) (leaf 0x1ea3b4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023fc4087f)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x110e1a432)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xdfdb824c)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1448d8)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xd219c32849) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe7dc838e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de3ac738e3)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1378be)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xda19416825)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1035ff260)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xcf597242)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13766727e)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x2102202402803004)) (.fork (leaf 0xe21bc3384f) (leaf 0x14c868))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf75e725a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc05792f0)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x12964b276)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xee1cc2b853)) (.fork (leaf 0x1021e43a869) (leaf 0x2bb))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10e615266)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xdcdb2362)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe619431823) (leaf 0x144e82286)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 4 5 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 42 4 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x12b826)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11b806)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x121e3c272)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1722d41c835)) (.fork (leaf 0x1ea1d432835) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10960b414)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd65a5348)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x141852)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12f8ae)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0xc758730c)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13165b27a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee39c5b8a7)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x113e2043e)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xe25bd24e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1458da)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(prev h 6 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 14 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce1bc33827) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe6dc6250)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ea3cc6a8d3)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0xe214426849) (leaf 0x117e2826c)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1025fd260)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xcd593242)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13f8ce)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x6a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf55e3258)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11d80a)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13b846)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c2884f)) (.fork (leaf 0xee19c2b837) (leaf 0x2b3))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10d613266)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdbdb035e)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x14267d4f8)) (leaf 0x3d83f0780ed1c83305606c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 41 6 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d61b43582b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xeddd4254)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb5563234)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11fe38270)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x7a0ec1a833)) (.fork (leaf 0xfa1d432835) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10760740c)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd4da2246)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13b66f280)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x15222414809)) (.fork (leaf 0xde19c2782f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11f88e)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12f65727a)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c5b897)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x111e1c436)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xe0dba24c)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14968b288)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 24 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 13 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21a432849) (leaf 0x1488e0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe9dcc252)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xb155b2b4)) (leaf 0x11218f)) (.fork (.fork (leaf 0xae15429843) (leaf 0x11be3026e)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0xde19c17827)) (.fork (leaf 0xea1cc32855) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x131832)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xd159b244)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13866927e)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xde1ac3384f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf95eb25a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11e88c)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x13c8c8)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239434865)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10fe18268)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12689c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x145e84506)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 6 1 2 (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x7)) (.fork (leaf 0xda1ac3284d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf15db256)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb956b236)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x13a844)) (leaf 0x1141df)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xba15426845)) (.fork (leaf 0xf21dc33837) (leaf 0x1568fc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10a60d418)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd85a9248)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13ee76282)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x13a2540e815)) (.fork (leaf 0x10c16f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xff5f725e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x120890)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13365f4bc)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63ac5d8ab)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x114e22442)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe3dc024e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x14ce92522)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 33 0 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 40 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 14 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce19c31827) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe65c5250)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee39c6b8c7)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0xe214427849) (leaf 0x11762726c)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e61cc31853) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1308b0)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x121812)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x5b036)) (.fork (leaf 0xda1942682d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf45e1258)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbd5732e4)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x126645274)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xba16c2684b)) (.fork (leaf 0xfe1dc33837) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ce12266)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xdb5af24a)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x141e7c4f6)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 15 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 3 6 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xecdd2254)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb4561234)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11ee36270)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1622bc1882f)) (.fork (leaf 0xf21d42a835) (leaf 0x154878))) (.fork (.fork (leaf 0xb212423809) (leaf 0x106e06262)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x123896)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13ae6e280)) (leaf 0x1d638c6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x12222408809)) (.fork (leaf 0xfe1bc3384f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xfbdf025c)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc4d82302)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13d84a)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de33c5788f)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x11161b434)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xe05b924c)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x148e8a288)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 13 6 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d21a433865) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1298a2)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc758e3)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x109151) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xea1941a825)) (.fork (leaf 0xf21d439865) (leaf 0x152874))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x103e00260)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x122894)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x137e6827e)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2402803004003004)) (.fork (leaf 0xe21bc2782f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf85e925a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc157b2f4)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x12a64d276)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xd219c32863)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x2bf))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x134838)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdd5b3364)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x145683504)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x5)) (.fork (leaf 0xe21b43584d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf05d9256)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb8569236)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x122e3e272)) (leaf 0x3bc3f8700df1b43584f05e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0xf21dc39837) (leaf 0x185703604))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x109e0c416)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x124898)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13de74282)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xde13c1780f)) (.fork (leaf 0x10616f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xfedf625e)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xc8589310)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3ac568ab)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x114621440)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xe2dbe37a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x14c69128a)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 32 6 (by decide))⟩,(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 40 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 22 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 6 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 14 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23dc798d7)) (.fork (leaf 0xe21a433865) (leaf 0x1478de))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe75c738c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1d239c728e3)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x118e2a26c)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1422741081d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x102dfe260)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xce595242)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x136e6627e)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x72064)) (.fork (leaf 0xe21bc3584f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12d82a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbf57723a)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x128649276)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xba16c2a853)) (.fork (leaf 0x106a0b) (leaf 0x2b7))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10de14266)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xdc5b1360)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x142e7e4fa)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 4 3 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 41 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d61bc3584b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xee5d53a8)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xb6565234)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1398c2)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7e0ec1b833)) (.fork (leaf 0xea1942a835) (leaf 0x15587a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x108e0a264)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd5da4246)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13be70280)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xba1340e80d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10613f) (leaf 0xfcdf23e2)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc6d8623e)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13065927a)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da394568a5)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11361f26a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x12781e)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x149e8c288)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 1 6 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 39 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 6 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d21e434865) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xeadce252)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xb255d2b8)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xae15429813) (leaf 0x138840)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea1d439865) (leaf 0x153876))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x105603262)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xd1d9c336)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x140850)) (leaf 0x10e1e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x11620c05803)) (.fork (leaf 0x1de1bc35867) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12e8ac)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc357f23c)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12c651278)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023e440879)) (leaf 0x1021fc3785f)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x110619430)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdf5b724c)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x146685508)) (leaf 0x2023c4768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 16 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 0 5 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 24 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 39 0 (by decide))⟩,(bitC h 51 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 63 [64, 55, 47] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 42 7 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x4e01c)) (.fork (leaf 0xfa1b43584d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf25dd256)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xba56d236)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x124e42274)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xbe15c27847)) (.fork (leaf 0xfe1dc39837) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10ae0e41a)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd95ab248)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x142854)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1021c437869) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xffdf825e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xca58d240)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x133e604be)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f63cc5d8b3)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x115623444)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe45c124e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x14d693524)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 33 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 14 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xce18c23827) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xe5dc4250)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de39c678c7)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x116e2626c)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e61dc39863) (leaf 0x1508f0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x130830)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xcbd9031e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x134e6227c)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x5702e)) (.fork (leaf 0xfa1b43282d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xf3de0258)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbcd722e2)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x125e44274)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xa213c2684b)) (.fork (leaf 0xee1cc2b837) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x10c611266)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x12589a)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x141e7c284)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 15 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x112a23)) (.fork (leaf 0x1d21e434829) (leaf 0x149862))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x12a8a4)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11a804)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xb615429813) (leaf 0x11e635270)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1622b41882d)) (.fork (leaf 0xf21d432835) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x106605262)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x123816)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13a66d4d8)) (leaf 0x1f63ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x18620c21803)) (.fork (leaf 0xde1ac2782f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xfb5ef3dc)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc4581300)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12de54278)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2b44e88d)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11161b268)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xdfdb836e)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x148689288)) (leaf 0x1f63d4798b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 39 4 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 13 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [122, 125, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xd219c32829) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x129822)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3cc738e3)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x11a62d26e)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x15a29416825)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1035ff3fc)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x122814)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1376674cc)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x610a212422843084)) (.fork (leaf 0xe21bc3382f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf7de825a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc0d7a2f2)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x129e4c276)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x20238440861)) (.fork (leaf 0x1021e434839) (leaf 0x2bd))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x10e615428)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xdd5b324a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x145683286)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12b8a6)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb7d68236)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12263d272)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1722dc1c837)) (.fork (leaf 0xf21dc39857) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x109e0c264)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x124818)) (leaf 0x1131a7)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1418d2)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xfe5f525e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0xc7d8830e)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13e8cc)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1622bc568ab)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11462126a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xe2dbe24e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x14be9028a)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 2 2 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 22 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(prev h 6 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 14 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14785e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe6dc638a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ee3cc6b8d3)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11862926c)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x151872))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1025fd3f8)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xcdd94242)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13666527e)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x6d05a)) (.fork (leaf 0xe21bc35867) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf5de4258)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11d88a)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13b8c6)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xb215c2a853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x2b5))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10d613424)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xdc5b124a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x142e7e284)) (leaf 0x10e1ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 15 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 8 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 19 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 41 7 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d61bc35863) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee5d5254)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb5d64234)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x139842)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xea1cc1a833)) (.fork (leaf 0xfa1d42a835) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1328b4)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd55a3246)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x13b66f4dc)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19222424809)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xfcdf225c)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc658523e)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12fe5827a)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec4e89b)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1358ba)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xe0dba372)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14968b514)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 1 5 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 10 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 13 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf21a432829) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xea5cd252)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb1d5c2b6)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11c63126e)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xee19c1b827)) (.fork (leaf 0xea1cc32835) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1318b2)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xd1d9c244)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1386694d0)) (leaf 0x3d03e0780e91c832054068))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xde1ac3382f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12e82c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc2d7e23c)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12be50278)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c440871)) (leaf 0x1021fc3b86f)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x110619268)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdedb624c)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x146685286)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 16 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 38 7 (by decide))⟩,(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 63 [64, 59, 55] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 42 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x87)) (.fork (leaf 0xda1ac3282d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf1ddc256)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb9d6c236)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x13a8c4)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xda19426845)) (.fork (leaf 0xf21dc2b837) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xb613425843) (leaf 0x10ae0e264)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xd8daa248)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13f677282)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xea1541a815)) (.fork (leaf 0x1021c43786d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xff5f73ec)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xc9d8c240)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x133e6027c)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc5b8b3)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11562326a)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe3dc037e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x14d69328a)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 25 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 14 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce1dc37867) (leaf 0x15069928c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe65c5388)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3ac678cb)) (leaf 0x13a2444688b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e61cc31833) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x101dfc260)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x121892)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13f84e)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x6704e)) (.fork (leaf 0x1da1b43284d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xf4de2258)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbdd742e6)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x126e46274)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xbe16c2784b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x10ce12422)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xdbdb024a)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xce19431823) (leaf 0x14267d284)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 15 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 70 [69, 72, 78] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d61b43584b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xed5d3254)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb4d62234)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11f637270)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x720dc1a833)) (.fork (leaf 0xfa1d432855) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x107607262)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd45a1246)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13ae6e4da)) (leaf 0x1f63ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1322240c809)) (.fork (leaf 0xfe1bc3382f) (leaf 0x168eca592))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xfbdf03de)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11f80e)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13d8ca)) (leaf 0x1da3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba3544e895)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x111e1c268)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xe05b9370)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x148e8a512)) (leaf 0x1f63cc698b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 13 6 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [125, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d21c434865) (leaf 0x148860))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe95cb252)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb0d5a2b2)) (leaf 0x31c3384f09011e2284300e)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11b62f26e)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x7e0dc17827)) (.fork (leaf 0xf21d439835) (leaf 0x1528f4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x103e003fe)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xd0d9a244)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x137e684ce)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x640a813024043084)) (.fork (leaf 0xfe1bc35867) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf8dea25a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11e80c)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x13c848)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xea1cc32863)) (.fork (leaf 0x102a03) (leaf 0x63e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1348b8)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12681c)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x145e84286)) (leaf 0x1de3ac678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 2 (by decide))⟩,(low h 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 23 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(conC h 0 (by decide)),(finish h)⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x85)) (.fork (leaf 0xe21b43582d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf0dda256)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb8d6a236)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12363f272)) (leaf 0x10d1df)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x20230440841)) (.fork (leaf 0xf21dc33857) (leaf 0x15687c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10a60d264)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xd7da8248)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13e675282)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x7a0d40e815)) (.fork (leaf 0x10a16f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x10210418821) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x120810)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de3ac578ab)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x114e2226a)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe35bf24e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x14ce9228a)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 2 4 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 32 7 (by decide))⟩,(bitC h 46 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 40 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 14 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23dc798b7)) (.fork (leaf 0xf21a433865) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe7dc8250)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3ac728e3)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13783e)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x7a0d416825)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x102dfe3fa)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xced96242)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x136e664ca)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x79072)) (.fork (leaf 0xe21bc3582f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12d8aa)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbfd782ee)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x128e4a276)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1021e43b869) (leaf 0x2b9))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10de14426)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xdcdb224a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1438d6)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 4 4 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x10ea1b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xeedd63aa)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb6d66234)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12163b272)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ea1d432855) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10960b264)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd5da4346)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13be704de)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xda1341680d)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x10b13f) (leaf 0x12f82e)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc758723e)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x130e5a27a)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2dc578a7)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x113e2026a)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x12789e)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 1 7 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 10 6 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 39 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 6 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d21a432849) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xeb5cf252)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb2d5e2ba)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xb615429843) (leaf 0x1388c0)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x7a0ec1682b)) (.fork (leaf 0xea1cc2a835) (leaf 0x1538f6))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x105e04262)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xd259d338)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1408d0)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x12620c09803)) (.fork (leaf 0xfe1bc3584f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xfadee25c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc357f2fc)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12ce52278)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023f44087d)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x110e1a268)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xdf5b736c)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x144858)) (leaf 0x2023c4768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 16 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 5 4 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x4f01e)) (.fork (leaf 0xda1ac2682d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12c828)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xbbd702de)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x125643274)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xde19c27847)) (.fork (leaf 0xee1cc33857) (leaf 0x15787e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x133836)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd9dac248)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1428d4)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xbe15c0f817)) (.fork (leaf 0x1021c437851) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xffdf83ee)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xcad8e240)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x105159) (leaf 0x13466127c)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ea3946a8c5)) (leaf 0x19623445883)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13683c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x128820)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x14685c)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 3 3 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 11 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(bitC h 43 0 2 (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 69 [70, 65, 101] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x162a74ec0f701f2376a74dc8b10c893a6626184889d2f1bbc3798dd89d2b1224749c331065e375a748c8450422226c1064e8f8dc6211a6e5c8490e06372c3834e8d86460c7c6eb4e8b90960af471d4e8985f60c046ed4e87998e335a715ce2b166d3a167158b349d0738ac5994e819c562cc273fce2b165d384e7098a4a9cfb384c5244e7b9c26291a73cce13148939de7098a429c17382c51e4e759c1628ea739ce0b147139c67058a369cdf382c51a4dfd9bfa287a736cdfd143939ae6fe8a1a9cd337f450c4e679bfa285a732ce1d141d398e70489bc9cc338244dd4e5f9c1226e272ece09136d396e70a899a9c1f383c4c54e599c1e2622708ce1112f93816708897a9c3325b470c8e0512bd395e70c895a9cab20ec35d4e539076145a728c839053d393e41c80969c9b20e40274e4b8736212a724c28b0d4e2132723c8171c8b1adc3be4e43907e024c720c3b301d538fe37d884b1c7b0eac1c14e3b87260e1271cc8430c0e23943024e378656375a71ac59f0c0938ce30485930bed349e6938dd69c6303bc41f4e2f96922d2c716c6b9053a211a715cb2b1bca2cb2714c84504c2099442185a90ca1389e41f80eb19ee03c2712c75d0ebe3762711c17b0bf1340616c8d0105c1388642085f711c617d2700c993132a37ee2a18081109137f65098de31429382e5188a331c0f16ac421813f0b5a2112701ca211126288a6ffca4d149e38360af8169108217244214e13947e37ac5204e1f940227fc4eb888d13b1387670e89ef13f9387670e8e1f1c1226fc70b89b11c26268470789911c1a37fc7018e071c1637f46fd8cd519a624826fdcdfb125d37f66fe893c9c17382c4a34e079c0e2552701ce0312c937fe6ff89749c1b38344c14e1f9c12385c70a8e0f1c22274c4ea89c1138626f44d689af134626744c5897d1c3e3814700895d12be25644a68d851295387e4b6896701d220fa70ece091c2e38544f489eb13ae276470d89cf137a26bc4cd899310f2265270dc9d913ae270444389c29c3338644a48ddf12953866700894c9c1326cc6f489b49c2f3854709899e9c2b385470b8e091c0a38044b7897112d225744af8959129a360c4a54e179c2225fa70ace0f1319384e7098e111c1a2602709ce0f131d38464bb8de712f1383e4c28de1130d38366ff8e0912e537fe7018dff12c5380e7038e0312a5381e7058e071289382e7058e0d19a6334448f4e0d9bf624b2705cdfd127538266ff8e0512c137fe7018dff12a1380e7038e031285381e7038e0919a2333c48e4e099bf624aa703cdfd127138166ff8e01129d37fe7018dff1281380e7018e05199e333448d4e059bf624a2701cdfd126d38066ff893f1c02380c6658cc9122d380e6fd89249c0337f44994dff9bfe38046668ccb123138066fd89269bff24d46fec839126137ee41a89229bf30024470800a9bef002446f800a9beb002446e800a9be7002446d800a9be30024469800a9bdf002445b800a9bdb001443580069bd7001443480069bd3001443380069bcf001443280069bcb000443180029bc7000443080029bc3000442f80029bbf000442e80029bbb20ec41b88569bb720e441a88549bb320dc41d88529baf20d441c88509bab1f7c0054dd38fba002a6e8c73b0015373e36380069b9b1b140034dcb8d86001a6e4c6c1000d371e35f80069b8b1a6c0014dc38d32000a6e0c5bd000d36fe2dd80069b7b16e40034dbb8b6e001a6dcc5b5000d36de2c480029b6b15740034db38ab6001a6d8c559000d36be2ab80069b5b15540034dab8aa6001a6d4c551000d369e2a780069b4b15340034da38a96001a6d0c5310005367e29680069b3b14ac0034d9b8a52001a6ccc527000d365e29280069b2b148c0034d938a42001a6c8c51f000d363e28e80069b1b146c0034d8b8a06000a6c4c5010005361e27f80029b0b13f40014d8389f6000a6c0c00709f200126bfc00709ee00126bec00709ea00126bdc00709e600126bcc00709e200126bbc00709de00126bac00309da00026b9c00309d600026b8c00309d200026b7c00309ce00026b6c00309ca00026b5c00309c600026b4c4df0011359e26e80089acb136c0044d6389a600226b0c4d10011357e26780089abb12040044d5b88fe00226acc47d0011355e23d80089aab0efc0044d53877a00226a8c3bb0011353e15880049a9b0abc0024d4b855a00126a4c2ab0009351e15480049a8b0a9c0024d43854a00126a0c2a3000934fe13d80009a7b09e40004d3b84ee002269cc275001134de13980089a6b052c0024d3382920012698c147000934be0a280049a5b050c0024d2b82820012694c1150001349e08980009a4b04440004d23821e0002690c0ad0009347e05580049a3b02a40024d1b814e001268cc0a50009345e05180049a2b02840024d13813e0012688c09d0009343e04d80049a1b01b40004d0b80d60002684c0690001341e03380049a0b01940024d0380c60012680c061000933fe02f800499fb01740024cfb80b6001267cc059000933de02b800499eb01540024cf3804e0002678c025000133be0028023000d33b60028021000d33ae002801f000d33a6002801d000d339e002801b000d33960028019000d338e00080170005338600080150005337e00080130005337600080110005336e000800f00053366000800d0005) (q (ReplayFast.packedGroup 6 0xe22802c389118a0e0a801c7d720033dd43d64fff8fae211a7fec84d050e12b41f14ffb909a0a1420883e69ff31fbc37888489fef0574121823a9feb118c0aa84329fe717342e98dd89fe3099441f4fef849208d270cc1dd03b6375a788cf11109d399642185a91ea5386e0ae82349c130dec38d88489c2f0bcc4234e158bc2178c6ec4e1d9bbe1412730c5dd0bae3762760c12b1d822102731c84b05d60b941c14dfd9a5234fc6eb4e0b908a168432c86529c2720fc718887f01e9380e1b6836910b13fae7f58e031c26382c7368a2f1bfa398c7308e1d1c2a385c7048a0f1422386c73289c3138228044ff8993132a03442b2883c9ccb266c4d78e65138227fc4d180e1107d39964de89ab137627444f289ef13f1398673089cb1cca387c4f04e639cca387c73189e513f638745084e039bfe29627f5ca6d14d63fac52d8e0314b93fae7368a2b1cea39f4708cdff14ad39b67368e111c1e27ec7f58e6313cd38465068e0f13de27da707cfeb13c6278470d8fed9cbe271a7f5ce5f1cc2273272fce5f1fd63fb47078e111fd238627f6ce0113313fae7ee89a89fd320fc4b38f4f12d13f9e58e8def163d3f965ab8ded16b13f8e5b28b670582212a7c6c83f181a0edc6054f9f9f3e3e344268c6d0f8e31ba7cfc84118da11246374f8d98da111c6374efb9df6325c7c68c949df7213477d8c971f3e325277dcefb109d396e65b8df719713f8665f8df91981398e73089d11cc63f7470b89ac9cc339847f08e011cb53f867ee89aa9c03264c700883d00fe26527efc20710893f764d18f1d13493f6e4ff8a010b0615f46ee4fd9972e2ea45d58b9d173e2e444648b869d9721142d4868f1d953f5e03b806e9fab212418c827f069d3f4e6ee8fd19bd2376a7e7c295058a09f27e6c50b0bf13f2e2cf86029f8f379415d8fc69f9320943e187ae9f8f0a0413e4fc58f6a241c3d74f45907a0e6c1c98f451d553f0e628841718a53f063a38fbf8f821eca7dccf911f713ef637c85390a653eee7038f1d0c9a081a7dcc6cd1e0d367e42186011f66367c6ee4fb590923ed448487089f6f21343b988ff0ee93ed638088489f67210c7a98db90c013ec6188830b1bb53eae42284c91f563ebe4228f631f5b022c6ed4fab908a04d47b24fa997be2f84794872910913e9e42787e912121fc271bc3271c6d3e9610888449f47343c68981fa9f431ebc47b87b69f3f12747cecf8d10993e6e246884e9f33213c40b87510fd13e5e1ad8d4306c13e563a4874b1bb13e4e2f988409f230e644254f8f866e212a7c6c7ff0942213a7c5c84b01920ebc1c34f79842a085c10d8ddb060e3de442c4f89838e07246eb4f878ff61d043f94f85909603241c34f838ae620f27c0c87b03fd3dfe10b812304013df60ea816d04ba08ca7bdc13b040d3de621a830905c13dde0e4806e9eeb1b243658dd89e9f3d3c02588429ee710442098dda9ee302dc05d8dd69edf0f7c1ee8dd69edb212438388ff0e113dae11a823f116a19da7b4c70310913d9e3b7884c9ecb085c1074f63840e08346968f618432376a7afc57f0b02216a7aec7910f1a1e2c3c78ddd0af215ec42d4f5b98a21e4c6294f599d460d747abc7250e5637727aac1fb10ee07fa7a9c5fd10853d464268413024a0f9a7a7c04d0a2a211a77cc4c31df13d362c2858710b534ae6958dda9e9732742658c9e9df7325464b8efb100621226d1c71f0e3a3772770c4ad068d3ce641e8f391dc2368c6d2856a9e933b943f44f478eaa1d4c6ec4f458a7a21227a1c2f1108d3d065448a9e9e7f2b5410e8ad69e7b03cc41f4f3b8e162122766c3c91d993ce641e8db11b5a15aa79bc41d10b13ac64218ee311323ac279ac78112061e12799c5cb1e63163c2c54f2f8b4a1df2796cc811be6320a76bc67d0d0e3b5c795c8ad04693ca65ef837117c13c9e6288c530f2e1e646ee4f2581ea20fa76dcedb10893c8e3f688fd0fe53c864258387119a0e0a78fc5c70f653b6e2d48eda9e3b025441f4f1b97762f2a78ccc171be23062789cca11e253c5e425832907053c5632b88449beb37d46554f139bea32a2788c49111561222787c237115208ca786c77f12261e0a785c5d1105a1ed2779cef310893c262ca8ddc9e0f0e144254f0583961232781c62f0b153bc640f8ef09e031ecc48a87b09dff182c307885a9dfb314420a8c529df732542578c969df3072c2494df5994a37d46534ef78b521df277ac6430c823762779c8191de316a43274ee58dfe3b92777c63f0c7a3762776c8cf07093bae3a88e469dd307641194ee78b8e1ee2772c6fd1bb13b8e0d588429dc3211432b88fb0ca13b7e2fe88f30bfd3b761c1884a9db7211440c87d90c9e18fc31e8ead1bb21acc3be4ed9870e212a76bc6871d693b5642085f111e617ba769c5e51c713b46406881310b53b3642781cb1d993b3e18b838a9d4b3a944244ecd8936123a765c8450c7620643274ec9908e3b1c45f82f09d8f0bd44234ec58c76213a761cdf509a93b06096859b10993afe130823c9d7b0ae41598dd69d77116c22e85fc9d73211440d864e9d6f378c2c685cd0b153ad60e2823c9d670dbc1b58dda9d63069c4214eaf8dc2240c3724ead8eb21d6c6ec4eab8ae220f2751c7151d453aa64258399070a3a9e19983351bad3a966e587071d471c646ee4ea18aea20f274fc5a50eb6) (ReplayFast.packedGroup 6 0x39a45c14e2b95f638aa89ecafd1c5544ee5698ae6a2732b44573513795a62ba289acaa7157544ce5548abc9fd73fac54b51319fd62a5272fc9f31ced39b67368e5f139139b64e289de9d0f32bc7434e6b995a3a1a73accaf196539f66568cb2a25f44bc53f4e11a25e29f27f5d12f1fd62a0273cce7914c944be8978e111cfa39d47358e6d145944be73c8a68a25b39e45334e8799623a1a6facca31be93bee6498efaa257324477d503f991e40fa894cc8d207d3cb66358f2ca24f31a47964fe998ce3fa27c6cc651fd1395e6318e569c0b30247024e59980e396278ccc051e323e346084f199e32307280ecb8b1c5f3f8c5ba4e69968e39a2738cb451ce139ce5a18e729fcb2cfc73d4fe39cfe3f8c7f28b3d1c5e2d327f2cfe516b53f8e7f18b689c572c347154e8596163a12741cb091d053f9e5828e809cff449473f8fe7160640745894fe79fce2c82892caed22472b64890cac3223f2ab488eca9d22372a1c733ca731cdf37fc52f4e77940a3f726ffcf9f1bfe39dc7378a251406399a6ffcdff14a13e7e4f88e5b938a276a72ec9591cb93f864ab8e5c9d0f3a1c7f08e5b19793f867f08cc49d0f3a1c7cf8e5b19753e7e7f08cc29e5b3cb463f8f9f18e93cb67968c889fd33fa463e8f9f18e53fa67968c869caf395c63d8f9f18e1395e7968c849c0b38147c68c149c0b3c646104e599cb23e346094e599e32307a700ce011f1a303a700cf19183539a67348e011c5e2d52700cfe516c539a67f18b709ce339c47348e2f16a539a67f28b609ce33f8c5b74e739ce639c47178b509ce33f945af4e739fc62db273dce7b1ce638bc5a74e739fca2d7273dcfe316d538ae7158e7b203a2c6a73dcfe716513a167428e7b203a2c6273dcfe7164d3a0e7418e7b203a2c5a73dcfe716493a067408e7b203a2c5273dcfe7164539e673c8e7b1cd628a47394e799bfe29527eecfdd1cf239c47348a269fbb37fc5294e5d9cba3f747008e591c0a395c7f451198a1a00e441e51179802392c5ff5115876e20fa7fcc49b096212b47fc4f639ec6211274ac84f097e3a527bbcde1011a3dda889c243025207fa80ccbdf17c23ea480c51119bc214dc2994fcb908618247e5510f90960cb41d59004a21b378403a806ea217212c1c99006a213378c1e3811f022d3d161cc8f449f9b21043068fcc9eff3784058808d00dd3ef66f08fbc9f03085c0918f811efd3cc66f18f309ebb37847bb4f879f0e213a7b2c84502623d927afc78b0f1a3d7c7ae51079be21c8439e51059bc6058409c8116a2071ef43e687b29c6738cc4204e2984ba38a2880cff104d543fe1228eb49d3f378c74f50fd86c223041b14fd781823784047831d039e3f5a87dc36510fe0d7a87cc83d0ade239c75050f7846a228411c4df7872e37dc21e84d89a8f21346a38d4d07cd43d66f58413026606b4092814ca1e721040c0888f030543c6247884ea1df37a405750ed8c02210a875c48f109d43a6244884ea1cf124442750e58caa2112871c651108937be6f78696a1c3180c42150df8c0a210a86ec5f91081436e1a38848a1b3379434e4df39be61f8286bc7711099435636e8846a1a70e3442550d18716212a867c389109543362b6883ca19715ac41e50c98ade20f2863cde90abd43163848848a1871c1442450c19c0e20ec2d74e4f9e3a393a85fcde504f942f63838848a177379c2974eaf9d5e211a85cc6df108d42de3708846a16b0f8c42650b39bc6045a858c345109142be1a48848a15b0d2c42450ab869e2122854c34d1091429e6f585bea14b378403750a381b620f2850c0dd1079427e6ef8028a13b0fac426509b87c2213284cc3e71099425e1f2884ca12b0fa442650939bd60532848c1871081423e0c08840a11b05f4420508b83062102844c1851081421e6f1858aa10b082c4225083841a2112840c209108941fe1078844a0fb1dd4426507b8bea210283cc5ef108141de2fb8840a0eb17c442050738eee2132838cdf7106141be17b8846a0db0bbc423506b8fda213a834c7f1109d37e66fc8832a0cf1fa442750658eda2132831c7f3109d41863f7884ea0bf1fac427505d81da20fa82dc0eb107d4166245884e9fdb37842994e0f9bf21382735ce6b1c1e282470f8a0b107e27bc4f989dd1fda270406589c29c1f27bc7075057838a415612e823e9b472f7c6d18be0a0a705fc4205051858a0b2c6eb504f909e206431d8fa6a09b031c0618dd6a09720fc133804501d5412654186111509411e21c84470fa23c2a822c3cd1bad410e078883e9c6b210c3048e34a0831c84393885a9fd33fa44b54e0f9c1e27da77dcefb193540fe77d8c989c0338044cb4fdd9fba269a81ec7cd0f6940ee01a8d0705b53de610c82171bb60a147bc82e09fff0af416082b51ffe1eb281cc8450126099c7ef50378bfe210a81ac1fd112a0802819c46508a22162818cc770fa631e2817c1271a6a07fa816cb9d06062e7a815cde106463f5a814cad50cba2b5a813cbdf0e362f82812ce271bb5408e16c8d4705b5408630f81c31bba407e6f68ddaa03b2c447f88b0ea0372b8c5728ad515ae2b244598ac0a0331c8c42d50178c9e211280ac84b070622141c64fcf9bca0c647e7501385c221b416e50118f823f12807c849062e0e4c1a7500d819208fa805c1a91085402609d8139108a1a3c4215007862e))) (q (ReplayFast.packedGroup 6 0xbf417f8858a53b3a24148906ea53701f403f8f68a53301e410c8200a52f04a494b5239895a48e294bc037088a062294ac847205a2ea2767c84b072a3b3a949d02d174945768188c4b24c245748958f8d250f37d48948f13250d4a4670a87ac9fd7212c15e928587323bb67768ed8a51f118c7798842a2633974898928f14de4a349428feaa51f38447f5528da49a296a7f0cc230eae309272eca211d82288a945d28b1cba44647f0528b90823f8401d8e5ca51349b441e5287996a3a1a942ce79225d4a0e0ae928188b210ca93fd04914b9469e0d691a6a4fb20643a887f4a1f70a4c1b590fa9b9337243c2520da41a210a75bcdd91e8e169c75b5211a422212a93dc84f1036489a724c8491c9215047b4527991ce3cea93bc45b086549d635b8788a4e7059c938c2611e1d49be14b90bea4db0e843988848a4d700bc84f52699b3a36648654edf9dbe210a90dc085243537266e4877ca4cf12cc24a8492a02b0e9c80a4e39908618242ce8e38a4172f245eb920aa4cb1d04835521584b64852931c6091bb9498662c8c5b1dfa3104622525f857e0aec916525d8d3e436292dc31105ad48e603e9238a4b32a0c0dc8a84a4af2b5432f8ad69fbb41245388e809c3f2f0c5e98be49cdb39b470f8fdca4ab0afc15d922aa4a72e94928cb7b1721493e54186231509493654181b31509492e5ef837917c14926421859f0f0a36fc86f5247986a3112922c83f2487024c82d5225a44a210a920ce7d1cd5488e4218e650b52488a91fca830c3e2a1278acaab156536f642188450b3a437c6de8f14a47b210c422859d21ca36f486f523b9b4e377291cc12903f148de24d8492a46b2b543308ad69eaf2f7c7ab8be0a46736d46d690bca46304a484a4daf9e7636bc7b4520984ae098c904522f85920b0c6eb522d83aa075c6eb522b839a073c6eb52299506185c5425209881e4822913d061122a41aa912c5a90fa23994911cd9121bd482e8a7918322a22fdc8a98e5924154776422865923b948868438dd8a43f20fc130905aa43b2f5c5f4521b80e242926cfcd7b1aee364c6cf52199672478c59d521784c248560b382329dd3097477452139ab22162908c3951e0d483e3de87c310b542de85b8846a41b1f44732520ba2ae30ac9058c3918923162704ce091bb5482e8938f8d1bea44a473e8f131cd548262068858a40f196c6ee520584ba20fa901c2c905863862900c84b219e231c78351ff8b8217146ec51fd95662b2285bd0b7120247ee42385110fae3a3a85bc8470a221f5c85b51f98a763fb28fbc84b017e0e5486751f58466227c11c51f39b8236ec87251f1889a10ca8f7c5c70bbe3fbc42051db8cfa476a7cec4b11f3947b681c91eb1c0e1df28f5c845099204f481c51e9907e032412e905aa3cf1bac374885aa3cb02e405e8dd6a3c739241448848a3c310fc01b82d8a3bf421444b9082a3a337648e88e1ca3bb16848724df98faa37e28edc5c30ced4766420908f112242428ebc16d02de38da8eac8430fb239928e9c845042e04c48d851d18bb217546ec51cf8d421aa486c51cd875602d41c751cb84b608fa8e4c3c7078a375a8e3c11d027242ca7aec32b01723d728e2c11d029e42ca8e1c5db0fae1eb28e0c2db11760b7a8dfc8450432022c84251bd8b2e37728c8c0bf232146ee26184cb20cd46e612280bf038a08fa8dbc78f0f2237726fdcdfb107946d642081b1006a43ca8d9c87b215146c6422907f11023e928d7c5d10f821ee2822c3cb208946b62618819108946ae4268129088a0a1c7fe88d5213546a614c90bea34f049484451a5805e464a8d1c1ad03623aca8d0c1372165467e1ed83d91bad467642084450252466e846889d20a546660d681b11bb5465e03e90daa32b03241d5838ea3270a1c22282d8a323096c1248151047d3d7604880751eb9463e42080350362422a808c5d120214636420824d023a414a8c5c84f0ff61d1c82f5189859a0b3c6eb51878e9a1d3c6ec51858d6243628c1cbe917d63ca45e98bbd178546066198c46a2ff30cc6214e01984e300c700517d97c62fca8bdcbc117a945e65e08bd0a2ef2e845da51759fc62e328b9cb7717193f965bb8b929fcf3f9c7f2517195b62bba8b7cadb15e937fe88d8ac4a23b2abc5625125955e2b2a733ce67153d39de73b8a7a9cff298453d4e7b9cee29d2740ca6114e94076717901d174538be7f18e2f171d3f8e7f18e811cf639fc5a04fe39fc62de2740d1231d0244945835123a242448c5785121a23e448456e511fa236447c563511ba2364474558511b9cce446c5504e679cde399c5454e6f9cee39bc53b4e779cee37fc5314ebd99b633646ef80471d7a00a28b6d1150e693f4e18886e70dda0c2c7e950218c2e06fc8104f038baa1d146f185a50b223c0a799cde30e9e1904799516b8fb616ca8b4c8230d79459e417879ca2cb20bc3e5516384e209ba8b0c3b90629457e1dc80529df713341bf4e5b899a0a827cfc4cd0131397e26b810a9cdb39b472f4fdd9cda27cc7ee8f9f140d39de7368e771cb627d2796cf2d1df544ae796912aa24f449c895515d989e317a8adcc4d18bd45666278c5ca2af313462e5155985a30fa8a9cc2d187945465fd8e04a29f2f745f7514d97b62fba8a5cbdd17d945265ed8beca28f2eec5e6514597322eb28a1cb9b175945065cd8baea27f) (q (ReplayFast.packedGroup 6 0x388a9e3cf2910923d5c30e861920314f163e8846d10854f0e065883ea783094442082530d0e20f29dfc0cb107d4e36670938ca6ab35cc9aa53bd9aea1d747ba91e321b14eee42781d325e54ee612280bf02ce472a9dbc3a710954ed6194884aa32f21242569196a6333e7498c51a7a34e210294bc24d252d4ece42583a7056a4342932d265109d4b16962884ea3df176c8f751c7829e471a9d8c84f0ff61d043f54eb79aea3ada9d7c6e71f621bb488b530988424c229d6c3c5064e0a647e353ab83a6383433982329cff44b473f5043907e021c8214e919d2221129d4ce070b523e949d3c25d10894e9640b90629e7b20fc79e888920b94e8e06490cea743206c830539f9ab621629cec63320bd4e6e06090a4a733113422f938ea72f033c78353958ff6213a8edc68f0c76476a9c9c84f0de2205c932539197ee39629c7c247048221629c6d19f24dd4e269c4884ea7171d1c3fd9062a7131bc4400862d24f54e1e0678dd6a70b446416c5383817e037a9c0c8410a124ba29bfc591210d4df63a8884ea6f737246ee5379a53e0b82723c7510f9e391a913d227109d4dde30690e09d23097474853758d5e48946ee53739d6e37629b8c3cf07a2375a9b7c5071c394db641f825d01920ebc8214eb79ae235b43148eb6a6d703040628dd6a6d320fc82188711e794d9e8a89152a6cb2dcc5bd53639cde399c7a0924d14dd3c9641f904310e63c92687cd0f1a2607f278ccbe525bf4b7c5fa8f18a6c32a0c0dd8a84a6bf040441f535d86ae2f3a8efd1df1089346e68d8d2103f9345e68b8d1d03f94d6e6768ce5108a09747b152638c1a498a9acca0113fe040441f534d9a2e4d32838c80720e14d5e5ce830f173d4d567ca86a321b14d4e5cf830d173938065ce88c9173d45f68be8e00a6a33d6c622934f986230d29a6cd1d03f54d2e427905911a243aa9a4c5e10eaa1eb29a3c841212221bc844534581f615f441e5343907e09748214e458f9e39129a0c15902b6375a99fc7d11cc21eb299ecd4b1bb534660fc8d1903fd4cee4228abf20524a565648ade9fb33f6494a53399a3e43f27b0c2171ec14cde05f92aea66b210c304859d21bd43c642784c1039643c2778cef110893ae642285490c7e3ae2952c84d0ffa4a9280dcae520362afc56453338e823d0e8db87849c2f211c70b88bd1e854cc640b8f86a65f211412e821b0976024c841532d818a427a995c5130b8a4ca62848e1c9e6f495c91a8ddc9ef721142648f7a9f8731446298fc31e6d4c9e16e88b905b54c2620f8ddb0f2e4c2298cc801263140ee811903b1bb54c9696e8c38a64722e485653218a7a377298fd05b11064172832cec120c94c7631d881b0fe94c6e29c86a31bb14c66424839f00fa42b2988d31110994c5e0498360a62b024c41f4dfb80fe37ea989c63310021fd2988d0d711da41ca987c63b10321fd2986cde706ea376a985c03720a53b2e78e80931d954c266f38ddca60f212435187fb1e754c1635a90d8a10b211483f887d21094c0e08c90b31a5a07ea980c11d049a07e297ecff10d1e4bf442252ff8fb2391a97ec0931fbd4bee7f890e4a5f3049420983eca5ef2e1c5d38b7322e54bd64258395064a4802979c81920cd42868518d1721414bc65418a85037e070c6ed52ef87663f56049835aa3670c6413f91b31fa9423e8298d31211d4bb614182e0a5d7353c6ed52e9908216643e09074a5cf0a1484d52e59a3a345c0fb4fe3908204a4905c02f1fc3056c829521190963a3490850b1909201f485884ad1196436a88bcdeb1bb939e642488011c9149e642492792185397672e8a711086210452e924d1cf229e45465031a062445c7f0920aa2a3445c8a84e019fc2445c7004e57a062395a78cd1171e3144b672e912c9fcf48647f3528b9cba48649458fe3172539ce90c8e72a2433974945912115e939c690c8e70a27f486489f4e119cba3842971ce5d1cf139de9458e5d1ced44be72e912e9c5f397490c928b1c5d45d69458e5d243245d26ffce5d251637fa88fce5d2516447a80ed28b1cba486480e8bb49cf74a2c72e8e7aa24739749459122a5c34a2c72e912115dd399e72e928b1ccd39be72e928b1cdd39b672e928b1cd9446e72e928b22362b2a89ad131226944ce8989132a24f40c48934f2da0623cb2895d03122553fa68188fe89f1b40c47c651559fc245528a9cfe122a5396688b8e589c0b445c5fe8e04a5bf3f8461452dd9fc230aa96dc5610ac6376296cc5610ac6389296bc13b216543fe12e90fea5ab375c71b829906b54b4e8298cff21114b460b081651bad4b3e424828707260c5c86d52cd82da05bc6eb52c19e7e2b8a7e6c8411f9a142c30692c0a5970e9c76e52c99bba46dc3568782a58f1bdc37c8dd8a58b2064932c7fb24c94b0e95d8d491bb5437642090dd258323b47c9519d908200dc126919ca57f2e747e98b9ea57b2b541158ad6a5770dcc1bb8858a5731f443da50f7905a43da95bc2bb057e375a858c84900fa12b485852b5909e18ec40d9066a56718ec42252b19086211c3eb8d9f23f5401e4258395200d4abe12290f69e0b213c2618f04a55b05647f752ab908a20642d490e4a55320b48e15005a00a212a70fc849177e3ca470f52a7908a132409e9080a54b1d048db907ca54709740598238a5434a2c72e8e6f1e82399c8248a70a53f) (ReplayFast.packedGroup 6 0x1d4482754ed8c821d7ca1454eb91860b5aa74c841023e539e22290529a9f353c69a8ddaa9cb0ec470754e39a660802a70c44505ad51660949458a56712fc26492b3109d537e5c38e0117113d2e7a58c9d1042327a7a5cf4b108944cea6a8aa52265406e567901aa9bb213c416875120d1536e11582271bb5536625f882127d944de0e89136a9af177c0ab88429b07361c6c193eb088a0b72a6aca9903a62a6a960c84515822b3496054d3909602fc1cc8f06a9a3213c0e89136a937213ca4d90e8a13b427444a9098a99f3d8481a549d89865272a66d04d107d4c9e01a8301264d532e9928c48a993531416c5073909a1e3c83954c7a2e23f9aa62d11900762102a61c03b219953066978d35236152fe8bc917ca62321343c79310a97b0d8c4408364a9770a5483654b9a94a412442092f126b24d8aa5bcad504422b5aa5acaab1e7e2acc94a54b384ba03248fa54b1825252ba918c3c9093648c2a57c24d253142c61cf90b0a95b212c1d780b51db152ae05a90d09f1f3e3c76e54a9898640e290ac0c92429529e7b08fa4a92f525ca52c9c11386032c41f5453956a2b24a29544581265112a51d3c9172948c6426843b2461528605a90cea93f375c048835aa93b0f241949236a937235c7cd54998c5e18c46ec549793de39b298dc84924f24c6c7b654958a723762a49cff10cda3c3aa48d3c10cd24f3aa47c783120a1e126d6c25d108a151c38c8e291b5a3db2a46c16302d63a9a70dc24303a2386a682ccfd1a0a0b7267dccfb19ea0b72858c849050e42c2a45c84d050a3fec44a909ca7bf0e449ef4fe1908200b47f0511786ea1c9488b4fd589923f52977c29b09924bba7d8cb9d1f622e7a67cce8315be2bca9d7cb9d275e2e7a681cd0319f24172a44c3191bad521e0e893cea90b34947ef548386b6232c1ae4eb584863ad287dceb321f60d840448ddaa90349746ee547f8eba1acca3c547d8b521e22a3dc25d038a08ea973c84104862134094911325a6422468c8d331ee64b9c6ed510982764422741d12f1d053f9e8978fe69d0b44bc742513da25e44f2715d12f1c5538be8978e2ea2eb44bc8ba501da25e4072a3cc81927d951de7bd81d51089445e88b8ddaa8eb0e7c42454738ea21f3c3db5045a08a10e421954719eb63162a37c25b046551b60638045213d51ae064883ea8d320fc686c0932685342e6858d0d06b534561b28d1506b5519e71b8dd7231246a2a32c2432395518e42788010de241aa7eccb971fb1487e41f8049243d51860948243245601dc0fc545f909a049c20990949e2b2b8c80d90291e294bee11b8f2b25f551769258f571bce3dcaa2dc49b097e0ca40e88492a8b312b40fc5377908614449bb4dbd908a36f4474923ca8af2a0c3128a84a8ab2e743768b9ea8a73cfc56f54518efa24343bf544f87ee31028bfcc5518ae3d6c618917ea89b314462987992611512e288860d21d94c869908848a89337b46ee4d2d908a09748418d2d1fbd4c869908ea4a88f3fc486f8dc924c54f96424871527c9511612e8fdea0f7182483d54439ada35c42e0858f0b46461aa20cd1d21053cc63a78f30a87f021c9ad543d8436085442c543b810e3c92a1cc445109950de2ef85c7279e090c42051118a8a4442a1ac6350c6e3762a19cff1047142de2c986590c12429a6cfcd9f216d50c62d39086a4fb18b493e542fa78a10943da542d8ea21eb2a15c469108d50a69f39066a84f3e7424c9068a84b111c224884d0f822102a11d1b1042e3ebaa10c09307560d6a883c57b220d44be58093c115fd45568aa912f283e29e2897d12f1521507e5418a8514e22294537522197664f9c5d8530998a24c2462953c5a78a1f3c4235187a30e4882a0ec791109246dc29e8ea4a837090c064815d20ad50666cd8ddca82f3e743fd90aca82b229c0fb54138e8e2132a08c7512775503e41e82452141503642787411cd13b36766884ea81714e47f65409819220fa687cddb1ec201ec68dcd171a36343c87754078f6e23d43d6540582ce08faa01c83f0756389aa00ce1926e242ca9ffc84b062e0e9c9ed53fd94ba39fc4208a8d151e49345378e80a7f7097441f4f2b9e5608da9fcce4b21794fde42583af245e3c829edc84b056a4f6a9fac243245608d28f8c43723e1477642288190c5a477490390e4a7e7210c7308f52a39707148e553f197ca2f9c8138bcf22f14fbe3eb8ee69ed309147b882349b8f210c3e88edea60f2104304859520ed370e6e18849260e1fec6e393211ed13d3e7a7883ea7db16a43e8877ca7d700ec70e53e980fa07e29f3c32d10954f963529278a7c73dd499553e19b66432a9efc39710b14f7612280bf04694f6e1c990d2a6ab4b1c9aa4e3d907e032471e53d9817e3faa9ebc3d507ae4e1a9eac0c924e54f4e56a822715ad4f4642490a910f642aa9e7c235111208ea6d5c7fb1cd144de427849b269544ee89d913715aa2b5c5668ac111662afa864d0c91b5643329e6ccdd19c638dc14a83a706b539a6427905f11f6418a739c12122094b7642583272595409641f8e3707563e5c8124cff909a4264844905319fe3dca8a8d15125b9381670292dca2a738148a94e839d0639ca708ce11152145568978a92a5bb4b748aa5219a5ba30ea738ce71243239a45c253cb9ce22e029e4ce7116fd39665fc8e58a70f03349c34e23a232)))) (q (q (ReplayFast.packedGroup 6 0x52a642290392952132c7c354d18c2e187c6ee54db95aa536c56b536f8a1e38549b78dd89fd346dc3c38f350d5a16846ee512b97ae54f45f48bc3225553269ef94c89e1b04748594d639ac6212a921c3ab248547c641f81d323e23c344228047115a390a6b1cd63084a10ac7f494c129a210b4a61883f1c7e351269cc13521254c563d287a920bd35160e981c5235a2112a60c1292a653c3621681d323e2211496e922ca3e310b496591f0a9a3530ca68842f048608d2a96d26d2a453a7e18b8e8a9b0738dc76e5507a1f25314a838eaaa5974f9c9654f798c5a47c640c9226a987032441f51ad9032489aa8ec3931b95358e42581d10652534470d8fe91ac61d442158425085a10bc9e2812929fa547491b88d9235a1e143c38e071c5a42cc85f9386aa2b00aca8a4d638856516aa90cd8f2195546ea8d8dd89ed71b9c6ee50f3805e427c17182dca77f3ca45de4d8793fe4d646828ddaa48337d47899240a73f36748fd517f988231148bf4fe9885644dc427512b97a64e445f2932525be312461a8c59188a44ac62a8df51fd24904894d1291e25354616c82dd1aa24e7aa68c425085653440949533085a361c9df883f1c7e4b6441690f320be47468e8884aa1e719d46c355339f3a1fec85a4d878486361c33d94d10c6620b4094842f109654cc37c86f71c2a43cc7b580c9107d548e42583ab1f09361ea68882d0252212c6c382432a4610942178d5d089e4224421867d2a41548ea918d63045e443c41f4d639b0e5344a9186f10dee1be448493e7105a04a4212842d085e358c254849b0946530c33e908920a64b4c8f894ef108a3de426594dc9ef3210c0178e150856109421693c51ef2359c22f84571ad23b74869884705a6360c6f18e9f0b4a54b47168f0d0ed64264a608d451f5d3de6422884b20fe3de469b93152105530e70a884b105a10bc7b580c9107d358e425842b084a10b421783ed1bee40bc0ff8d1903f2358c6fd94c30cfa42249698d391a9e376c83f8d451ace35941b254c3884a10b421795212986210c6a68d5a9c9b3d3c72650f3845e443c41f552da17e342c6eb51f188c240d483f4d5b9bb6466401a81889b0f5344a9186f70df23854215842d085e19046c38d5b23e2113c4238d831085361ea68863b108a548c37b8ef50c82074c37886f91c2a212c9f3812908561094216842f1b0e4f0433e866520a64224969952d0952128c879842b084a10b49e28f751b16211c7fa845f21da070483f50f3a7d63d3c8798845109610ac212842d278a3fd422f83a72a6a41fc4408d371a764172879c8470a2620fc421951108c240d49ef4d87a9a218ec42295230dee3bd432081d30df2385442593e7105a04a46c390f3094610b442591e1084a142487c9527108e3dd470e932b107e3d3c42183ab0126099ca8884612a164172879c243094612a4422884b084a10b42179053211200eca9388471eea4fac289883f1086099c230818b1ef246c26c3c243084a10ac1f6842d23c221146fb81ff03f2358c6808dfb1ef249b4a6190cd1a9a361c879552d87da37dc0ff8d631ef2359c6b2952ca9ab5354a5c54a5a9aa52949b14f4b9e964572950d4d5294a4a82818cf4b206148869109176a25f5354a52912f25154486a5294d52241451e91091469e37488478d4e77a94a39da8bad4a529aa45d26ffd4a529aa37fa88fd4a529aa447a73dd4a51cf5448ea5294d522454b86a5294d525c1399ea5294d51ccd39bea528e6e9cdb52947364f41a9aa3d0288dd4d5294a446a89ad4d5226944c6a6a9131154e2af26facf4b1be93c4e7a58f12aa7b48845db553ba9aa2a92a9cd4d5154554de9108bb8a0ff212c9ef88590746434aa85c10527bd549e42591e108be549c1d38dfb2a16434aa95d0992a5633faa9ac84508be3de4a9a82e127be34dc0e0907f1c0e437aa9ad29f05f634dc0de8faeaa47212ca6881292a4654ce416842b084a1d44a9795319f3a126c82f552fa16a4ec43fd8329261e3be4422552d84323d846a78d4d1a8a0b741ae8365005e080c8598e369a030b846808d4d1ec13de610a93df1a023de2a91d52329a154ae1fa91beaa5353142f69052a1e71094216842f278a35a46b294c11f5e1d4468080351a0e1ee493690f30bda4332a91c63b2a46211281ac24b035e4222a93c4a90946549c25184a905fa40d494f552785c20e449ef9035a87a092c81a552588ae3dcc9ef8d00aa47506c41f55218bb619dc41f868f28362112a8fc82d0c82190c7ba8e150f71543ea8782e09b073dd46c154c385c249b48f094c305b95476094849b07d9546e7a385a70ef9534621594d0aa33207c39f95178d6e1e1aa8ac03d213d439e42790e7115e4162a89c38105b15446783888b21a5543e93694c2aa1b0ebc0648edcaa1749b48665379a7be4de2903c659240d54260178ebcaa0f49b416c5505903e4fb2a81c02f018e3af2a80c02f28da20faa7fc02f28d953f6094849b216953ee12c80fd2085407609790b29ac3413476e51d187563c5a6c1cdd925b6144c6c191d0a427426490990b51ac242628f0c39923c138bea6a9221294a38bc8bb94df20394a1e7a5912b250d53e679f8abea013402497e50659d82435c4879064a9ef2b84555911ca9eb1f042e887aea61750943e0930b108153ce3fd807d109153c68b78e82a9d3210401b94e8a9df) (q (ReplayFast.packedGroup 6 0x210493b867d27aa20fa8f8d277085e074ca48883e9c5309740648232a4ef551c3a892772a4e21047149547107e212c8f881d3085e03240e288452aaa3c3c98a932b1fe24f542e393c52a3a551c41f8e29109647c493b81d3085e0324a938841038a2114aaa8f0f262a171c9ea8ff11c72095c6b4842d1c7e22a40e883ab0856109422595250f3e548c7908f9321de4f647b650ef909a427420793deaa4b112c0e9842b084a10b48c5905f109a42747ce9533081e37dc0f181df10b2549404480ff06e643ba98ac42d019238fc0e2884503a21ea4a0851f1aa8e1d4493b9527108238a441f9547109647c498a932b085a032471f85c70856109421793c520ea555490b8f0f1fe20974a8e8e292a4e210493b85c7278a10bc212842b2a8e20fc42591f1085a032471f931520ea555490b8f0f1fe238e49e7824727ba0eaca64879f1e423e4c7b6884d213a3fd490454c9885e551c0649527108255547878d69048e09042168e3f0b8e10ac21293c51dce53243e087c3101e2054426909d2a62482420790b51be2388c6a8551d9db651e42d492ab0d5a437c8e7cda724c53db699587fb1eda37748e7951d288652526a6c3f71032499484e4e239d823bfc711507581922114049825d20ae3c3c41691af23762134841953103ce54ba98ad547085a032471f83ab2a4e21042e3842b084a10bc3d287a90f423b748e89429064e0cac98a918b2a66213484e8ec10242049c83a8dd722320b7484f8d4d19f6376c40c8089108a46ec9ad51f1aa8e1d44aa3842d107e38a442580c91c7e49dca93884123e24cac1d58425085e553429e8d630a7a03241d5809304ba4d0c8dc857d2a0d358e42288fb0c7655649e793dd1ac653246d987e31e4242f2aa6c42f107e551c714884b0192524c2168e3f24ee549c42091f12656171caa688fb0c7655647779217279e4f7471c94c90f3e3e4c92e554daa8e38a4425883f23e210b40648e3f2a9a10bca4992772a4e210499585c7278a211412e8f0f1dea4c3c3598e35256252029afd44510895326123824108ae112caa3842d019238fca938841085610949e28ee70f82213484e945b081e418ca6495252a6643e4044935f2576079c0f790eea3e310bc9e287a50f421b24365951f1dde2114933c0c924cd38a641f9527108249dc2e3954708561094216842f278a211c231928108be0ecc3a88e2903a607440e2884510323e9c3cf884b019238fc8f892dd1dba4b14a99922b109a427476081271fa538a64238e29108e55344254e299096551c93b883f2a4e2104212842d085e0324714853d26da55547878d631fe209746d2928e9c530324aa3842f085610b421292810ea2118ca9388410b8e4f147149555103216a4a238f0e9c5310b421784252a4e4db4420554d885e10b4212883f24ee551ca9388410192553429e936d11f618ec7878d631b6238a2aa6c463085e10ac21684252502549c42093c50b8e0324a498e352a8e1d449b688fb0b52488c9bd4e299b4a38a29b6c0c9108a4cbc049825d20ae4db48dc9399020e354c9c290f8a4cf09747874d058fee489a92ecddd0d524972aacd47f1ddd479e5ce91e7173d4c3e93b842b084a10b42278461034a068c987955921395476a8e90ccaaa71aac92e551daa3a4e128e6c3290732473293bd5471086212c3a89277107e554c40c81c5108949de212842b10864c3c84e884d085a10bc93b8461089e551c3a893c5107e485c41682611a0a413c1949267201a55348ca4d0587562114aac80930342416c82e80c71a0a530aaabc21b042a555aaacc8452362086caac54a99fd60e6406982d8a61f551c216930f107e032471f530faa8e1fec3a8883f0756485c416930f108a52a404981a123d1556642291b1042a555e9ef8d00aaab20b48ed555383a64f5441681d11f4d55469ee884aaa9f18f4843c5a3210d4c1e42085c70f824c1a84ed09d1099553612093deaa974454a855549819247429f1cd6b27c5485e06492169d330ca474c55479096213c216883f019247427b6c53d1eda36cc2bb8f452709502e31c940aa2c3167ca47c799291d3f4e6ac8843108241d47109385223218241c8838105ba427c6a682e319f6211c2388fd308ee45841894db990821e442ca948f1b723882aa2c68d0d2a483a6b1c5772a0e4e1412280d5046945de0648ee89f272104306850b1f25549ea93884a9fd323c47f4553594de54d44215527885a549c8bb8d631c7e20fa6cacd951d555506216882d23a2462a6b1d52722ee358c4269541085e550caa28e1b258955163fd8747105a4c3aaa1c1d30c76090c11a4ff5874a0e4476c4d419a823fd2aa0c845283620faa9fcf971ec5494e5c4884716e640b4929528ba4da3c1a8bbc84f065245daa82c6b72a09502e2a4940aa2ef549c21693631db94576130900ca6c70eac41f55359cf654d2a5ccea30a7a3db2a85d26d1db146163519184aa4f032441f512b9fce4524895936722ad42ce7038ec121654786067922aa4833cb481f92409a772f7c1ba8be0aa6b3d0493f94a4a5272e244238b7d17224a4a7f4cd7b1afe3fa2895cb8716fa3f645c8953725ee2f1c895530d97be2f84925930d1ead3fd66a5835c9ab721343529072a1b31a8c35990d89a9f4f949904d458996130c7c354c3908a099c8e98e07026e38dc82690bf1c5a0a343be84cb1f5d) (ReplayFast.packedGroup 6 0x20fa88bc72b222d3b6e18b90d29abb2e94a9e8bc29aaf355c6ae9088a5274a4ca9e4d8b909621046c5815b02b238dc41f83ab019240126c5cd8b1096495476d4d8b909621046c5815b02b238dc71e4d8b908621142d493c51b16213c3a888190f0a37246458a5d25c64554899953b13ae525c9fe9539157244ec5758e2b157e2b3478a8af71d0a39c4537884104862fc4425883d1882318476d81d3039a4b14835884d18623e74400812915562acc41f89ef019208dc94592fb1fe2370480b8fdb1e3a369ca9a8ddd267648fc9128af325c20eac76e8e831fce38dc9e58b7d1fb22e5ca9b9141228e40c4a3f85111cc240dc29c8da11b2e366c7c15031907e2f3c4239293008e54f479e903125ca4c2276dc84104864f3c41f4d8b90960ca441f83ab019240126e2c845109e1d4442194791b8a20642d48d8b1f4e439480b87a71b4e5566911937a9b173bbc31f8d8b27e5394e420824302a24d1a9ddc18d27754776423828f05f63b1a9ddc84710ea06c40c581ad2776084c0458e8923ba376a84fd4db1bda3cda6a8ca83150a4bc46f494d0a2034f3c11d93471a6e440288ccab52675458e8b18478a9ef21041218fe2a417482c420533b957e4cec56494f6a29f2f3c5e4914e9f5b0d941b0828f1f594e165798e829e733d0455a8ac8a14b01cc85252eb86ca34549755533806a0c0416e5287812634b28a7cbd7229e460c9b3939122ae4c946248c591f1a4a1a9ddc84704323d8474491dd851e3b1a939d4672135370e049904a9dab3464a3350bf852a42fa859c24b049e4de615a93789d77494ca9e535585c221bc16f51ada6e248da6c4c84d093604a422293712169448e8918fe6a6f749249bd552d8eae1cfc426844529f93536061808f20b53cc63b18f3aa25734f47c454a9a56e53fa8aec24303a24572a33c41f0842376a938c0c924e1521e121948699ff2104426812919fd361e421868f1c713bb6776884aa5fb3fc434792fd108a229c0499080a35f20b43a391aea897512c42153bf9b9e3cea9f8cbc517a64fc49df8be4a4fb200493e544f86520e6405f838ea63f024c98f52218166091482b5175a2ea40b491054fda9fa2132989c751105a205c98950eb896a125c87553eda2e648829bac81f10864dd49f6545d87320b62aa0c6a50ef150f6427905f2762406ea60884ca73b213c400939c9b0b551c41e93d91095549e20e8786aa8f551c9e19527109e10b48e8883ea74f074c31693a704653b5e6cd90caaa4f551c9e1952714b64b8c8aa953b226621042158425085a10bc9e28ed708b2116c2258457108e2e1c4218a6f2092171c53c8a8d2a722ae489d8d8525b220b44258bf1107e27bc5b98e3f1cda3fd47408f41156a406c89e913f287a18ecaa0868f266a2134618909d28ba3bf420984112a62513c20792bf1b0e42d49c7914520ae519c55f9209159208fc0e881e503be322c95a8aab15aa2f3c88e8adf29523a7c8b78af913ae2ef47418e8522463c6c9e5912aa87b549c4208d851dae1164423845b1086171caa392d9085a212c41f93c31fea158422b844b085610942178845105a4f1433a81c520ae091c9c7943d0972421470383f5213a46bc7988f749b0b10b441f8425085636140e881c5108a074c76b9547278638fc6a65467909a12a46fb4d85885e551c9e18f0f1dae10ac21282352782091c6c2883f28ce549c42087c1085a54b43fd845b1086171c7e687472a8e4f0c71f8ff108b2211c71c842b085e212c8e883ab1cd23b743d4832b1b1246b431e93551ddd519e426909d241210b4aa393c31fea212a6c2d547278610bc787884504ba20fa6c4c45b1086377c6c48d8528ce3aec8598ed4a6ab4b1c9aa884b1d3e370aa02cf7521b13b5e3a8954727863b5ca0281d303a2071442288191f4e20b4939883ea80b3b5c230844f0ea2551c9e1842d107e49cc130882d109650147fa938f265e47448274ed78ea2551c9e19527108210ac212842d085e4f1442185c71dae20fc71f91dd03a607440e288a9108a16a440c93bb258a1e146e4882d0f3e427478792fb1f261e647f88ddd1b4e3bca8eec42f084a10acaa3842d107e4f0c71f875123ba20b433a91d1209e3e9c82f8845099654cc12e90570126079c84151dd885a10bc212842b2a4e551c41f93c5278638fca9688410ea2210c2e38ed7046608d47f88d6904ae097412382451c6a2114a3c920d0b52488c40c8f4f1b121e146e48ddd23ba3ce49c2911905ba354484f8e532ab23b6a729cddd1bd23d3c41f88471ca63a2428c842322d242746d68fcf1fae0cfc1a093031bad36b66ee8e2d04ba211440c8dad1b86395276dcedb1b4e4aaa76bc84327864f044758ed7046e08d44228ff103a616a491188191c6a3bcc9558dc92475551eaa3842d2a5a20fa945d28b119e542aa92d1d31f5d55560438ddaaa8f551c425527783a247c60e293bb1089551eaa3842d23e249dc71f883ea4ef032441f51f1aa8e1d448f89527108249dc33e9547085e4f14aaa88430b8e54940e288452822211c41f80c91e1e3fc498a932b2a3a54940e2954723e221140e8842b084a3532a08d527108219f40e2884503a2210c2e393c108561094216842f278a4a042d48819282220fc6e492270f3e0324a998f0f25f63b047f88e21239e4a3aa92d527108249dc33e93c1085e4f3c41f5555aa4e))) (q (q (ReplayFast.packedGroup 6 0xca406680cf233e47148f854fd90862104a1593c525f653f46ab85db231a44cc42593631e2e032441f549f908244cc14d824310820e9ca4f8d151a153a5601b945c9a1700bc16e908f1d1150ae6ab92fb10824f14a128445109a50ac9e288411a16535c97d9413284a1ed43ab8e94a857213c8c594130e8e190c32085db0f6e3dd4a1588429d2b07440ad81591d29342e4208445109a50946ab93c51a1607449e28d571082440436486cb2266212c19492fb235244cc3648841284a4f143ab87b50bb638544218de1233e53fc41f51a9a352458a685c73f1b15458ea128445109a458c6858843238e54028b1ce151f2a1ed2a80cde12a02375a685c5db1a15440697d8d57278a211c23488411086176c685533d9a0e4cf2909ca8d2a7146363d8890f0f59355e6ab918ca827509422294130f69355e420884b038a52cc41f4d37865207141218f2b019a033c8cf92d723e146368c6884125f621144258d3725f621049e283291aae07441218d0b29ae4f3c41f4d57a9fa1cfc88294d702b21eb48998d5723e2474441f4d379b562134094844529ee4eb49c690991c9e0fcc69b8159268238dc90983ab107d484e1ad808f107d34de420884d088a04a484c83f507e642d42548f5129ee4eb49158e4f048608ec96993471e1a35a49758d370746484a6abc3d9270e474441f510586520744422884104864f1411d82351ad20334067919f220a07444208243047635a423482e9290d44168f8811d220a355c880916308e547c60669387256e46a27cfc9d7107a29744208f41294a48a47ed549f9c6e527a937c4c925ae49ba976c2fb25d93c369d68e3724563c329c6c75707de39a47ce909a9c9f0fe41f8909c9b57213c3a38daa9a17509422287b50e7e2132a7ec84d078653f28a7c331229d521e0e884bf053621041218329056a08eca43835b1a2a08d41028d0b019e393c9c68f9f023a09b488052d7823a4b5a8c6d2fb108e4edc42093c507fe0fdc203918d109e1d448f894d702b605643d687b52266509484e8f8710322114937884aa3e34634427875123e24bec203840925ce213c3a888411cd249f47ce87fb28714b9e4229445107d49be14d8e3724de527aa1cd43925cd463e8108a84a31b4bec2038847276e0a6c42093c52a5a4634a6b815b02b21eb4749913306b64e34047883ea31b074497d840907fe211c42082431e1a212c19482b524de4e1c11a538d9d264e346eb52fba78a4bec8c6884f0ea2463c789882d2002213442091c3006e11148999404a9532e94a9e4f13a5f6212c05f884107323bb415f82bb27ea4d041958f12a073099c721518f908e4bec42580bf250b0ad4942518d90960ca478951c3a78a362ca128841006e470c3d6884329ae46327b2d133284a5016a2e884aa31b46748c6884d280a378442592b728b935167408f40a1e70ae48795015a02a212a899c2c1109543fe05990fea29f023c1ad4d8b8f6623e43db52fba5f6362c5f8884b292e21048a7884f105a1d448278845226604a42228d451eca20fc1338093231e06548ee9038a31f4eec42084450252212c8c794a9108a024c42583ab28424014a1180c703a63e24a988d3d2a5d47764539080a77721140e38137207152a619594a91c6d42cea338c529ecb213c4168751209e21149ce8841278a35942658f6520c6211c7ce8455056a42ccaab909a9a8b213c4168751209e21149e293b1200235140e9884708d64eea899c84f105a4f144269001108e44cc1d38875056a477295cc3ab209a40128a7d2fb1082054442592fb1082457441f54b59e822ad27b2c84120022134222884f0ea2413c42284cb2376418c32186411f3a1fe47ba909b25521eb43db8e150d661e1c3be87990f2a43048b2c7c922ca16c2800c84f0ea24ec43218641280a40029ddc847074e21d415a91dd108a210422295331ec2477c9dd808b03363d946ed53bb908204a42229035108e0e9c43a82b523ba2114a998f6108aa4eec8ef93470116093c6ed93790262106c84950b38976132c8dd906303a63e7485981fea26729749719155226654ec9fe9539157244ec4278751209e4b0489e8ac1108a4e74a5a8af91d0a39c4423902d171245145b993c9172a2ea4a9b91471e7e2aac6458841249a3184426914f27623514a9e81d32572494c5388e831d024cec8b75423a3be3e5c7b052b9834a068c0cf85db2572508ca1291b4a80b1784a028e14a5f7362c42093c51086176c97d8fd9109e20b43a887b50f5a413c9ce94251cb61b243658ef5276246ec82f943d109a3e74094909b1ab2210442582c1284a090c0e291132aae34046b38d691ca20cac1938381206139460e2884b05823b74728883e9cb7212c1608841108e0e9c41f8243038a032482a900525ba396a818d341047d396e19593409ca34f1404994210186031c7cb8e2d05ce34f46eb8e511a4a396c7ef84751ad211ba789cf1310953f664258fd9075620fa7ecc84b06524014064883ea2270714889533b9e8244727d6c3171d663eb297dd3c525f6362a6e0c3ab107d445e5ef8be12496445a8a7cc41109a30bc7ad914ea5f7212c6e283291e2720fca16c3ab019240126e2c843108a1a3c2ed884f1b8a20b4a1654efa9de213a79ac5a10f323cd281fd03f1e25362e4258d8b10820544938883e9c7b130c8d64d8b9082212c6c581c52966) (ReplayFast.packedGroup 6 0x342e685884a9c7b072c71e5435a86a213a95cd2b910953a0e741884aa88b511442550f3a1e6213aa50d4a1109535366a6883ea74f18cc9d34e9f9d3e212a7facff5109543663a190d89ef33de442751858dde4612875d0eb109d4f8e6b693e2a9db53b44275529889254a2a4ec1cb2939516e1e1945aa77b35cc9de51b3a36621229dcc1c5277152b6a56884aa9fb53f44255511aa22212aa48c1d329214196832884ca46348c442651078e5a441aa17d425285d345668a9118a7e34fc470f550982b654228b8d1711fcd54b603a81f89eff01d47bf5249903e4922685cd0b27ed38c602081031c61416624d9058a577210495d87512a5a213a95dd2bb1aae21049e2915d109e205c41690f31f0e3e9c95a884d0c8619042228dd3108245746ab884f102e4aec4168f87109a11149c6812920c63e7484d8d5929824ad44228fa70c86074c9e2846b206a04a42228845226654cc425955703fe092c12793791abe106420d8fa323bd40d642587ad056a555c81a824f03fd374e42386b71dd63dd43c38dbb1b164aa46e94fa39f46376aa7fc2bf29fd3dde03b8f76a3f315248fc525b806a496a6e9d0c11ba64592852c083214941c63979070a8cb0544a32550f82a6053c6eb52e1a5c23f9aa93c8450986420aa56c2b5073252b2a7fc15329fd40d64208129088a535c70a90350d6a549c9bc50b3a16631428aed4c1107e212c420815122b9530695d8841278a210c2ed94c12a1e213c41687511ffe212aa87d4c110960e6441f902f90960ca4a5054c1a576210c2ed8d5710824f14a60884f102e20b43a8931328263e1c7d390630f5a213432086431f3a44cc0948f752136211c33a812903a620f43348243205e07e468c8e891bf6543c16e545395be53c2a7dd4fb107d345668a94529a170234815519f9b3243e2a60c84b29fa20fa741c3211c7544868908e82a93f076412e900ca4df032482b537189364dc482c52bba57621040a8884b24e220fa9bacbc519fe45ea7ffcfff28263a52924d24926e9540e0e294b2aa571c648624fbd9e824492a22c2b51f1545c66ff8f3f22e143ce41287f920c550d6a1a9462a577212c95d8d57108621049e290f3038a52cc41f50f3908221142d48eeb108e0ad441f80c9285a4b7419593412a124fd2920cf8d1cae4902829ce8905bd4aee427884b29fa20fa798c7611e6142d639f884c9cbb3974a9c53fda7fa54e2a9ecba72a7953f6194942caa634d0482a54e9908209240ac94e89a2b3f4456f4f0d90960c5c1c990d099ff4ffc5de5285a50a212a975d2b724d5393e500810313fd542606295089ea3098411f538d909e20b49ce5203874e480c78b53cd90023de281cd039107d3f468148ac0a9ab53547f34f2798a2314c7938421083e3f42848d1d921223b047b351f19fb645d298fd31f107d521e9a08234a37b46f47db54ab875652aaa4dc84f03b2526a964cd811af635fc96454a1875652827b2c7b51eca46326b4d2191891513e1d382b5289d50b6a16884aa20b1b9c1858fe71aa2535699d91709f3f275c52e8f9f1e8237b4a6a4f6b96e6211c5c4902d27d951565ce8b9f28aa3daa6cacd952199520e7169482a5ef54f470092f69fc702fc7f74d37972252a275ac25d1d693c46915823ea5f7446479f8adea9cf210401b94e6a26f44dc4275093844e424a96bc841088a482a6abcd5725ae4bec425882d109e0ca425f8f1107b20f6c9c3884b200a0eac41f52d790824b5c0ad81592a2620faa3dcaf71d094b5e97d92d7109651ec420824325f634dc427883f075603249e790052a86073471b8fe3258a213296bd2d7108934de420824303a234dc11d91051ad2521aa3dc841107e51ec0ad81592a2551ee420824328f6210412191f1109e1114426884b0192550c962547ba8f62112a89c84b238b0eac0648e37200947c60e893cea5af21040e2884b04863cac1ff92d7019e38dc8f8542ba4aa3bb2a43c84708d20e9ca434d57a5f64f146ab942b238a212ca8993cd109a4eb441f83ab271a1eb4420883f0eae42741f98f51109a4eb472792eb0eae42741fa83f3109a0eac7278841048653dc67f8f0d1a294bae41f83ab268208b4118832b011e500c975538d9082213409485db29ae210c229889908ce46d481a938d23d6074ca98538d909a04a4727884f0c764e34a7e8f51213a42d46ed83f30952022495d835caa63210442681291c9e54c4a7e87571ea242d48298ddb03c246fa9e6d513238a355c9e2918b0ce64632a89c84b238a213ca158d5725f6210441f83ab2a26212c41f8841285647144278d5725f6462c6d581d32566190c32088451eea024c42393cd25de0cac879884507fa5112879d34121e5544e42693ad2a2621349d688410252393c8998e95107a213c31d938d2a623d4484e875f25b20fcc1fa8fbd07ea0fcc9d688412a664bac195952a9f7b211c7ba8de11f7a3c74a95835aaa272114a89884d275a44cc977832b26824bbc19593ad0756540c8e48f8924dd544e42386c90d963bd4a9887571c4a090c6f0934120a554aea7b93411e19414e4228841109a04a472790532a5600bc7c450f3874e44cc420926f25ae00bc8799513293d54c64268129109e417ca9894c107de426aa7ec84d1ff610443ab95312135471642591c510964beca7e889910820ca48cf9004a38b0eac41f519f83a2)) (q (ReplayFast.packedGroup 6 0x473e18091c09a8b16547105535aa6a3512763ce891d8d4c0e981884e9d8f211c763887520dd4186830884eaa3b4f0433e82389a1f21343a38d42a82b04a4256941528b138265f0924b1c114c9e12193271a1d4cae31987fd20d1352e6a593d0a32f21241439196a62b09fc86d52e990821a0c9745411a822212a941c3c1058e4a0aa08c2c72a1948ee12e922d0465495e3e7873f280d3c2678487b09e971f0401b8840a9eb1d1ca7a543da87a4ff2a53d4a7108949f693e884aaa03213c40c9500a69f322c90c9331269e3d2a696c84f0652526a6a1cf9d093e41a27c0c1c504863e02749cce319ba3a4c261835aaa1b543442551a1838a058409091a09c4f20fc06483ab0652211412e9421262e024c7138d431a5a376a6a2ca6f1086210452d90491a893cbe3aa87d11e5d40068009257298d34ae71686b706bd41763a0884ca8a31f64a284cf597ce4b7a889c217222533f667e8cf520b9341e6838d2aa7d309349f44e559e9e43526d0c1ad0262402a784c9110f5d42be68f8d1106c14c8e4249323215d50f6896884314e229e4a1e4fcf95664b045678f14a9e3381c2d48fde9ca318440da88429a2b38dc7ea4d399bb63d8469c511ba92e44b453c9213156a446c68a8f40a43f20fc1d780c9243d42064228131042e096c8405091908206c40189090a8db0c5ca504fd1a23e3f42970cac125c146266eb918928d949662a28feca5130e7494452f195062a1497888412092210c92c8e509a5f3c7482d4d359a6a34bc84052f3909e18ec97954f98c76419a984d309109544861b0911521a94bee19094289e83525c8968a7924263a047a092fb1556447c89094f929e14a0e21d9282a07340e4163884aa073212c81c8fcf1e12118c6d08439206136861e58da0a0733f3c1e4846302ce10e421954319d5a50c26b0c84b1d4e35827e7c84d1f9e212c41f80491e12494c42280c920714c4642686a5262137de2558df6a6073bd482f4f8385f63e0a7dbc84d0f821cfc7db4fcf909620fc194942c9b5b3c6c8a451698f8a41c2984d1e51e0d41de33c859920ed3ede42685950f223eda972c53f0c893c26784884a9f070a3c83751658e864592784cf09105a213a784c329107e0b1c1d780c91db941f642691b720fa356c7844da1907e01243ab83cd209a413c81c8844a9cb131ca725037909e18cc40090609a373d8468d8ddaaa3f1f3ca8f547f84ce21129d0c84f0c764e82818c167086539460da8dda9ecf21343e087471ecd4cc642786f126614e2e9c5884ea53f087c94f4d679e8e4c128b7c16b22dd340611482251bb5444e0988212a87b3f7494692129b37142c87c8d9b21b9396e6b0884a9a3701e468d5295a52a4e127eece7f24263f74a9c4f55909a049c7aa8d35212950ee41f80f728753f661808e169ac30ebc6b0516f82c6375a98ec747263940569f39014a0c34184489905ea4a7213c3a0904eaa5f2b7c74250b5a84a111485a8d8a9a7b35e42cb92c89fd31cfc7f4548f8b42523aa35d49728d5508e427863b10325372a02cba92a6d470ea6390291f2940067ca8dff2052531a789c1ad268d4eae064826127554226420843b211151ae73f9212a11321041219088a8731d4495551f3908621142d49223202e47cc87251c7a38e4f9ca16883ea557211440c88430b523bcc955922323e7369c8f950898252422281ad23525774af48c74d8587324ecaa04cff1281247d28e3d1c71b0a4aea8e3d1c7206a213a8e3d035108a471c4209439088a21343fd927b28d6212aa1cc3ff287240d44275439a06a21148e38841203649eca35884a9a6f211c5c4902d1a6d51aea35883f2a86056c0ac9512a4fb3a34a9952e79fe23c3aa80c63b20d542968528dd6a0371fec80d50cf875602d486751f38f0a37248f98ddca38f36146ab4f69a4563da2743c24324564f3a7cfc83f13de3e7a6facdf51d0d4c5e19493169fa353c47e89120a2c738b435b9420a62f0eac98b5549aa92212a72ccbe51cb13d460598f50a3534fc472c5257a4ae3f6a880d3cb17293ffea0d89ecaa5714f4a954f9f957e21145558a6f14ba275ca4b8e81107a3e7c4214fe794023d344ff4ef9893e0c6c77c4f9f9f3e44747f3531789864c5a9a5cf9d0ff64d2a8b2c6a326094b2631392070c8939ae2d48dc8aa2f205ca8b4e7d9cfa39aa7f4cfe9259144165b994a92a7a2e745cf910522e53e8e309861510b5357e7a790e0a18f14fc2a390c69fcf531c92b92bd1fce28044ff8fdb020637b4a6d51858e9246127a8c24902a23d426cfcd9f10854de67368e80aaaf2ea4a9d55338726544281ad4fd107d4fce42186c91eea1b549f954c1a2663bb297dcaab1566449497d4dd397b22fa2825d04d209543c61e1849b21e13e1e42284c1039643c40f690849f2b2aac88f94c729f24b826fcc81d1bf13d968c68f650d963e528aecd7d1aee4c82a05c56128153f9e52e8841298e4b8491a918fa31e2a0a9f9c5a327e5451e42583a71e2d39c67539004a6df158c6b5936ea803338c66f9400a407480c425546199c23364a3054439aea18f4a2153d9a7b2212a739c3c7039a39ca89ed13d1ce138ae7158e70a27f44f489f4e759c5644fa6facdf51ce939f66fa8e7caa6f54dc8a34e1faa6e2f22a9dd537178d3846708953aa2ab4554a9d4e8595f23a12a9cca8f2a71446641084cb1089) (ReplayFast.packedGroup 6 0x211c182906ea14b38dc852515fa2be05ca68fc83f01260ecc7928d1f21dd3e6e42783291f3538ee66f8cd91d1a38eaa28c5a928a145ce1e98492aa7b52a4a9e94df22e5513691a92bd2899465e424839f232d50e63e89438a8eb51d498a4d89909a33841408d889f7f1cfc7df4df38f1637ca770c84900ee3b82adfc2bd0865442691691091bad4ebea2588ef26ed4d1650089ff26b24d149d755bda2664342addc65f043a2112adccbdf0e462f82adbc84b058e3e2aadac8410f823882ad9c393109556c62028fdeab5f2e24423902d228956b67bf92b6ab5709a470755a982a249c2ad3c03101bd56961d583271db9568e4248fb5217a478c80d4ebf82a23afa682c80f1a0936ee3a38fc4ab27210c53790492b2548867e7947a9e2b4b0478a8acd24422afa6dfcdbf1b764382a43c243290d51be968946eab43112c22b8858ab3f1feca73884cab3b3e7424f9422a6473acc9918ddaaa6b54d488e559b908a022c6899082ab331d5c88c84831e4555ee88c957aab2f0cec19c81f8a28744cca1284271f4153466c08d7d29a206cc4215093835a048c8495141a282450ca6f8b949d270ecc04982951d253a06a4b8e809a7b19ec2a088091a7939c642594ff1ce156561949420ab2729e4909530990964adc1cc9308a50f4a1c42255918c8e19247a94d61909650441998d60a1474f9ca084f3b9e76392c851558d908e33b4677958cab1f057406495432836211277cc25504be2162867d0cf1095343641f83ab1a19522ea458f60a9f3213c41694f8a5030adc9404d21959a2b8a84fce4f213d42de2ce90b69a27344c6908360a97b52f45de51c7a38e41b2ac5c82d2b153dbe7b78ef8a97b0c5ca5e4f83874e3e0aac6c3a71d8d562e70a9568ab1320b433986430c8255a2ac3caab1e7e448aac2d1191f4d560e8db8788a0d318ec83450db9f3a53cc86d5581907e0324425557f908a130c9af547d8fa251f2abec7c11e1555ee40c935ea5ab44cc15b918c9ef73dec96a5579a232130c8344e999d32213aabbd049108153ae7a5942529d5546e42580c9107d50fea1f8844a0e3209c33f90709b6f21343a58db721ad55be416884ea63b20b498e54eba9d655ba993c21b20654bb61c992ed264d502ea05951aaaeb33bc67588410246466472955739ca606c44205571a84a1f048da501785f6405aab7d4251e960b62ab6c5990bf555ae1419354a0eb41d442755699eea5252969c12925a53eb61d38fac9d8f211c15a8ec6a9cf210409494e6a34f210422291a71081559e41f80c9109547662ed87d10f59469e8d391a31d6600d48ec5565908a3dec6d3528188724a02ab1d42508721ed28c9c39f006e464aab0c287201d557e21c95470865416637886f520b155761948e3caab7213c3a893a4a03b046c80e4e17a78a1f3c70b54c39c5a0a6ca3c5087a3fe421a80bc28305bd369e26492d4a16342c442450bf850242fa872d0e51b4e405a6c9c8431bba498c6c990e0a8db51b44255447819238fa863cf93073220f297ac6f125ea2122903d2071d46431c6ee4da59fe20984912536d8a8e1c643884f1f88721f4478f4fd38b8e52063a887d10f6938263e78f750f653c7e22294251e3e210283ac74720e9379e42187d72895368e6d18de71c113c3642583ab1e19488e12e931e9b7b3fc43478236a61f10fc9874ef1908a210c7788547103e16a46de92231bba46dc3578788a61f0adc940525d9c0e4d7a6d9c31b20bd541e1679514a0eb1ff483a51b9857a40c2788c2431e21358e1949428aa9b4f9c18b92c51091428e86192791bf6428a94ed29d1bb54d6e42187d11c693fbe9a08fee99f71f3ca8b54958ea21f3c3d651dda3ba3f7a711cd6f1ad64a463a887cf25214f760e993dca3ab3fc413091d4a9930bb4174905aa7bb121c83351858d924612871c7cf108d49ae42783c9226d533666e8cdb1e9e53349354da9a232207c7668844a83343e48649418a30f35d46b88ec10252461c4264da19b423aca91cc24d24714e7642792c727393b964278ee51f3152964228ced19ca07147d55535a92e54d294cc1c5048a4a62950d2a1294a2102877c29b21dd416682c884e9b6b36d46d490e2a42f212c71b92b8a2374fe48f182d89e833cfc91a88449ff3126c7fc884ea40b3d3c902905aa64f3e049934e119c222a0c8aa92e314ba296c4518a849c1b38340b84fd19fa23d026cdcd9b10813e1e7c3884e9ccf399c88d54319ada50c28c4d16f2311547e3a8951ea6e34dc44274d3d9b0234f29f9c6d327e54dbe6b7936e9b4336844214f839f06211a85ac43f216947e637991f8aa5754ac424515d9afe4572a09c43f28254c4e3789312a803336ca005075909e41a4485905e9e473c8c4274d2f9fe234ba8b4c68522d13dfe0e48f7ea1e343c4427540b8de6502a704ce0917bd3f767ee93fca34b0e4c8d2532380f64c8a9d2d3a5109d3d266b78d75109e205c7a44ce999d233949784f6d99de33ac97850ef89920d727c4c8451f12529aa91ce07032e4382693c5c71f7d33ce424828306d64f426e1cdc3107d4c067ce87fd29e64c02a5eceb32979526ea4d884c9a7f34fc6798d26a90b20fc04994029ffb21340948ffca39f00d48e752598a6a49627fec4451ff9466e8cd88409bef091c6fb5315a62a2122694cd2929094a3e0e991190fca43a2a7cd4f9109d))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3ca7a53058dde4c12aead4b52ba9576ea5a8fbc9b1f363caed4d919b22363483c52e1a5c253ba864d4c52191579615a95e3aace3b728f4c83f0756024c8f455e182ae0554a4a55dfa83e213aa9dd5ad2a7554ce42583172a65465615e8393232957763e79348abb73634750532b909e1d049954d578bda3c2a972c74526fd438e89982b521c61eb2919c84924664b929e2d3c5280e355aaecc75729ae10c43d65253a5c2494aaebd2e11f4d53564228ac11e7e5352aeacac92ba73cfc67c5441907e21140439440a63f20fc1d5931ea4df0c944254f259d660c5c1b34fff9e9e3ffaa20d4411e49490e921883e9b0f170c6c3559b9d024ceca638b87108e4fb49a28e2e9c4f21140ec883f1c4e09741d5959a9f8f2df47f24d53a9fa20fa77bc8191ded514640c9450a9130c74a4454a7a23a4cec9ac918eaaab2114aaa94a6ab7f10fcadf5455a8aa40b44235537a80a537ca9b52979bb63a2494b523ba92e564c52e529787324a5a8e5ca6f239554eeaab953b29bf537c5c84f7fa7222f9496f934ea5a7210412192d2a7b74f6c4254ea9907e011c721501385f6404a9edc2c727b63aa441f8f7f01924b7491d4ea99d5205b48eb8d53270e0a547e34d53a3ae0e9c1638edca7b70b1cac08eed1a5a4f6c42482c72b023aa421c883f1a1a354c93783a72b020b1c8eb8edca4df10cc41681c5293a49bca77932f2731574617d828505b9573eaa98dd89d530f2c1e69387074e0b1c7bf8e371db94f6e18b83a727b53dfe1d3883f0126011c8f44d2d909e130c6964ea7879210ca953c21929173dcca4551e18476478478751eb908a024c8f588a7254d54e613095389f8742cc07f8fc2a9eb3dd4a03541f905a53baa9cc32b064e4b440648329109e0c5c424804924e220b4a778e431089525ea4b92132a72507c74055cd8192098411955cb9eba4adaa1ec791236e3a8c29f943caa8337748db9540a52f00cc8e04fdd9f7a33e49c28f3f227141be423828f20dd3e0e42382b51f0550f6424880921853ffe0248f52a0ef41dc420548da082498a892d125258145be425916f291a030c76e4e759d024ceaad5c3b52b5539060248e40a0530ccc9669176a2732afc99d5097a12a22ec84b5221908a2b0479f8ac92a5d4a565b995572a764afc5c88f6d296e2deca5a92949cdb39b49099539283e4de28e5d1cb14f254e4ac98a5d26f151ae4208a5b209251aa97bce7f296a297482492f714b544d689a92209c5744c4892913b258238aa73bd1cb1ced54ee5d5953a9c3f2eac70f5537975654da8a0cba91c3d4f2e9e59140ab5b4f2c5cb53c9a79245027a8d3c9172d3a165708e84a70b2b849c24e119c222ada7e8ce11157145568aa8ab6a24b455455c5131a2aa44c2950d2a122494476950911c9cff4a8455a5497a92e39fa896d497225939b67368e7ea14b41348525323a646212294ed29d108d44269a09108a87350e442154cd857e53328c3cd6d230d399e7338fd09b37366c41e4f859f0a212a97fc75b25fd4c163a99304a62b074498a54a1908a024c74855a5ab4a212a71dce3b10954ebe9d788429a0b3414427532ba656213a86dc7fb21b542fe15990beaafb1d1cabe554d86525532911d223107d50c631e9430a6df35b49b755a7ab4e213a888c6f322213dde0618f769b1333746c45507818e541a9eec75727b945963779164a3f318ac8fc4f15817e212a9fed1e32abd54063a09500ab8f2dccae45221a2764882715d47b1c5548869108e2a9ff71d5c3a38ffa9f0b0af47c255c9ab92571c89f884b0732210452e92e322aa525c9fe8ab9107e3c540ad81591c6e5282ae3d5c914ba4b8c8aa95c727fa27bc73655c9909657248aa912d1cda27b47088a6f25c6296c7a892552b595726ae4913927b240a289cc845227239d489f8aeb1a422ae47ff943d13de39b27ffcfff109556b61cc80bf1dd9472e736912c9fff213c0e28245017e3ffc73689ed2396415cac992e314b6056c0ac95aca87b2114896943d2b263f7452d92972b96212a94bc83f02a24044426929703225732814c83f205239d457594f529fa213a8e5c84f01660914a4f91cb02ca3a9c7bf92b71d5153d6970882d016653bca7a5011905a1d1c80854f5905a212485895c529ea2132ae6d2230756212a814d5c72052212ca4b81c5225a3f74ac9919114b53ffe8968fdd2b26464452d55ad9d523a9cad655cba772564cae5912d14b63ffc7364d21908a2b0479f8d20ab97525c7ee51cb82c2472a809c2852025572642395c9056a212aae4c84b073256047765139958221148988f3f2271571e8988ab92275569e416875125e540a655f8845226244e489d902915562adaa3acf9d09363c8a67dc7412af1340e67e8d0321194b86a7e883ea23f447c9704f7786463dda6a0c2851a820b729bbc8430fb24dda97fc5a525fd4c163649304aa433634a9054679ee6519c67d4f338b4a3cca71ad35b1d45512e42187d9289638d46ee5301a9e64c04a3a8dd6a5c3470c97053e9a7d209340918ddb1d3a569a81ec7bd207936166c2884aa03f4d64727901f1fb557168998f0ca8db0e54a3655c3839648da679c849062e33ca74cc7570ea23a62707c4c51c1d50ee41f80b304ba50ea6f7c6811bdd570641f89ef296639b452d8fdca5ef49344214d379a6e4bdca54531583a6071493d8844a0df) (q (ReplayFast.packedGroup 6 0x3b82695c82d1f314b068a58f1926ce4bd2a63caab298e427c88f5035957e2b244228cf9206a3f7291dd12d24753f467e892c0ab631004ad84e0f875a383a7f9cff31f895376a6e884aa633318498c521b817e48ac6eb8e37243553761cc94dd017e3bb405f9255255d4ed68a182d69b47456c98c912718a2314c73e84211b4644a27d1cb7b2292460c6d955b998c23e32818c44f20614d969b291409c3f4d94a9b5189866646226fcc6911bf1368e6d191de9dc7099c0d8803f0f9e576477152b58eae0f0c95a51bda296374c8a991bca2b3449c8ac4e77a296374c6d9528d97a657dc6ae4e6d9cda4a3473b5319a2b64c6297acc3524324a84930912725e9537e8948e7c9e53456c9928efd1881477e78c8f8d186a4982a24cc3525414afe5b993c8a37b455c9c89127299645666fa8c5922b133ee90e8db3a6ce4e448ab94cb2633449c62c92f59cfa45667c69128a43348648ac5213a432312a992d32522b14a869928c4aa10f2f645f5514d97ae453289dcbd717d544c6898913aa24f322c8935129991644a2980cf9d0ff64c02a1ed43d10914a9e953884c9a27344c422507991f241e2975ccd925d5412e66e904aa95752ac4255561aac221229d1d3a3109549f693e884a9ae335c46ba9086a5030f0494053298ac64ca2ac6d58d108d361e6c38842a3bb477442255ab898e56aa84bd097109939fe73f92a0a86335c4a18536f8d964dba73fd4971cfd5376a6e9213109e434c41686331f32546c97a54dda426213c3a8882d21a6211c3198f491f321bfc40b94dd2626212470a94292a363a2c98c949506a636ca8dcc3c108b646e2ad9d21b1bad484e41f884b073240ba73bce77242555ae1c9956aa96f2e1c42389ef107e52dcacd50d39096434cad98849107e20b467d942cab6756cc425831723d7560474550d3909e53f441f4e57a23a514a81fc84b059a569296fd4c110914ca62e79328abff52a4aff8d369c83023c72051b9887246e29f8cc41179e4fc48bc92df186a31149308f8d1e5a39f481f8e5718aa45fc6288c5321a645f2a99d533109551fea3f91ea9ab721344048d5b236e46f28b8d34522e152de9f695bb296e4afaa2bce41107d4a7e94f8e88a49f493ca2b9448a3072f3c8c14d138116344c8ef5183a30645045eb5149979e45348a48bd71e522ef46c65141a282537c70f4fa99f5256e47d152e19402160c4ff51218bb61f5c8c6504b907e024c1d5904aa1a71e64210930cab6756cc42794fd107d578e124930aa9570e64a5553c7940227fc7278583222d3e8e7d193c6a8bb0aeca2e55ff907e27bcaff53a387564e8aad9d5b31096578c18b83a7056a0e4c86955e3905a56cc424884b19f60e9cac09004ac03478c9aa545d806e1114140945cab1b0a3cac654c186520cb48c555b3905a211c3a887cf2b66212ca6095b3105a580442387510f9e501c89995e2a98321241c99567298156ce42081512b6549be0e28f62ab67580442395b3109a49bc8904cfb86520cb481b526f90961b2c899882d0ffa18cc3a8883f075649bc41f809304ce20b43fe863319f61d4497093b5206e34ac9bf526f909249bc1c990d29a57381c8ee5121908e56cc4268751105a1f3c3fe86332c0233ecaf4883f012644849378d2b265621043e790b523694cae75980930ffa18cc67d94fd26564202ad9c83f2b663a3cab395c49a5734ac42355b3ac0256cc7118e8f108257a4319828726923e7442592cf201e07cc8d35349850e20fc0498267108e20b43e7934928e652543a891d9088a55e4937942329ba3abc408880b109637541d58eb122c60e4c1b090d51ba245b439b873922ce45ac92d8eb31bd634d486087830ece37343cd55b390963a3c24c8e232b664b3c0f995fa9c47580471191332bc5388e3a8882d1d1e58044208129108e212c22287cf23b24d2471195dd258e096c420883f01260eac98b91a3067a422c9e28cfd1b413a3eb008849224244ccaf1c82d109620fc1d593b5206e4f9caf153b590961d444168633100255e497093b51c4d4486b00882d108e2124aee93b50c661d44400957910964b8471354aba956212a695cd2b224136de3bd8db69d5f3abc747911529053ac618b8093075643f48d184c92842099c09e85db02ae3ac4805803f08ce114c1fd90fb21ea087c70184a708860a1c97c4db39f2256f2767c3a71d9d49be9378db2ac03211440c87510c6620b4b0094291096559c9b19004ac0353f441f55ffa68a448aafdc84102a257ea734c329065a39a2afecb7d172234da87dc317075643eaafdc849050e0c5c8d393d0a9835304a0355bb95ae56ec56a55f999de33b47d855f79aee35e4a2a55f59afe3604a2a55f399ca339c7d8537f8c661bdc37c92c71c2a4dfaaf8cb731b195406a80884ea0eb213c3199074a657213c40c932aa89351249784dbb905a36ea6f9c7cd0f7637caaf7d0a11d114e7622d83d32b7d54663e79518ab7f0554adf5463909e205ca3155dd909e1d4441695dd1c464e72a99c2bd2a6547a68728ddcabd73ef4ae9553daa7a2f0a83ac82d20e9579e0ec95e6abd357a4424884b1e9e57ac427882d25c247a442255d59582575442255ed856a56048a355eba9fa20faaf4c84b062e50b441f55e784b6546c11f50798bc23b9293ecce319c24adc93e50e3857a438a6ffcdff28a536365bd953aa9eb) (ReplayFast.packedGroup 6 0x20fa909cc372426452470294711eb64862a38d47124c14d4e9a9884b28a2367ca2a910b28a220f4933884b108e0af473480c925163be29bbc8430a2216a49bb8f170bbe4b9a6cfc84710860324a1691d71e1e3fc43eb87a90f56367a77cc7fb10820af4a238d4f10860324a1691d71e1e3fc42e38e38a8a3210c423910b24ce4d4c42588411cd251440648ef9285a475c7878ff11bce211c88592671096210441e8e69019250b48eb8f0f057a3fc48e8928b288e515442194430ff61f643a088190b524b1476f851326363bbc6da86b32b05379e3d58de69e2f210c3ec85a91dbd514615e9447019251441d588190d663c5c802926523ae18fc7568f0f23fe144c8ea4ef984ba4d5c77c4e6990960324422825d1efa4d5ca895353907e499c88587fb0e8e4d4c4258e69285949869309241185e4602857c7471eea1f049f74ef9907e03247be9468a6a7212c42293532a0620fa8c0cc3523023d6c62a5353a4ce211c421884126a61f5c3a38f2ca6af05bc0678f0ea6a7212c41f8845038a03247be8e2902de56828accefd108a07146308b7322b24fb49a993572bf257cc77c5469907e09740e284c9075651a479580931c6e42bc7cb8f61042604d48125159a2f6421c9c89159204e452c78c934ea2b32f3c8a4917926ce33d461a9158a69f4d9c9a755b1907e09740e294a101263cacad892a6a9f720fc1d58f2b1a1a42cca7d8fc29df33be47d5520b8252090c222920b1cad499e933883f241221340948243206a20fc42388430b8e4fd281ac4452416395a73dce7b2069395e42593ad1cae485a9fac84d1096540c42280c9275a50b419593411e1e4fd4a6691d4a413213493381290486212c9048c3113ae44b4555915524762bac89a8fcf28f64afca2a8bbd1e36211c421883f13de3a84acd8843108e1f5c4259503108a1d4440c8e6b155648ec5598abf159203246208bf118c244b48aa8fcf15d651ec5c385c7275e2dcc79b94fd285a528c67c9105064e0cac7d19341290e3c9c9fa92552a29566e222920b285a38dc1938e56a3bf4d9c9c894cb22b636cc8938c5118a639f4210879922524c348ef4e5782b23a1a933d267170e4824421884116e62aac4eb923b156641245758a6f14b63a047ee8b7b172251545de912d22aa3f3ca3d95f117e2212c6308c31109a44d495f8f1b221620fc4f78e5717864bd4acd8751108220fc42580c9109a499c0e2825d1c5208e412091a91032516c42185a9107e09740e2884b019221342e388470fae442c41e910f07564eb40498f2b248a3434879920519e23934732959121c2485c02886951a0a41ac3078eff0242397c7a68f9d1be24d3408452f59dfa45ec843939128b64bd481392c0a5eb2f3c8a4917926ce33d497a51a9907e09740e2884d01263caca5294a12b623dcc0f481e7212d499e41f92090ea2210c420904915d6296c5b98bf110963184618884d28aa2ef44f7926713ae210c8248bf1186221344f791a929fa29bc5558b8724762acc42190491d023f745bd8b9113de395c620912d22aa3f3ca3d94a30b8e2fc442588470fae30c44269135257e3c6c95593af2a0a3e8c7958f26a55709740e28aab170e2dec5c889ef1cae212c0648c4129462fc4618884d285a0eac7959245064e0cac6788dd71a464d7c8d8835504324aaa933d26723514fc61aa94f0a353275c5378aab170e48ec5598e811fba2dec5c88e57188244b48aa8fcf28f6528c89a92bf1e36442c4238843108a566ca828bcf2292460c8d493672996456c9f852aba1663e8a73dce7b19f2427e970909e9e5720fc12e80c92909386e4f7883f13ae20f490e913b17a62f0cafe93c7223d48264259209019220fa904c83f1096482442281c51efa38a40b795a1a07e485a904d2090ea2210c42387d722162064ad0815d0486386caa18dbd1e563e9c3d592aaab4348243a8884710861f5c42588410b8e20fca1691d71e1e3fc412e91d52556144c7565209907e442c41e884b075640fc42683c108720af47fa942d1f0a475c1cb8f0f2abe10cc904825704c60a1422595a1096e128ca2f90950242485ca838d0125863b0a72bcb871cae211aa53d3ad2211395eafe94a9268a447a750c7511d4254144225455907e212c1c98ed2ab37275c7408abf15564cec4228b87107a566cadd923528aa4fb46bdd0011af6531a88ec9d7107a447499d5195862e46528c7caab13ae48ec5598ac9107a463c6be8d7f1e82395a8c7caab24762acc5648a6f1d02210c8c794a71ccd395e7ed8e569ccf399c84f9452a3d7212c18b91eaa20b2e1c5b9923b15662b2467c8b7b1722211c5378843295244149a28e7a9dcb2e1c5b98b7b1722211479f8ac1108e2aacafe91052aee535288ed229223a529c6bf8fdaa5772aac537884328a64aec733517f986e484a750c1c52966212a6cecd9d1d414566909921922b13c1e42583931c763c1c18f9486a67f40d499f95eb24fe39fa796c7c10b8e1ed2930cc37242649847c692411e5a45fc73e945b22513b4e4258317274535c62e186410c8623f433a900327c63892756c63f1dde1acc7568ef78fb23bda885d10b1096032441f533faba640d2741c84b057a3a0a7a4d2ff1e9235ac365933e9e17210c2e387d70d1e476c2b092d920063c2c6b885a31da54bfe97f8ee4a2172124425910b075620fa770c8490646))) (q (q (ReplayFast.packedGroup 6 0x102aacad595107d442e6208bcf1862442c4265595a9fa212c064875110861f5c630884d26a620f4aca8aeb1dee44b4555915524763f3c426959515d651ec89a884b019231049a983a710861f5c6308ab314de071412e8093240a540c71482391082296c2ef824720923f2c7408b731fba4ffc9e48b7b177a3d44a9b953b22922dec7a88bf1109638045e78c31109a275c41e89ef29925394a7d8fa31b6652a490e8fe51b8a3d5a77bc8450b52206477b8e6b13de1e1436b86cf0db21b4496588430b521d4442587d70b8e3f2c9bb8edf1f92440c8708ddd0d2a1a349ff82b5221e14f488390411dfe4a2cabd52cb908239ec8968aab22aa48ec7e7947b226a4f2c4f78abf108a212c0648bf126a638045e7884d108229747cf824316fa56b4a9b92cb26ca460c8a68f35177a3b4c7eb834127ee0734a2c4f3598824d4c7008bcf186221345558a6f1086275c41e8db323be31445e9841f1e6a2f0c6a88fdb29525134897557b8fee42f2965d4a916e63f926e2d2e1223d565642580c90ea2210c3eb9353107a176c4169589056a56546e28fc52a1a4a2cad292cb038a0974a12832b2af63504754884126823c427a9cf53209a3aa2a5cd4b91bb94d4e9a9884f29fa20fa88ec843155629744208a6f1d02447491d8ab31592514c95e918ea4ff4cec93f911c9cf72aac4eb923b15662afc5648a6f108639ec41e509f9556275c91d8ab3159244b48aa8fcf107a54bc742909f2a6954c6a8d82432a6148f691e91e89ceb210452d90491ce93d4e9d69216a217460c5e18bd323bd57f6afe8bc2a93b2f3c8c1914d1b654d4e9a9949d2216210c2ed868f2449442e3a8883f107a211c9a9949d26de210c2ed910b1ea6190c3208ef51eea4ac442386650cd61acc9cf52b18d664ac27a9c84722164d4c425949d108620b42ed87d71ea54e7e9cf919f23f53d4e42292530756210c28881c52ace3d4c42281c50126210c41e866f0cce4d0c2c190f91b2e438470392fd2afe5612929d11909863e9aa4ed3532216527492987512bad494e41692529d3342946ed55d7907e211c8859353293a21344259595105a516ca7755958c76210c347882d0bb63bdca82943929de38b42619594a93b20fc4229353105a210c2ed88472216212ca4e87472bae4d4c3368e98abaf575c3218641200642bca0d8840abaf210c425882d0bb61d1c42287d72bae44640e28f529d3352749a9882d2216212ca60942ca93b527474c9353108a210c2ed88470fae212c0e2884509923d4e06488450756024c7a9935e9d334d4c336949d1d322134ab18e25025211147fd8ff11f5e212aab1c84710864d4c2ed882d109a1f5cab1884b293a56c44224faf908a07142648f2b250e3eba712c83d26a64b643af875710862134423910b1096210452d93e31c4a4b1c29c8fed28b6211c55589d724762acc89691551f9e48845c3884316e6528c4228f3f15822b248248a6f1d024ceca29935316f62e44aff9365105a20f40e28f1d1d22086c10b9131227a4afc70f910b109603244f78ff1186221342ed87d70756132479592051f763d8c95390e11bda0a4c22086091fb63c948918bbd17e22f0c8ac51bd978646f2a4ece99108a4d4c41688430bb6211c3eb910b10961d44a4a86c90d963bd4a4e94fd22164d4c81e88431d3220b42ed8847292a1b2c3648ef50ea2212c7a48fa72232479aa4ec1c529fa55ee0648fa72af60eac0498f539c0e48147a951e7908a024c1d58ff1038a03241218f2b2a7e0c9c1959530a07b53f44238aab13ae48ec559912d22aa3f3c9108b871d324d4c41688430bb62dcca5188451e7e2b045648a6f14b63a0442090492676514c5bd8b912bfe4d94898913d257e387ca4087c30ea240f44f7868b0d26525436586c91dea2fc441e910b109631046308c31109a3e9c405901923ce3f9c89193ed178a46f47958f269d33211c88593531d322114421884b0fae176c0e2949d24bb032442283ab012650b4902835524ba3d4aa4ec83d108e442c9a98e99108a210c425941b108220b4336866f27c6213421c884504ba0714a4e8f2b25fe52841e094a529153a6641e884b01920af471f884d08722114a0d88410cfa09740e2882d1086176c3eb83ab012652749459205285a3a646a08f5321da3ecc70391dd223246eca7686430cea3dd49f193ef1dea179caa994189a830324422809307564814337866d1e562114049883d0cfa09740e288430bb61f5c8dd935f1ec6381c6f68d4121c243249315353907e4d4c885884b28aa499c06494fd285a443c193832b2682550c9625353a8aa4d4c93387471086211c3eb910b1082510c6938f7522661be431f883f221655249625455a8aa212c4229503107d51564219455107a21140e2926710962104306850b0b8e4fec86e951d019220faa2ad455108a212ca81883ea8ab20fca2a8bbd10862aac91d8ab315822b2457588451e7e33e441e88472216499c4208a6f14b63a049a98ee517864124a6a87d70e8e349c8998b73225a45547e7947b038a2fc44258c61226a4afc78d80c904ba38fca8e9307177a57c47ab8dd30ff62aac4eb883d296e45ec78c94bf2516353aa5fd391179e52fc9095353a216499c425935328e20af49305451839a073c9d694f71bad498641f95492b1e511c9625471a6a6212c422815d038a38a441f5353a6a6) (ReplayFast.packedGroup 6 0x3dfe9a98f7f26a620f442192ef2a5229bc4eb948114b631044168b7316f62aac91d8ab3225a45547e792212b5a44c489e93cb1d2656043a891d92266205c8248c61204e3e9c6b88ebb22824dd45f8884b15822114618884d107e27bc1d795871e424d647278bbd23793dfe9ff8848a6eb2fc44168c61186221348138fa7229635c49b38f6b178a4dd46e98f7ea90352049009352a50f21140e284c9107e3caca50928726be50fc94e83fd254d4806425884d108a56040e293b7275a40141959531107d5206426882d108654a42e3884526a61d443e89481280e212ca12913324024d4c555923b156644b48aa8fcf244244c489e93cb108654a42e3882d16e62decad68e930fa21d44a039133290250949778bf11096355c40b8c41109a04a441e867d108a318461890270de23e9ca3a81d30cea35c475d914104864bb40fc8d19177a37ec5e190cd1cee49b48e790b2a4034bb442454a7a6b238baacbc84504ba07146758ced287e226caaa51bda16646f2a94d5292b2d4426425884125ae442406694a6ab2f2104422884b2a0620faaaed147019a5572a0ac129282a565c1a09200a213212c42093ad200a4b5c1959108a013212c9d684c91fe220fc8048f52a5db071425692ecaa534d4c42185db105a520442582b525de205c3a8884d108204a4422883d074e4ffc42486f128ea57b4ac081c504863e6480292dd2a1607e433a866906564d046fd9529219938f619480c7018638f28d5c84d095a46aa977d2ef109a4d4c89bc84f10960ca41d39137079e0f449c390049d2740b4a025237838a212c1d38329098648dc1e783d1270e40128efcc4117e230c44268f6b27fe4dd48ef8848a5df4bbc9a98aab247644b48aa8e9315d644d4ad78e7b1e364ffc5de4e7ba6a639ec4218c6125de3a4caf5911d24164124426884b28b63bf455f89d715564d4c7ea912d22aa48ec7e78aeb28f620fc4f78bf117122f3c6188ab314de20f48808e93223a4d4c800883ea203296c7408fdd220235ec9498b7d2282460c8a6939122a64c9489393ff1cfa2ef48948bc31f1a2f4c62c92a1186a3c6467a95bb22f24f1c8ba4e7ba7fe21226bdcaab13ae3a0499d8d7b1079400672b884ca41720fc426920b1081447641f94fd225a2aac8aa923b1d262bac89a92ef2b5e4d4c9ff8849177a3c6c4218c6125de3a4caf5911d2092275c55593531faa20642d487d10ea237246208abf225a455491d8fcf15d651ec4f78bf117122f3c618884d156629bc41e900118c24bbc74995eb15564d4c7ea912d22aa48ec7e78aeb28f620fc4f78bf117122f3c4268e7b27ee44045de95f1229a442a800ca5b1d023f7499d910120024a4c5be9141230645348ef8bd31ed62f12885cb731d762dec885511da25a2aac8aa923b15d644d47e7947b2b5e20fc5f88b89109a4d4c420911d1f3e44049498b7d16e654dc8a493f710922ef488553f790960c5c9fb55eb9d26212c41f80c926a60e9c42681c51a1a3cac12e809304723aa412082472bd60a6c2648d1f21de51a47b98d55078e04ec1099327081557ae9778b8913ae44b4555915524763f3c7498aeb28f62acc537883f1096540c52d8e811086210482495eb22024d4c6308fd5109a071471485df2b86192c47780c904ba390c7a78ea91e5644d4ad789ef074e2fc4618883d18821d443e88fcb298637248708fdb0c1a447c793929316fa4504a9b949d0986453caae4fd5a25a455491d8aeb226a3f3ca3d95af109620fc0648bf1171230c44268ab314de210c4228ac11faa3cfc0e295031a1a3cac12e8ac9188233e44208a5b047244048248e810482091ca6a929316fa4504a9b8fc3293a0ca42618e269f87211441f90b31f8651046b294e49d27212c41f9353109a210c2ed8e930d1e18ecae1943928b64bce416884b0ea20ad497993e72a19570e41f80c904ba390c7a7920c9d27212c41f80c913de4d4c1d38bf125de2e245e78c611862213455589d724762acc89691551f9e44c441e8845158248847ea8f3f1e563a4c564913d2b5e310415a8f2116e621245de902d29463c6caab95c3229a514ca9a935925c242cc88b8cfaab872fc45e78c6116e63aec81693ff16f64504a028849177a45348854e9390960ca42618e932b860f4415a8e5aa8a3210422294509fab20fc1d9829b108a07142648fd504ba024c1958ea91ef54bbe42692ef26a6210c41f884f0936212c1948f05108a0e9c064950d226e480c73182c90eae3e6c9b894d91bc2353436c86b31cc24752977d35325de4ffc42453f7895a212ca3080c92a1a4fdc1619487839a521a977d2ef157e2114426884b2b2a516c77e8bf110861f5c5e78c6118624d4c55589d724762acc89691551f9e44c4537883d107e27bc84f913d257641242e393af16e64ffc9e48bbd1e363c2c5758e5714b63a0499d8fdd298e2dec6c691491fca56b49b38d3723062f0c9c88bd325ea4c948938e7d22523e3462c92a1186a3c64add9234a57720fc42695951082482c9778845109a212caca945b105a53ba91ad1171c9e38ba72bd5091cad3c2e416863b1e1544764218aab13de210455f8a6f13ae2974740927f107e48ec5598ac9108a20f4a29911d246a4b8495d55bbab764f4c98652ef907e5654426884b26a64bbc064825d01260cac264829b074e521468f8ea929923dcc6d391c90276)) (q (ReplayFast.packedGroup 6 0x49ae9358819107e211c720863b0ea220b4a14884b075e5792720ccff108e20fc1308e4125a220fc064884aa5a33c3c425816125a248bc96e526ba9fa20fa720c83f04c2030472052838c82190c7ba5131a2aa44c275ac5df0bb63ad26bdc9ef1af620fa770c3931dc133fe9a993ff19fd38c606483af1e413dde0e28f77259a38a2821d0431c62376a67fccff109a4a0c9354edd9f2a3daa814c33520514fb60b6816f1ac135ee6bd93eca507212c9a9884d19fe4a0c940c3c1250205b416383a723ae3b7485f9386a08720fc0809042a7db2aac4eb883d27da57e4afa8deb27a647c289bc6411f314a0e941935319fe213489b90e5107a20fc4218751298651e43e885c70b52206442583a7058e2124adb941101924a248eb8f0f1fe209746d28fff1b8e4dec6da86d90a7a3ed483691e32a8d4a0e9a98cff109a44dc8728845038a20fc42594112ab3475c71450e59086170c9ed8845103216a431d868f21ca1f443a89558a26f20fc67f884d10824d4c89b9283109544de42187d10ea233fc4268841087604a44249353226e20642d4815d04861e14969941f093648c40e88ed4a83f090c0ae881910861f443a8941f1fee4f3c0e981cf039a3e9c82887ab2a1a212c8f983271fe247827fbc1c504ba3fda89bc845108233fca0d884a99ff33fc426913726a533fe41f8cff109a3dfca2d884aabf32aac9f695f92be63ec4a6d94a69eff4d4c42580c9075e3dfc42482b51e413dfe9a9884b108620f47bf944507262aac91b8abf2a0a39d491d8ab315924bbc40d92f30de2476c5759385225a45547e78e8516e62decad69131227a4f2ca9b80c9075e401452d9049109a33fc6308a6f13de35ec7f28d3722823dac14d835720b638dc090884d10861d4440d86b728fa1054195835706aa171c3eb93af0de238dc8e48de3212e3e7493d863f1eea3c7c84c91e3277a49e47778e571eb1416e42185a90ea21adc3eb86f10b8e206c6ef804720b63fc48ea90df1d724fcc36d8f0126da1794a2594312b9d395e2898fcaaa0b33fca8292f310864d4c9778f7f107a33fc40d86f123b6395aa82d1ab1091395e72b884ca5e721047bf935325e6213472b8cff907e53f44218cff2092275c8968aab22aa48ec9a9883d1efe4bbc9798aeb226a1d44a828fcf28f656bc5f8884b1712206c3e88e6b18822acc91b8abf15923184618884d14de2dcc816944529460e4ca028849177a409caab914b26ce3aec9a98f7f25e6521a75dca5b1cea4e1475d8bc31cee374c628939122c2532c7ed8da322f63dac4f791c299ff4d4c7bf92f31082521e42583af01920ad480295091c6e4b741959486a46f21349a9923726a633fc41f8f3f13ae44b4555915524763f3c421935318c24bbc7bf9415221241245598a6f109a20f49d08a5b1d023ef4a978b731096032415a83af1e422ef437895a715d633e46c6881b0ea243cc2d487d1226244fc9e48f1b04ba171c5f88c3113de4ad441492f526a63dfc977881b109a5054421825d1096032415a87510fa216a437895a7038a38a4a869275082a3aa297acebb17864bd49218f6b1e9e447cac890e11a0a183c7f34cffa7fe21228a0cb7b2b5a45044268bf1109630c467f51db905a476c96c94f89d53212c14d84c9275a024c1958ea9242e53248e48d2308154ad64258fa70c8e3ffc9215109909a2104094824310960e9c88453a18de21114121812910960ad40e2881b2a1a540c416863b27424ad47fc901b03f20a046849530a82b4d4ca0a883f107a3dfc425884325de1d443e892ed0de2569ca308a5b18622fc49a989d7225a2aac8aa923b1f9e44c45b9913f205a54145c49145156629bca94904915d63f74a3d94a31d26409c5bd8ebb2282452c9b3881b1cd6310415a8c61109a03241d78f21177a2f0c73b8dd318a24e44a4794cb1fb6368c8bd8f6b13de447aa0ad3ff10915186a81883ea5db4d4c9778f7f10960ad44268841088a4bb442486f12b4e540c41f4f7f95562b044228f3f24762acc5648f7f28a639d441f81c526a65604426946110964bbc4228aab24762acc5608ac91e7e3dfc67c81c526a656045759453109a29bc42182b5282a412499d8e81107e296c12e950d2a12090c11f81591c6d50569a9884b056a1bc442281c515822aac5378843108229740948243088a3a04a0a933b24fe2a0c674923f245227b47518f8b20ae4a240ba95d125e2533c68c943f1bf63e74acc95a2a8c3212425694612a62338c6854e7594de39d44214f7fa6a63dfc422923710993dfe7bf884927fe4d4a7bfcf7f2352488267fcbc519fe4bd2a94ce81107e540c52d51a9909621140e2883f04ba03248d48238a443212c42192ef204e4d4c555923b156644b48aa8fcf244244c489e93cb16e62decad68e931efe54a48248c6114de477c41f88430fa24bbc7758e070ea2545c5f89353056a31048138aab24762acc89691551f9e4884898913d27962dcc5bd95ad1d2640b44228f7f038a2baca94904918c230c44268a6f1d4209741d780c914b63c847408bbd29aa36347f294a9178639dc628841f084255540209242a3bf3aec8a0883f22960ad457588452a060ebc0648a5b1e423a045de94d51786374c8ef4f7fa6a64bbca948f7f108621140e2900910960ad44268751276e411c94350099096213442185c7108a1f5c41f900924b9) (ReplayFast.packedGroup 6 0x213c3a885c70fa23f4c831905f0f8644640e9948d1fbd57ce9b395f2aa47212c41f9119104a0324422825d24863d3c04985c70fa2212485e8dcb291a07147efc84504ba3f7ca918e28abef53f441f53e1907a1a0c2c985eb27c23772794c83f1e5253f442755fd970e57f2794cf291082212c41f80c9221e20fc42488011ef2540c42252479c965112794d4fd107d57ce90e9391177a2124af994cb1aba3ca45e991271e3239f492395b9225157ceaf995f71e4d3bf65e98f192893512479491271cfa3bf48944f279eae3c9c90e91572722449ca6594dea68320f4a5980c924be4a2a97bcf7521b14c9699294492aa7449ca6fd14d29bd4cfe4278751105220448314efda29a56e477e8c41248d39fe97485671d49351642087c11a894d769ae83592009351642092631a8a37728b4c82522d139b65558e6d1cfd39466738ceb1ca1383e232825f1c1d56e662d95b8a29b3164adc55ad96fa56b2893cc61224d5016a02914c9e373c6c8a6514ba80a452a72ac70f1ca939b6736933e9b07360c4254ee9838a3ba27a3cf472aa5410e821883e9fbb20b47ee51c5a38a212a718ce311095439e873884e9c8320b472054098d1e50229f6d3ed109534e669c884a9b53205c6d44edb9db6212aa1bc5db286d57b6af6884aa5d7336c9754f559eaa33fa825ccdb209549f666e927c9cdb39b497b5509aa124d04743514385ae450c9aa549793ae525c74094b51592555caf893451bfd52e6a5c8848ab6b210c2e38595266a1824a0495b49b2f365c76b4df9905637e2814c1d904ba13040649029047207d48b950bb8afe42ea752c84110921f044048f92a7df3dd49f75323aa3640ca679ccf3264550d69c09185286955b6341956c9f2721242a08e331f263a92acbcce52b2d471e4eb8b731c5d38ee42580cd1c753b267648e2d05a2471a88dd11b2185469615f91a4a703210434193809fe71f047f95033a7ce3a2a94fd10f107d528614d8845038a52849978215253e40cc17c548d8c16183ca464d1587562114049825d28ee3452736ce6d2475510e3eb85c728863dd47e04d83a682056c0ac80cd1b0555b6306850b2ad949ae424824302a20984a7f823b072646cc91553818ba64e027eece4102c2544c0b28e409bf31ccc6fc4d2b9a56213a93ac5a1103e1e443e7873f24e93956921870d1ca940667d490190d1a437aa77c84b0192011c6c14f219096032479055ab88be56aaa3fc84f102e1d043fd86f11e45360e42583a71b0554960679146abcf090c0a895e69dd3090ca8d9054a37f33948df536ba6d63ba2a18c58f28614f3e9e0867d279d4fb616393eca37f211467691bf112e5492aa9cdd91eea554a67fccff107e53f442754f59aea53d26e1c2810796557a67fccff107e370ca3f884d1b8653bc67f8fdd107e49ac95e91ab1092212ca7f91c9078a0f1c82683c1105a23541e18757025218ec7d391191036203c40a808f075638dc7cb835b08064eb441f883d1092212c1d58e3721fa4da46aa8f97267220b42e882611f8a500c81287c30f7a17a487a90931e9a088c1128109021a3bec1be8723241e1a246f74dc39b8633fc7ee883f109653fca77884d088a04a495e926b105a558482788451c8a20fca7f83cb079a4134ad04e459c8a340c422883f0756121c242848307a238f468991129a07340c3e788450126099c426882d07561d5ca9f88450126099c3ab884d1bc6338c0e38d25277646c47c4911924a6086414286432b161bdc359947524e554fe71b953f2232494c32086432b1635bc37b94750f9e1d5c4268fa727ba3bd46f286b3277a4294939553f908a54fc8959420a4e749cc3c34e458f9e21141338757109a04a437886b7102e39149ee91ed28ea381c2419253236239bc3208219226e3dd4ac585db1dc64ef4a33909aa09f213441687570c7620648278d631b120f4495c5561909a33fc4258fdd1b8604a442484ad2ac2468c7294dc39b8633fc41f884504ce49ac95e8fdd29de212c7a094ff0eae21341d5882d012649bc41f884d105a1d5c37886b7102e4f743e785d123da120c1aa8e6f226e0f2c1e692b8a4df1f3c93794ff07960f3490b526fa80e1b2c3648ef524a64eec71b8f971e5649ba6e1d26b257a53bc4258f41107e20b46e14f41905a3d029d6d3ad2aea55cc73994511d31340e41f809304ce0eac1218d02a9df33fc7ee92bd1ffa212441694eea26f44dcab44fdd909a33fc935883f257a3f74ae291a11b8621140e2875710960984ab3924f0126562441f8dc3108a212c1e69428ab1356249298d29287e444a927c83f1096370c92788450de23e64ac483cd285320fc82591c4a49f53f441f4dc38eae53f482751a1a57a57147ee8cff29df2134425883f2ace0eaca7e94ef108a46846e191c4ab8b3f7441f92bd108249acae2884a9e8320fcae2c8492ace46542e895c529293f7641692bd99fe20fc425927102ca05848e254318b9a50c2770c849050e3b82737c6430dfe419a99cc83f01124ce49b450e78792439a889c83f04ce024c8259113204934e61638f209ca333bc7288d389db70e4c76d4e7f9556296ca4b8ab3108239fc7378cf9257a2aac7ee8cf91e82493a83cc5e320f1487e42595392a194b869708f56a4d7211c935884f2bda212a75fc2431d7d49ae4238cff107e49ac422884b0126487a720d2711095)))) (q (q (ReplayFast.packedGroup 6 0x576cae99138a62b4c5442794fd107d44e689c9384a62b212c98a8f072bda57dc67f8d3b28621f04425883f107a1bc43fd931d019253f49c9863f27560ebc71894452a1a542ca9c915ca62b212441f80c91e19457641e915d2bee33fc9f293150f8257b442187d10b8e16a493195b521be4c847f894092a394eaeafb8cff0e7e211c9a993ab1c115476a8e90c69e0f212c41f83ab1e0e20fc69d94fd29ea487c41f8d3b29fa53d4816884b075657b4aef8edb177a03245758bcf2bee33fca188bf10e7e3d6c4eb912d1556455441e884314de48ec3e890491a4e3f3c89a942d1c7e51ecaa695a503a618fc52d95b51eea3a0480f930d171256bc5b98dad13de528c7368f952aae386c7b59553272245ec8bc8e051abd3c1e76d8848a9eb57b440c95f719fe1cfc42393531fba53d431f8fa6aa072104af68819109657dc67f873f107a1bc43fd931d0192090c98a95a92a0608d478391f510864d4ca6b8ff11b4a1f442d483af1f163ffca85915d1a9e507492492751d9251f269dc84b107e0eac6c18edb1091360e42588410192443cad2c84b2bda53f406495f719fe36ac9628fdd2a8656946c1935299eb2f3c78c8cf5249634ec8bc92f11db95126a249324abdb57b441f92712a4a212ca3282b5243d51964279525108a57dc67f8847202221040649464a4e35494425927102c205948e24d5f9e3245f46af55eda9fa20faa92d5252bee33fcaf69353108a210c2ed87d1109e20b496a957d108220fcac092dd2b02090c6c19056abdb57dcaf69352aa4b57dc422884b10861f4467f873f2a4a349c4209503107d5496afb935327fe549442795f7108a210c85c8cff10964d4c67c85c72266071441e88490de21fec9f2930710960714a59883ea60f20fc12e8f8b01924a24a8e915d1f9a4c1c6ee5525abee21149a991332a4a456a67cd5f7108a4d4c8998cff108642e48ad9525179e40b479f912d155645546908ac1247647f4a978aeb19f241244258a6f2a525354ad69131227a4f2c9ff8bbd2aae501442483a717e2171c0e2883d16e63f1ca9e8bd322764e448a8955d107e09747c580c901260e441cb951d1f9a4c1c7ab8f1928923104707959728ee53bca50555d908a212c0e294b3107d549642595252ab9456eafb935327fe456c61795f7108a3cfc8968aab22aa3484560923b23fa54bc5758cf9108642e48248cff109629bc39f952929aa56b45f89131227a4f2c0e29353205a20f44248bbd204e3edcaab914b26ce2dcc6e995f726a6212c899883f0192451a6e9cfc72a7a213c6e987fb27224c449928fdb1e3245ec7178a5b13de471a717d4b3107d456e42295f72172212c537952915d64d4c9ff8849177a456c52d8e2f2266552441f4e2f9f6e20f4afb8cff0e7e213c3fd93111fb630bc4218bf1179e4d4c81688451e7e275c8968aab22aa3484560923b23fa54bc67c904929aa56b4898913d2796555ca02936714de2dcc7e3953d13de2f4c717913b22f24e4467a9324a2b7211442581c5296620faaaed55d109542e64258841108a540c41f55f7abee42e4427882d22b618cc83c8751102e212c9898849072641d4426942725f60a1c855951b21c60d4c8684e719096337c0618e70aa4354846cb90e09b3320f48c28f0325b545968b28dd8a17353f441f4d8f9b1e42e46cc8d9c9ab7526441e884d1ab63c0c92c8dd8a5cb1bd474b85a525ca130ca4d515babee456c42590d31086213c41f83ab0ea2176c41690e301923b6c424929f206d456ea7e883e9fe7212c1c98ed2abef57dc42583931da620faa7ac73f29ea3fca6b4cf191c0a35a48ad91271bea44a48a693512b714e5e42582bf272d554e7e3953c9ab7213439f8d5aabef57dc4249553109e20047bc93e7285a20fa992c84d185e3d6c9925553a9fa20faa24d4491ad230c48ad8f5b2aa534b639f87511a5a2132afbd5f710862114425883f209657340ea91c4ab9b212c41f904b2b9a05848e24d759aea35cc97b4d5fa2fe4864aa95457907e024ca2b8d5f1c8557de42495f7204e3ca482489ef107e2ef4575883d10962fc406490bb109e4e243a888010de2205c4229463267e43cc12e81d3274e08e48fa95c114b62dcc85e8e4b288a211ca1a884d18623cfc0f58e2b108a097442580c926ba50b41aa90829c5738ac5378161033a065c7098fa5011a039495b950a9c5744b4715912528f64f246d69367170e528c4238ac1108a3a04a4b95d5243a49449c88efd108e275cafe91711ab942f642486f1100220f434185c70a8242f473c915d1b963a947c987130e2e5234a12920f24d237749f0859f0cc6429c0fa81f10f32426a934d269107942eea7e883ea4d3142ca909269217557de42495f7109e200441f884b0192490c8878f78a48720fc42580c9221e57dc794884b107e0324422825d24863d3c7e98e4b16e62114049825d1582212c1d580c917e22f3c2e390490fa22ef4575912d107a50b49459341288a0c9c195913324be0afc95b8a5b28d6211c5c38fbf28de38a4ab28d23224a38ac4268c3114de3f2c620935f28f63a041a893c9294657545ef929524a236b4af94fd3907a21242a095f7109e20046e590bd267e3ca4425883f0192211412e92431e9e024c2e387d1285a0c9c1958fd3104a5234a9181d304ba51bc11c90e103d64ea2a91d33f109e548c9134fd3a67e) (q (ReplayFast.packedGroup 6 0x4e046cc86f51d2e4b94814928ea1e3213424d90f1079236a487390591e5e0ccc19a92cd1e1e557c2b092db0ac6478c7ba8d669b2b20f489c941b10821a0c06481c5286e0974423884f1092150415e87d12b0236549f1849b08723b341e490e7097a12d482c8333066a4b34753900d2abe07c49c791e31ab24254404873f0b321f04a1e53e3907a21049f1884f1092560489c884d1f6e4ba48c287c11d4653146ad86f51d2e3c0c261936b21d1356e424884d101220f42a09139057a560488d8d5b243d50f6a1e87789aa7212c6a9958110924c4c7b1883eaa97213cac08751274e518a7b1c849109e2004ac086f11ec6032489c82bd107a552c40b9389244e556c99f884503a6209412e92150472210c85e83ab2a15552e4208849109e20044258f63ab02213c40b91392b1e3d8a6cad581108e1adc41e8d952a96363a923d139107a560442086831086171c424924701920adc1d78f8f1d4a21341e487d10a824fb47c58dc32abe0b548f18e491d7a4314a9588051ac23864389871524c65484ac0883d22720f2415b955f050a03241d788430b8e491c12e9177203a410c75590cb0cde142c71a5521908a16a4a9090df1d465514719528f9e5e4dac947521f885245daac0d581108e487c41f913907660adc790521fab02211c41f9139056e487c42492a5109e4f6caa68cff0ff61d0442185a9103256acac08847107e0ecc89c82b710963e14a08928120d60324ac794472512475c42094910fa2524c3c28edf0ed61d9c3b48d911b5e4ccaaa6d2a5109e212440c88010c5a41ae41f91392b02211c15b92a5109e212ca23875120d54f6e42291392b5656049ed8846ab5756ac952884f109621244269581108e20fc1d99139056e3e14a0880c9288e4a248eb954d03a6563c4209493254a213c4268741108616a44249581108e20fc1d99139056e495ca6185c70fa2551c7ff906cab5720fc422809310962124952884f109a1fec3a09581108e0ecc89c82b71f0a5044064825d288e0e448eb95ab038a3c3c82b932f1e4609049ef9399223241bc7ec5581ab023df494592a522724f6c42293ff2bbe2122ac0d28b27fe44e4ac0883f27aa212aac0c8492b0220fc421913925160adc952884f1096420ca0880c9288e33fc8eb954d232a434ca498f17108156069459139108a071441f955990965564a084f7da5163df49ff88489efb4a2c7be9581107e0ecc952884f109a1d0489c82b70ff6212c81c8e3f2696210ca808f2310821f6476588452232071412e920529e23b7c338866d27613df67be93ff25153df641f91391efa4f544254f7d9096210c7be92a5109a20fc4249195108244e494582b7109e0324a2392c521a63c5c7f8949326ae05b48e250d38a261b5486c8eee9efb211441f884b04ba44e40648f7d26ae47128cad34b109540e681c9138a5174a2c8ca883f108633fc869913927aa212a8cad2a5109e465440c9139107e50b431d926523d62122a16c83f2516210c89c93d51095499642791391096499415e9446a32b4a2c421883f232a44e442281c519fe434c90a884aa32b4a2c421883f108a465489c92a5109e212c8f5941b109250b442087cf1fba46bc94194c0a32b4a2c89c8845107e210c0e2921510954a2e94591391096465441f528b90924a2c41f94f7107e420c42454f799fe4d4c952884f0e8244e442582bd29ee4f543e08fdd288e3ccc9f786432761420e952884f100244e442582bd0192511ca1691d70ea24e9c8359119103221140e29057012609740f590829b8744e46e1883ca9ef44e415e816708722104a7b90890326063c8228ce1019a3c42945c849254a213c42687410fb244e441e883f251621249a5884aa51721043e0884b057a0324a1694472516475cab693531fba4f548c58ee70d92547aab6c849109a1fec41e86830b3255b49d39232a697213c89c82bd2836563ca2392c510893d8e89c82bd109e511c3a8906a9fb33f647b15547909a44e441e873f0f8210acaa3934b23c636bc83e4fd9908e01047ec5257908650dc912536b87ba0f7c218936aabef53f441f5031a2720af421a9030a54b53f441f556d8b3220f43e085c72ada4a9289cd13910960ad442395f726a644cc67f883f24ae53f441f5257909e3f7492b95752bee33fc39f95ed22720ad49a9884f1fba211c899925710823afc42487cf0f6e5784ab8959d1d6649aa75fc84f1032577c7d381d301923afaacec31722720ad442387cf2bee4d4c46291332bda33fc39f95df2b3a362cab88cf2a27320fc89c884b01923c3289cc84b2272213caf695f719fe20f442495df0ff620fc0648d8326624e4c37895030c7e18f43e093ab075e5114a858fdd22b9360e89c8849107e213c6c194f5243e20fc89c884f1092360ca7a902d107a57dc67f91692bda2f3c42595df01922bac5de8bf1262a3db46f5873f1eb644b45559155108629bc91d87d10b523cb42e38fcf226a20a4a8692dd28f65534195950913de18fc52d94431d022e24ad78b732bb657c49288f1b1c3635749c88bd31c0a33d490c9449264a449c73e9129229a45fc7d4917d22f235ec55f825d28ae339c6205087abe2494478d8d5d17a6421c72c8d6899cf049c6758ce71ee639427d4c8430b8e16a43e88bdf17c23ea480c872b0e4a364c6f94cf593ae20f467a92e11e3144e6a7e883eabb7) (ReplayFast.packedGroup 6 0x4d849ec9580a6c30af4a7e884f27ce2a1454181b726c23db467486f110920e4c6fb8edb19e60ea4252907eab4f3db467495a72b0233fc39f884b29fa4e949988f9d10920e4c18b8cf2ab4f569c42594fd24ed569e42293b9109549de427875124ee569c99b5063909e418c82f81d32913446440c91be9ee33dc4a44922a99c333646708f68a9733a0c9a954e38fae472c3d954fda9fa20fa834c84f103241a2698cd3129c556ce42580bf2b66231c80355b3909602fc7674d43a5523a0a687c4ad1a1d4176256905d1a8535fe6988d7e9d9f3b3c425542b909602fc1cc942aa5bf0c5c96f522ba45656ca6bfcd3303ed466e420824d284a3d2c8cd4cff9d0633fa6becd7d1afe52e2741d1391d064f0c74f8849107e552c74193c32272212c15e91d1107d552eaa581671aa53a7e74193c31d3e44e2741ce83109644e46a993d5107d3a0eac08e83109e4c4c4248e83109e18ccac09139264634aa741cd531d06212489c958126520f4c989883f1f0e57dc423913910964ca49ce88411d062124ac091f91d6e3dd48b291b910993e1e422813d1f0d4ca699495f7108e44e442582bd230a21343e78439079220f4af48e831092560435b81552b7e557c6e191e3260a20fca7f95e7108a207c8fc940b1c2a1b2c70e93eb0a12435488a8e711bae047c845818b28014ca6afb88472272212c15e9185109a1f3c1e4883d2bd23a0c42495810d6e21049948e83109256048c2884d262620fc89c84390792212c15e951b03a2059ca4f8ea7206243ac7fa8461271d4ca642291f9107e3adc7ba90d5265244549b98de5260a45bc9fe51859d062124404883d0a8219ecac095f7108e1adc3e791851a7a579c9c04d3d908a207c69e95191bf23fa4a05936f2592481c3b290711ebd4e0674188492bee211cac091850e7e1f3c404883d0a8244e4425867b057a21049c085990ba21f04a4c86451d364ba46cd8db9298a550432d883f222236c442282671bb23d140e595271bc6544404691889d0744e4a8d8e82abef57dc8175165ab0220f49c09164a05f40bc41f9581109e1d4489c938928c64c4c42281d32ab140be9ff8848a7674f9c9d952a9a552212c05f9284a553212c9548399205e20fa954d2a91bd63b4caef88489da7212c1ca8ed3107d37ae425883f017e37ac1cc8eed27460afc15d832b1c6e07347f752a9908a0714954884f105a212c05f88472396537442191ef108a37ac124883f20aa0574a4a52a99bd6212c42280bf255251747ae8feea553211442580bf07324aa492f8eeca553212c05f88472396213c4268747108a37ac12494dd108620fc951905502ba4aa26f5cdeb109e212ca278e5526b6537442088471b0e210c42580bf1bd6213c41f87d7266a076c0ee92b7239937ae42580bf250a37ac9ad862d1096210472a94dd108642dc2e380bf108e1f5c71c8dbf1e9e20647058dc11a5d37ae72a8deb109641dc9fd8e33056a5094809943b252d4fee9ad88411caa537442190b70b8e212c42387d727f636fc7a7931ea0ef4d6c42594dd1086210472a86090b8e02fc42687c10ffa41dc6c088470fae071499a535b908a537442188411caa171c42587d126b63f2c7f88f4f263d360642582b5073221042c994dd108637ac6c08d7d1af2171c05f884d1ece1f046a2824523c641ec01c90a120a538ce42582b5073221042c994dd108618246f585c7017e41ec7198e2100724f04af791c09cab212c72a80bf2509395642580bf2396395441f94fd107e212c6e080bf109e401c424910f2799472e89991ca9cab21140e2884b108a53744208843108e1f5c2e38e550652130c8678fbf109a0e64a6993972b96337c8d64e559caa2f3c42588451a5a53744208a5b25c6564c5378fd11086211c3eb85c7017e213ca3693d91f7e4aa44268c3117e22bac1cc95c728f63bb495f82bf24464454802832b107e27bc6868f2b0126097407b90b32aca528a911d4dd108621042e388471096211469693d9109e395405f83991dda0afcae38a5b25c6564c5378fd125522baca3d92bf17e21f5c7df8c31109a51b45e792231c5a20fc4f78d0d1e56345407b90b329473104a515223a1aa20fc7a783ab244551b6425946d107d3956425884529ba210c42387d7017e20fc12e8e5529fa212c05f94dd108620fc4228847012651b4424825d1a1a34b44279463271a4e9c951903f01b251dc9d193f11c8d472e7c88eeca9472ef4420884716e62e1c52d92e32b2629bc7e8947b29462b04422937923964a546c68f1b2722454ca659318a8ef211441f8f2b01260eac12e922328ee33c4726915f1c19433e42580bf1fd540fe41f816f017e475c686903f0126433c966922d01ae4e6aa19d0a120753cee6e78f3a9b5f478c6d753359086171c99a82452865472e56088452396574a83dc8410b2641ea6c6cbbd1b1a49445de8849243a44ec9468f56a397472c53788431082296c82493791e71354e6a98ff3107d354e6a9958110924e24a7e883e9dd344e40ae8ee89aa72114ac091391096354c71d884f107e49f40648f77206618cc6954d53908a354c4278d95283620fa71dd13910960af471d8e83019e3dbaa0dc84b2272506c9234d95909e212489c884b057a07144219581107a211c35b883f04ba03247fa8d9521e220f489c941b10821a0c0e294372b021adc42788491cfe))) (q (q (ReplayFast.packedGroup 6 0xdc980908f108a4c04425921122724d4ca7e9551108a465c42691cb049a212403e839f017240ac6889069109244e405c902b01c620fa834c23d20d23e74a7993e9107d423e06f80b910953e0689c824d006e037c05e884aa60344e4126921129fa55448cb884d23964c048348235017e212a677d3ff109156ce42495b326a6048c6778ceb29fa484489c824d109201f401b88471f022114720883f211e4d4c89c884910963ff489c8037109201f41cf824d107e212c05a80df108e048ca7e921123964c2c8088fc5107e212c2e395a910853f167e2955124fa3c3c743925501ce4cb27fec84d1ffa464c8d292391dc237f2847d4e7211e4d1c42694251a6235fc8cc81d31f3a210c9138dbb24fa337c9f381cd261136ee2ed8dbaa42344e4424807d073e00dc42580bf2706056c0ac92111d1a4adc92a91f7221a039441f4d4b90920a0c6a5956aa8a7514cabb933a9c2f0c0402182db1c2e42d2a6bc841049a048c0d6934729ae49326b5cd6b1ada1774ab44cdf99be3382699c17702ea34cc81d4f659eca44e2a71d4e3227135de6bb8d7ca9e753cca0b884e9a1f127c6875383848a4e0a8c8c1c5232156cead99138ab1f53f4ac74f81a5523e02708ca711a862aac70852a9a5523a0a9a9d2a91d05544ea89884ea9135224427510fa21e213a926d24d109d4f969f2884eaaa355444274d0f9a1e213a720c819109d3ab6756884e9b7736ec4275291a522213a808d011109d4c06980884eab1f563c427558bab16213aacfd59f109d55a6ab4884ea30f461c427554faa9e213aa09d413109d550eaa1884ea9e753cc42753bda77a213a963d2c7109d43de87b884e9de73bcc4274eef9dde213a774c63d109d525637b884ea3971d1c42752858fce213a78ac641109d418642786430df24182a89d4fd2a2620b42e892ad1e2a4a148e59494a50b53f495688471e2a4a12a89d4fd27b24ab6ac0947f19fd412689c85df0b8e539a77acef5109d4ed60e981cb20c1466e3e0919aa21f1bc4ac0884b017e443c41f524da33a21348cd8dbaaaef55dc92693b520925544a7e884eaaa320b4aa85049a8564932abbd24d285655dc82494fd109d412692693b5105a212c99b80bf1086412442092ad2a2620faabbc16502b655dc421524da76a44e492688412092210c0b38ee91c8220fa9f2c8490ff64f92774d4fd109d493689c93b50f464934774883ea49b4ed4926884322723a0c9a987d102ba090c67f9581108a4d84425923f261e1eac9eb95431b7a3bc291fc84526c2560440f924d108616a489c8e8326a60adc3e8923f150a2a0ca688cff107a37247a18d5105f63a8c89c8e83249a4d4c15b8e31107d3a8e4248ea30de21fec29e927927f258029b0d4fd109d4ed69da93612b0233fca7e9330a6c34d8442190491082090cade92d710964124420884d025200dca7383991ed94b5e9b08843209256f4420884d0252090c96b94e91096517490d4f6da092210442684451eda2a0c978903b050a44cca7088c31a8e211c3eb95d8ab7b212cade8feb29fa3d2c7258fa12266213c3a39361108641244208f6d150600dca1793b529fa36ac9b08843108a412442080bf1d6a20faa17d42f26c2210c8248841006e4ed4a7e8dab108a3d2c72580bf1f4244cc42787471bee1fec95482431eda33a45418ced00f2503c94c94b11aa2346c06f856902f21a9468e8e951b9e0d0c88d542fa5e240ec224942f1f8a3e0a7a5cfa129fa213c3a393b50ff64d84421904910822a0c7a588470d921b2cade8dab260621149df817721fe20fa9dfd3b529fa56f46d5884526c2210c8248841109e00dc7d08f9122661d1c6fb92a91eda2a0c81193bf207556f67d08f91017e4f9cade83ab107d3d2e05f8f4b27ce36127a5d3b529fa36ac4228fa12266213c3a38df70ff64aa49b088432092210401b83991e9641244208a85150633b417d9017204236bc9aa4f4ba5e24efea5893b529fa36ac4228fa12266213c3a38df70ff64aa49b08843209221041218f6d19d22a0c9788d511a364a647608179277e0d0c74a4fa1a9fa4ed47f5884f0e8e37dc3fd92a926c2210c824884104863db46748a831f4211247a5884b017e0e648c694eb056a4ecc94d94fd109e4d844218feb10960e6405f87471f421efc7a59049108211249da8df70ff64aa41218a851506186c3108f6d19d253ac15a93b323c6408c81d94331b564e2c6a880790e5a211488c94cf27063b447d68f3b1a394a6e8f19023207636ac94d8d51108a533c9c18d1b1a3a0d0c6e78f30a31b211c3eb91ef2319347668e8d1704023e748324feb909602fc7f553bf909a1a949df90d6a76b4ed442493611d064d4c89c82b71c6220fa9dac8491eda33a403e93b529fa213c99e81d3038a211440c905d1d6642b41ca884aa82f505c6a490daa67b53f442793611086412442092a9109248e44268741276a01f4121923f1eda33a4759933d2152505c8f193d119da37a46a891b720e6419422495e323663f840ac8f70a76b212418b884aa02f405c14182fb27694f46424936110861d1c9e8933d872a212a9e8d2f1109241244208f6d150600dc14193d1267a450a9b0d361108e569c89c94fd109e493442087510f9e501c8998eec9bef213c0e981c51f4e20644225361ab4e44e442580bf25093bb64258399017e3bb2ad3c84b2b4e) (ReplayFast.packedGroup 5 0x535c2f08e8928260b6a7aec3a722720e644228f5d108200dc126958d1e263a247638ddb05b60b7c14a942523c6543c8484f1390823c4c8e9950f0332066ca5d4d43a52244cc8e590b11086350c89c9513233a2134a3f8bcf16e657245558e5d2bbe2b048fe8e111a42211479f952f27924e54ab79061108229749be8a7119ca33ac925906327ce5254a55884b17e227b47ae937928a652240e28844a91352248df94af1f4e4acc08e8f151dea3104ac58ddf108e2e246eb902d074e52f2948d0b12396544c4219291108e44e48ce884d10960ad49ca956f26fa466cac68399108200dc70b8ddb202a418aa5ec295297a421a948d1cb2ade42c442191392a26467442690612522525486c519ba162210c89c919d109a21041268f130246055c8cd8f08a0c34e5483050b1a9fa42c442291d9038a4a8a8ecc24522714a8e9be90b1108a1f448e591392546176ca89956f108247649a99413006e44cca5688471ad63e44364902305b63bd47d39119296255bc425913925be52ac41f54b1909a52c4a738129211a34cc6839085107d52b641f94ad22714a8e858884522724a8c41f50b1a39644e4a7e82452162378c6e085c70bbe177482495512b3e4b1ca06884c9b8353f44259139073202fc6e0937d2552438c76c52a9a9fa4aa442591390732472caef80bf1b8242c41228e4126fa16a43e89337250a08e48028ed91fe244cc15a82bf241a1ecc42394250a263bbc7568d750d664ef44268789082a42741e38e36a553378c42591390732472ca7e95df017e370485892a9048a39049be85a90fa23e9caa8933723de08e48028ed91fe24f9c89982b5244a483491392c50f66211c7a78f9d284a144c41f92a31de648f478e8ded1e8e3cf46f08e9d1a7e3d526f1c84b22720e648e594fd017e370485892a9048a39049be8de31dd2175caa78ec1221e3b6491392b71f3a54b26e0cdc1109542c6a1591389e2721040918f12a397472c42690b12271472e8e5884727fe21228e5d1cb108653f49c1884122724044a159337a2724cdc42551cba9fa472c9c188410f8244e42e3884b200e02fca7150079092401c89c8847109602fc7675007a2722124423884b017e231c803538390924e0c18b884aa707212c89c938324223f8c89c9383242253f49809197109a33bc4239191227202fcaa88fb9224146468c88842a7070714980d139109201f41cf803726024e0c425530190964c0489c95b310920e7c92a8d4b1d3a20fa980d4fd108a39049a991392b664844126884900fa0e7caa8930119b2336c66e8f8110964adc8f292eb1a9633dc6ed8d172a86343a980c84522720934424807d073e)) (q (ReplayFast.packedGroup 4 0x210c9ec90b0a21f443c425913929fa443c42593b9227153f6a7e81c5017e4aba887c84b221e3b1485888429d8b3b149f388451c824df4a1590669d8b211476281d3221e4cdc8588842a21f4f6489c53e790964f9c8878848a85744e405f824528554f9e9f3910f239550aea1590f6a7cf44e405f93e71d1544e64259139107e34e442193d5255a54cc4244d399a7244e441f884b27aa52e4ac082bd19fe38c442493310f5644e442582bd1a7220fc9ea94b91c62563cac0883d214633fc9f295b7251235dc7e6913910960af469c883f27aa52e471888492b1e560441e8cff2726074ca08884123ae4f3a7e6cfcd1a8934e689c884b057a34e441f92ad10920e4ca884d3990964ab418b8848ab1f20fc42580c9075e33fc89c95812b1e4e4c69c8848a9fb53f4aef52ada9fa4ab29bed4fd26f9443ea7e910ea7cb53f49f24e41a9fa3902998d4fd26614e4ea7e9392a1ef53f487b4ec5a9fa3b12833d4fd20cd577e8588843239644e4aef95132ade21148ce884d272a4a448998d432522472c85888432272544c8ce884d272a55bc8308841006e4df43e78f750bc23c549268f651f4e461c8f18db69a87211c6a193b5202a44e26a1cd43252244cc8e590b1108644e4a89919d109a4e54ab79061108200dcaef937d10960e647ae87cf1eea) (ReplayFast.packedGroup 0 0x1139221e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88004001000000000004000000004000000008020000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88004001000000000004000000004000000008020000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88004001000000000004000000004000000008020000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 77, 87, 122, 158, 204, 218, 231, 235] 0x88004001000000000004000000004000000008020000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
