import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23a472869)) (.fork (leaf 0xf61cc3583b) (leaf 0x145683286))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdedb624c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e440879)) (.fork (leaf 0x1be2844f81f) (leaf 0x2b3))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x110e1a432)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023e478881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf8dea25a)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc2d7e23c)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d653278)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744888d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1298a2)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xb1d5c2b6)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11de34270)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x150870))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x105e04406)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xd1d9c244)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x139e6c280)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(prev h 0 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 39 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xe3dc024e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1da3ac568ab)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1368bc)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xff5f73ec)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xc9d8c240)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13466127c)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14224447889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xf0dda256)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb9d6c236)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x125643484)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744a81d) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1338b6)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xd8daa248)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x13f677282)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2022043f87d) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe0dba372)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3545a895)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x5602c)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xfbdf03de)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc658523e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x13165b27a)) (leaf 0x2023846e8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11318d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xecdd2254)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xb5d64234)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x121e3c272)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10960b414)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13be704de)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 36 7 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe65c5388)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c668cb)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1378be)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14620c11803)) (.fork (leaf 0x1722644a889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x102dfe260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xcdd94242)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x13766727e)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1a22c448889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11d88a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12964b276)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xb215c2a853)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10e615266)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b124a)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14267d284)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de3b47586b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x146685286))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdfdb836e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3345688d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x111e1c436)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x160eba572))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xfadee25c)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12f65727a)) (leaf 0x1be36c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744680d) (leaf 0x1478de))) (.fork (.fork (leaf 0xae15429843) (leaf 0xeadce252)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x11a804)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11fe38270)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x132834)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x123816)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13ae6e4da)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 16 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19224444809) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x128820)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba354668c5)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x117e2826c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1308b0)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcbd9031e)) (leaf 0x1101b1)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13f84e)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16224446889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12c828)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xbcd722e2)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13b846)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xde19c27847)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15587a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10d613266)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x12589a)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14167b284)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1f63ac718ab)) (.fork (leaf 0x12622c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe2dbe24e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f636c5d89b)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x114e22442)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x6604c)) (.fork (leaf 0x16e27c4c897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc7d8830e)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13365f27c)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3945a875)) (.fork (leaf 0x19e27c4888f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xeedd63aa)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb7d68236)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13a844)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xde19c17827)) (.fork (leaf 0x17a2744d895) (leaf 0x153876))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10a60d418)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x124818)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13de74282)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 37 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15a2444688b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe75c738c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c728e3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11be3026e)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x15222414809)) (.fork (leaf 0x1b22e44c889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x131832)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x122814)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x13866927e)) (leaf 0x1ea394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1a625449883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12d8aa)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xc0d7a2f2)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13c8c8)) (leaf 0x1141dd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xd219c32863)) (.fork (leaf 0x14227c4d897) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10fe18268)) (leaf 0x1b235469855))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdd5b324a)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1438d6)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 35 1 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec3983b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdf5b736c)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be27c4d897) (leaf 0x2b7))) (.fork (.fork (leaf 0xce19431843) (leaf 0x11161b434)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x5)) (.fork (leaf 0x16a2744c895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12e82c)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc357f2fc)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13d84a)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19a2b44888d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xb2d5e2ba)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11ee36270)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x106e06262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xd259d338)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13a66d4d8)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 13 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13224444809) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe45c124e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x11762726c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2402803004003004)) (.fork (leaf 0x16e27c4b817) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1005f93f0)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0xcad8e240)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x134e6227c)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf1ddc256)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xbbd702de)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x126645274)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xba15426845)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10ce12266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xd9dac248)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1428d4)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x2022043f861) (leaf 0x148689510))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x12789e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee35c5b897)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x114621440)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x5a034)) (.fork (leaf 0x117195) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xfcdf225c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc758723e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13e8cc)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e2444788b) (leaf 0x148860))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeddd4254)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xb6d66234)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x122e3e272)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x109e0c416)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xd5da4346)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1418d2)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13623c45883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe6dc638a)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63ac6d8cb)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11ae2e26e)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x12222408809)) (.fork (leaf 0x1722844c889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xced96242)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x137e6827e)) (leaf 0x10f1e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f63cc758db)) (.fork (leaf 0x12e25449883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf5de4258)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xbfd782ee)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12a64d276)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x134838)) (leaf 0x1141d3))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdcdb224a)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x142e7e284)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 15 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 38 6 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63b47586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144858))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe05b9370)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11361f26a)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x4e01c)) (.fork (leaf 0x16a2744a815) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xfb5ef3dc)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13065927a)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12a824)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xb4d62234)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1398c2)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x108e0a264)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd45a1246)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19226444809) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe5dc4250)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3946a8c5)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x118e2a26c)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644b889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1025fd260)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x121892)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x108a0f) (leaf 0x136e6627e)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16228448889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf3de0258)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbdd742e6)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x128649276)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x10de14266)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xdbdb024a)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x141e7c284)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x18622c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe35bf24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3945a8a5)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x115623444)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x72064)) (.fork (leaf 0x16e27c4b893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xfedf63ea)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x120810)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x133e6027c)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e27c4780f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12b8a6)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb8d6a236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x124e42274)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2844e895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10ae0e41a)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xd7da8248)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13e675282)) (leaf 0x1d239c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2744688b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe7dc838e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb0d5a2b2)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x138840)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xba1340e80d)) (.fork (leaf 0x13e2744d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x140850)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2644a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf7de825a)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11e80c)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12c651278)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4b81f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x10218428821) (leaf 0x110619430)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12681c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x144e82286)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239464869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x145683504))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdf5b724c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023f44087d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11161b268)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023c460881)) (.fork (leaf 0x16a25449815) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf95eb25a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc357f23c)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x12de54278)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2744888d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe95cb252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xb255d2b8)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11e635270)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xba1540e815)) (.fork (leaf 0x13e2744d81b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x106605262)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13a66d280)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18628c41803) (leaf 0x14585a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe3dc037e)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1722dc5a8b3)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x116e2626c)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xffdf83ee)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xca58d240)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1346614c0)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16224447889) (leaf 0x149862))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf15db256)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba56d236)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x125e44274)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x20230440841)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10c611266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xd95ab248)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x142854)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63bc758ab)) (.fork (leaf 0x2022043f879) (leaf 0x148689288))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12781e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17e2dc4f897)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11462126a)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x5702e)) (.fork (leaf 0x114195) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc6d8623e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x10716d) (leaf 0x13e84c)) (leaf 0x2023846e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11718d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xed5d3254)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb6565234)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12263d272)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x109e0c264)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd5da4246)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x141852)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(pinD h 37 0 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13623445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe6dc6250)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c678cb)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11a62d26e)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644a889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xce595242)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1376674cc)) (leaf 0x3c43c8730e41c630851062))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe3ec758db)) (.fork (leaf 0x340580a012223846010) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf55e3258)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbf57723a)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x129e4c276)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10e615428)) (leaf 0x3a43c86b0d41a630849052))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xdc5b1360)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x14267d4f8)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 38 5 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 26 7 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1021f43a83d) (leaf 0x146685508))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe05b924c)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bd))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1358ba)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x87)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xfb5ef25c)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc4d82302)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12fe5827a)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xeb5cf252)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xb4561234)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x139842)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62744d81b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1328b4)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x123896)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13b66f280)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 16 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15226444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1288a0)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da394668c5)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x11862926c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644b889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x101dfc260)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x121812)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13666527e)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1a224446889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c8a8)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbd5732e4)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13b8c6)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x10d613424)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14167b4f4)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14622c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xe2dbe37a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17a2d4568a5)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11562326a)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc8589310)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13365f4bc)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3545a875)) (.fork (leaf 0x19e27c4788b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12b826)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb8569236)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13a8c4)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ba2744d895) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10ae0e264)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x124898)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13de744e6)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 37 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 40 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x114a27)) (.fork (leaf 0x15a2744688b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe7dc8250)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63cc758e3)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11c63126e)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x122894)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x1386694d0)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x110a1f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf75e725a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xc157b2f4)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12be50278)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4d88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x110619268)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdd5b3364)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x144681286)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63bc768eb)) (.fork (leaf 0xf61ac2d83b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdfdb824c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x2b9))) (.fork (.fork (leaf 0xce19431823) (leaf 0x111e1c268)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x85)) (.fork (leaf 0x1aa2744c895) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12e8ac)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xc3d802fe)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13d8ca)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14785e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb355f2bc)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11f637270)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62744d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x107607262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd2d9e33a)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13ae6e280)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 13 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15224444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe45c1380)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a2334648c5)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x11762744c)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x640a813024043084)) (.fork (leaf 0x13225c4a889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x130830)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xcb58f240)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x134e624c2)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14224446889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf25dd256)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbc5712e0)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x126e46274)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xda19426845)) (.fork (leaf 0x13a2544681d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10ce12422)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x12581a)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x140e7a284)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 7 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x2022043f841) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xe25bd24e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14227c4e89b)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x5b036)) (.fork (leaf 0x16e2644b893) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x12f8ae)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc758730c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x132e5e27c)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2444788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xee5d53a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11b806)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12363f272)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x14227c1081f)) (.fork (leaf 0x1422744d895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10a60d264)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xd65a5348)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13d673282)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 37 3 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 3 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe75c7250)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63cc6d8d3)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11b62f26e)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1322240c809)) (.fork (leaf 0x1b22844c889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x103e003fe)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x137e684ce)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16625449883) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x12d82a)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc05792f0)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13c848)) (leaf 0x3b83f0700dd1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x20238440861)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1348b8)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xdcdb2362)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x142e7e4fa)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe0dba24c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x63e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x113e2026a)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x4f01e)) (.fork (leaf 0x1aa2d44a815) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11f88e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x130e5a27a)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x10f18d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12a8a4)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xb5563234)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12163b272)) (leaf 0x1f637c6d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10960b264)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13be70280)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 36 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da394668ad)) (.fork (leaf 0x1922a444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe65c5250)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de39c678c7)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13783e)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x12620c09803)) (.fork (leaf 0x1422644a889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1025fd3f8)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x136e664ca)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1a228448889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf45e1258)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11d80a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x128e4a276)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15687c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10de14426)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb035e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x141e7c4f6)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14624c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xe35bf37c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c5b8a7)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13683c)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x79072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xff5f725e)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x120890)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x133e604be)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x12223c46889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb956b236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x125643274)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ba2844e895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x133836)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xd85a9248)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13ee76282)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023c4688b1)) (.fork (leaf 0x19a2b44688b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x129822)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xb155b2b4)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1388c0)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x105e04262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x1408d0)) (leaf 0x1d239462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023f478881)) (.fork (leaf 0x16a2744a893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf85e925a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11e88c)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x12ce52278)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c440871)) (.fork (leaf 0x17e2844f81f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x110e1a268)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x12689c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x144e82502)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b267418b549d8f3a0c5a94ec59d062d42761ce83169d398e7318a749d83398c5394ebf9cc629c275ece6314dd3aee7318a6c9cc339845334eb99cc2299275bce6114c53ad67308a609d67398452f4e539ca6292a758ce5314913abe7298a469d5b394c5224eab9ca6290a754ce7714753a9e72f89e29d4b397c4f04ea39cbe277a750ce5f13b93a7e73589c09ccb39944d84e9d9cca26ba733ce671345396e73389a09ce3264c7388e5b13093a6e73889809d33222c3244e97910e124274ac88708993a4e44480829d230764316889c9d1f0bd40704e8d84b638b2745c5270a5222aa744c89d0c421fa43e34e879c6e1204375847a9d0b03944474e83969638ec5a64e81949a15545274e7f8baa175c2ec85db1c661b7436f88aa9cfb053c4494e7b91221644483858e9cf326e44dd8e57891a2252728c4a50102225a729ca3f1c722902730ca5b14ba397609088929cb329dc53c8e55826e224a731ca691c8229aa73aca2b145227f446a89fe9cdf284c06c8a149cef39dc5128a13142a39a473b8e6d1cbe289473789d313c627d473b8e5f1cd628947378a27141628344fe89ff13e2278473a89d09cd3279c46989e89cdf285450989c91192272a73bce771cde397c4f28e6d13ae39a44e38e65136e398c72a8e591cba39847298e511a1a342c4a34e519ca22552729ce5312c53986730896c9cbb39744bd4e599cb2262a72ace551335398e73189a89cdf397c7368e6b1cca399c4fc89fb13ce27a44f189d313aa27244e589c31362268c7378e5b1cae260c4c2897f12e636ac4b84e6f932626344c780db1cdd39de72f8e6d1cd6283c50889fd13fe39cc4fa89e313aa39d64e089b9118a26ea739c9ff13fa279c46889e89ce339c44b78e3512e139c672b89729cdf140c4474e5f93b238fc4ed4e6d9cd639a44e24e6b9cd639b472f8e5b1cae26544cb898f130626144bf89731b5225c2736ce67134939ae73289b29cd339a47338e63134d39a673289b49ccf267471e899e9ccb26ac71b89ac9cc7395472f89989cab396472a89889cb3397472c89789cbb398472e896a9cc339847318d0b1a122512731ce5112a5398672989609cbf395472d89869cab396472a89769cb3397472c89689cbb397472f8d091a0e250a72fce5112a13976729895e9cb7395472b89749cab396472a89669cb3396472d8d071a0a250272dce51129d3966729895c9caf39544b28e571cb2340c680893c9cb339444a54e579ca6256272ace551cae3414681893e9caf39444a64e5592b6394e44489569ca322144a44e4f801224140054e4d8012240c0054e4b801224040054e49801223fc0054e47801223dc0054e458012238c0054e43800a22ec0034e41800a22e40034e3f800a22dc0034e3d800a22d40034e3b800222cc0014e39800222c40014e37800222bc0014e35800222b40014e339116221c4534e31911222144524e2f910e222c4514e2d910a22244504e2b8016220c0044e29801622040044e27801621fc0044e25801621f40044e2390d6002a710c8690015387e41f800a9c3b20f40054e1b8f32002a70cc7970015385e3ca800a9c2b1e4c0054e138f22002a708c78f0015383e32e80069c1b196c0034e0b8cb2001a704c657000d381e32a80069c0b194c0034e038ca2001a700c64f000d37fe32680069bfb18440014dfb8c1e000a6fcc60d000537de30580029beb18240014df38ade001a6f8c56d000d37be2b580069bdb15a40034deb8ace001a6f4c565000d379e2b180069bcb15840034de38abe001a6f0c55d000d377e29f80029bbb14f40014ddb8972001a6ecc4b7000d375e25a80069bab12cc0034dd38962001a6e8c4af000d373e25680069b9b12ac0034dcb8952001a6e4c4a7000d371e23c80029b8b11dc0014dc388ea000a6e0c471000d36fe23780069b7b11b40034dbb88d6001a6dcc469000d36de23380069b6b11940034db388c6001a6d8c461000d36be22f80069b5b10d40014dab8866000a6d4c4310005369e003842f00093696003842d0009368e003842b0009368600384290009367e00384270009367600384250009366e00184230001366600184210001365e001841f00013656001841d0001364e001841b0001364600184190001363e00484170015363600484150015362e00484130015362600484110015361e20580089b0b0ecc0044d83876200226c0c3af001135fe17e80089afb07cc0024d7b83e200126bcc1ef000935de0f680049aeb07140004d73838600026b8c1c1001135be0df80089adb06f40044d6b825a00126b4c12b0009359e09480049acb049c0024d63824a00126b0c1230009357e08880009abb043c0004d5b821a00026acc0930009355e04880049aab023c0024d53811a00126a8c08b0009353e04480049a9b021c0024d4b80d600026a4c0690001351e03380009a8b01940004d4380c600126a0c061000934fe02f80049a7b01740024d3b80b6001269cc059000934de02b80049a6b00cc0004d3380620002698c02f000134be01680009a5b00ac0004d2b80520002694c0270001349e0028025000d34960028023000d348e0028021000d3486002801f000d347e002801d000d3476002801b000d346e00080170005346600080150005345e00080130005345600080110005344e000800f00053446000800d0005) (ReplayFast.packedGroup 6 0x92c7c8c3031bb93e3e1eb88a89f1b22344488f2911321da44148f8d098213bc33685170d261a444938e329f1b3e0c4494f859132223433184c10d2613bc28b8ef89ec7224401c889910523d8a7c5c37511513d8e7bc8d3f1a5a34f46958d29006e00ec7a4889300723e0c7b18f8b03663e227c5c88d11223e2c2f988949f17223444c87691126225c4488f371eb23e240d38f8b1f0a226442e88610cca1a4c4378f249f0b17442d788949ec734a46968d3f11263d8c0d98f2d11b23c027b1cd3d1a5634a401b888d00763d2401c88931f0622447b185f311293d8e44688990ed23c8444c878d1ec61da41778f8509823dfa7c5c51b0b2e181a7c4c8931e5a23647804f879e4a1a4a7c2c8991df219943494f599eb222427c1c88f035e03aa7c0c5490a813dfe6e48dd10a213df66608e4919853d8e3b48f629ef723740c84f799a7e34b46948893023e06a47964f7783523c526c3c30907a13a4e33187569eeb30341588c0e9ed7325c64c87f70ff238ca78ece330c3e1c52795c24b07993cfe260888e9ca301fc728888e9edb2f845fa4f7398aa391c62b4f5799ba3d5a7a4cf49113e10147b94f23911e06bc0724f739a5600dc446803911323dcc3b488911e92224c69e8d3f007634b46948e3d1c6a3c8c7af8f6d1e523cfc0d781b3111e39443c384c109de374444b8891113220a479e8665113e3cac79b8f6f1eb63c742e985cb1b8a38bc6fb861b1e321d5c44e889b07e6094418183c69ebf22644488829111a1da433286930d7e17b47af8e331ba213242774f659eca2262795c8991df2198c3494f3f9a5234b469f88931e5a23647804f6986260f1a7b0c8f3079d3cd62e988969e3b226434986bf1e4e3c72791c89911223d2c79181af111d3d266948d2d1a7e3d2444981b31e5a23647804f499a5634a469e8f731e921e1c79a4f1f8c7e38ca79ac891007222644148037111a34ac6948d2d007634fc69e8f7311263d247288f351e661da433286930d4e1a8c78f8f611ed23cfc77c8f2b1ed53db644981a91e5a05ec0c74f638982198c49b87569ed322346e884c109dd3cfe44c8f371e7e3be433186ba9e6b34ac6948d2d1a7e34f47b988931e92037479688d91e013d26449888f035e03927b9c891007222644148f729e733ce46734f579e7233927b9cf731eae224c69f8d2d1a523d240d98f349eaf101444f4f538fce1f944554f4991263d243c68f5301be394401c8899006e223469f803b1a5a34a47ab8f611e6a3da433286931df23cdc795c1a91e553cbe26084ee9bbb0f741e84dfd9bfa37727b9cf490f1200dc446803911321da4448803b10523dcc71e8d2b1a5234b401d8d3f007200dc4468f2f1e923d4c44c828b0ed23d8c06f8891113220a44498e510cca1a4c35f8f691c663dac0d481b31ec23cdc7954f63913e2244414827d0532224c06f8e511a3a34447b18f6d1c663d7c7948f75034e06a40d98f371d26021400c81a31ede06441e68d8703413dd64498d3f1a5a34a479688d91e013dce33686909ee3224c19e833b02a93dbe44b81791ece22527afc8910bda3d7a7b6c48511293d760ed8f5c9e573cac6f58f1c9ed7224c79688d91e013da624288949ecf175c2e94f658d561a8c3494f638c42188c30f889d11360f741364f6189b213742884f5f8aea37a27aec62b113937a6448858d1bd2162a79fcf3f11313d3e7a788909eb722442b985430b153d666f78deb0b113d5e26d84df0a213cde79b88909e973d2c4464f55897a11ea7a9cf49112200e401b803b113222343b48f291e413d461ee83ca9e9f37c46f685889e9b153c7194f4b8ed23ca47904f49918e223a7a3c89307423c027a2c93b103d3d0e64b835d19313d0666883e319a53cfe34f86a90d253cf644c869112621a3a79dc73311553ce66708e4b19c53c7e01b803b00722264448888d0ed23c7c7904f239e462232799cf33111d3cde6f08de30b113cd64498f2d11b23c02797cf2f111e00dc4468e57112200e444c803b0ed23ca47904f338a16245c2864f219e422232798c4c509d93cbe69f8d2d1a52224c0d788931e0223647964f1582da063a791c7691e4617b478a4f2d82b2224a795c8970ba624942e54f298be62252793cdd71bd638ca792c6c10d8622aa78ccf1911313c8e44681931d0a17ec790c4ed122e13aa78fc5f3112937766ee8e2e9e3b224444c85890d2637bc77c4eeb9dd6226a78dc34d11d60d3a78cc6611e2f18643484f15911a1da426484ec9e2707f40fb8e2c9e2338cc77c863d0d713c3e039848f11353c3644e832d0666359c1ac8e309dcb081c7724f0b823e0d1a784c5970b3a3ba2783ce390a8e15cc2a04f058332237c0c94f03855e0aac7184f0182a6224a77fc5e10b3e181a77ec5ef0bea22aa77dc6b5125e1ae277cc6c50d7e38ca77bc40102ea04ec0c74ef59132111436286949de70c0c1e94ef189e22232774c7251dd13bbe3b0875911553bb613182651c593bae70487111dd31ca47194ee789ea2232772c2011c593b8e44b83f100ee05f2770c48509123b4444d4d49912e227c1e38d4902f93b7e07780f11c613b7642d884b079d3b6e1fa83c69db31b8c3728e2e9daf0f1c76ac25f04ba38b2704c89b0e1a38243884ed387c216e2768c88d05b201cc0654ecf84aa094c7164ecd847208ec7184ecb99fe343a741ce8316ad)) (q (ReplayFast.packedGroup 6 0x423e198889ca11b39241da508b82a2224a844ce390a81421e0bf8896a10b08bc44c508384562262840c7c7113941fe3e4889ca0fb163c448507b8b12224283cc591112141de2c58890a0eb1f2c44e50738d222262838c695113141be2dc8894a0db1f0444e506b81c6223a834c0e1111d419e1e4889ea0cb144444750639c6e11ea830c50b111d417e289888ea0b71434447505d8a1e223a727ce4f081d404e1af8365115139a644e882f1f723e8a823c0411132112c4484eaf9d5e411c5198a35145628a473a8e69208e28cc73a8a29145628d428f888f142a2864501901313ce02d44f44e69911a03dc4478a131432280c8098e6593ce13444f45047a08e399450a8a131cd23994509905d208e416c8098a0513d63a847fd8e791d3a396c8078e9b12fa22fc4bf505d9cca284c823888d13fe280c82d90129cd327f45018e692025416e4f3809f13d134a66068d29181d4166105820f1c59415e1fb811f1f7d415605880ad1c59414e3c386630d7141461868e2ca09f393c1ff840ea09b039c447504b8e721cfc455500fa01e2642732ce6514393d067a08cd6a0933d0466a50479cca287a73cce7913793fee7fd89cca08b225c03e81b91ffd410e44d86270ee21c32820c895091240f281fc693113140f644a85d90b7940ee1d18397115140e65de823d177d40de57a85dd15ed40d644a85d70a9a1702819cc0d0e56303a818ce431c6140be5988e73165d40b65818b0515ea2bdc57488e115c140ae5de86c7177d40a639d88aaa04f172444b5025845a2262811c88d01962334064502183d20d4280fc11f069d407644c8231117a08b27d7cfaf08ba223a7f7cef91fde38ca80dc15711254066240848308fe226c44682cd0195405e393872311554056245848f1d53223406988bd019d39be2b985771c5d39ce0d681b7112e180c4474e5f82ee05d47164e6d857e1cac44d4e6b913a0c241c4832c9f7f0e9c7df4e779c6a10da752c8990cca208c34c4ea7912a170448e85bc9ca7225c2ac85d70b99398637586e71c5d398e4478e85118e03aa738c2ad055222a2808d0111ce2398c7308eb114b2394c7538ea51cee39ac7368e5f147628a451e89e71ce639bc4f489e7145628a44dc89bb0176135c4464e6f9382275473789e913ce28ac51489c91396035c27c888e9cdf278c4e889e113ee282c7378a209d4b3a944f88ea91cea281a753cea91cea3a9c5058a231cee28f2738ce59150540465428a949ccf39645404eb19d62399c7328a2320223a9c5064e679472399450e8a13142a28dc51588d7145139968088a09140e39cc809cea313d940467518ea513e53a8e751901120263994733900f1ce1404e73c89bea0233fec4e7500fa01e223c4c6845d131d403e4c68faf131d403659e8e45167d402e5bb8e4316f140265c28681170d401e803888f18920be46235007988e1e3462450059122401444e8cb1106232ca802ccb11eb232ca7a0cf4119a63ee46684f41913a3d046698fc319a13d067a0889e9d3f33bc7268cf0a00733dc7278cf89d4f3a944fb8ea71ff639b44e94ea59d4a400c73c8e9ea0073fec4e84e79937222544dd8e791e1e2232800cb6b03d62da27ffc17d112d3ff62a985b89ff7272472889ca9ff328a4515853b0a6a38ca6b0c893029e35840a94f3d9132111c3b48f3c9fef38cc71f8e309feb22643b48899088e19a43484ff383c6082c0e34ff1913a38146ff87c09fdf187c34c4fed8bb2175c77c4fe39c7607fc7f14feb8da622aa7f4c6b10d7611647ec8e330d9622aa7f3c6bb0d6a381422c8e329fb31b247ec4fe59066208440f4fe3839a071a7f0c4850b853f7e2df88949fbb154c2df4fdb992e0dbc64c4fd98d9e38ca7ebc825103d3f5625f843b086d3f4e3328823103d3f4612186c711313f3e181835d0695378664b83631931379644a8de51bc216ea7e6c89d0f8e24b43e44dcf911e373c6ec850c9f9716dc44a4fc9848a08fc7184fc7981a303c7ba874111353a3612b8e8c9f8b060444b4fc387be3ee444e4fc1879a227a7dfc1e9068d3ef63d287a71c5d3eee2c688909f73216444a4fb7911e143c6e58fb58a3238ca7d9c4f311193ec633a867b1c5d3ebe02a88929f5b0d641ad8e309f5702840518e2c9f530c8418f8e2c9f4f226c388892d0e25372e447850f1b96142a7d2c70d11353e8e3e1889c9f4314dc29c88aa9f3f1fac3f387e50fd238cc29885331155371664b87ed19313e4e39e87431c653d6e48c87569eb30e3c41588989e6f0ef41dc818e9ebf07841ac8f8586a223641a54f5184963d42794c77b0f0a22aa7a5c5a10b3a22aa7b1c59f0b4a22aa696c8791a593d263348e2e9e8333446698f41109a226a694c7350e6238ca696cd2b1a5a00dc01d8039113222446948d3d1e923d8c7bc8875113e3d2c4468f2910521da469f8e3d1c6a224c7c48f8503663d7c79b8f591eb63ddc44b8f931b89370e3d687ab1c5d37167178dc51b86174a7cec26104b213047494f85911a22643b48f849f3719ac3484f99955a2afa7cbc4990b9d3e0e48585149f1b18643894f7981d2223a7b1cd2b1a5a00dc7b180391e9234f469f803b1c7a34a471a8f791f1a223444c889110523ca47ac8f37112e224c3b48f831e963e243018f5b1f2638bc24e8dc50ba53e5638a889a9f27227c1f78f3d11323c6430d889b113a) (ReplayFast.packedGroup 6 0x232c7e251898c3a3e7a828c30b20a1461e0e590c69abb079c8634f919f22227a6afcd5f1aba43d28c2c31b063238b28c1c0b305de0b1a8c0c6870d163e8a8bfcfb907c622728bec03d0272426a8bdc2df0ee2226a8bcc211042638b28bbc64121b945d68ba876505b6226a8bac76b11313a467488629113145ce60d8c1d1eea45c66008be317d945be44d875f1f4945b61ab83e906a145ae44690a5118642828b4c07121a9459e63c8c8c9cf331a461e8e78a2cb304c6135163a236300a8b0cbe918053aae5f48bfca2232f0c5ec5119a0122eb2762cb991759402e5cc8bb2a01b40348054ec395f62c3a75fcafb1629445e8078ae4a23b2b3c5725123959e2baa759ceb3157d396672c8aa0a24b2a2c55051279cb22a6a890ca8b153544a680391291911401e8039121224e31aa803d00718f544868908e79224a30fa890d121224630a2890d11f2242305288fd11b223e2ffa88dd11b223a2faa88dd02f22362f6a817d001205e2f12800d00920022eba804d009222e3afc7618b60a01340245cd5117a22e3b1488c8b26a22f445488b8b10a22b444c88a8afca227403c8898ae6a01f403c8888ad0a01f3acc8078ac09d673acc7558aae9d6739647598a9c9cb33aec72c8a8ca2bf38dc050806f02d601b277fc5ef1c8a3bfa7fbc2450d9a1b5c11f8ff6a2bb181424a515b8c0a114a8acc83b08a13d0641d86329d3f21ec325500590f616a2751c3ad07253b067608ea29ff73b0450c8ffb200a28c275dcec11d763a7c50d4f7d9efa3d02897cf7d225d44b6896912ea2af32546525155992632928a9cc95194545466498ca2a29f31c4642514d98e2320a8a5cc331cb545266058c20a28f302461051459816307a8a1cc09183d45065f08bf6a27f2ee45e7513d97762f3a89dcbbb17a144e67568ba49d072c6c7415137963a3a0a89acaf3160d3ac65788b069d5f2bcc5844eb9958e2b6a808d011156d3a8e50c8eba9d833b0475189ee9d8327ac5024ecb99d23b2a733cce919d944ce8998aa2a02344cc8088aa49d7b3af45475133a266399c7608eb91d5e3ac452b51339d7a2a4a898cebd15213b2e6758eca9e73337c79c4f41999e3d02897cccd1e81412666590489efb32bc7be512d995a3df274dccab1d3544ae6548e9aa25331dc803d12718cd396e6228e5a9d3b310c74e4f7398823dcc8038c4e9ee73dcc62e5127a24a449c61d90071895449e7b98c58a24b3094891cc1122432fec88fcbe7223b2f5c88dcbc1205f2eac800d009172d3ab65b38eac9d6b2d9475a4eb796c63ada805cb5f1d7d4026761900920162d748008b6ca017402c5bd5009a0122e22741cb2d1d053b265958ec89d8f2ca4763500d964a3b12761d1191d864034591902f166540368068b40a2332c3488bcaf9222b2b8c889cacd22232af4807caab1d572a64759ce5915113aee5178ffa9cb3401472c8ebb1d6629445168eaa9cb3396453d5005942e3a7e4f58a009d4325fc750500392fa3a82765cecb20063a7c67a5003a00633f2765cecb200a3a7c6795005a00633ea7becf7d197e401465b4f7d9efa331a74dce9b197a401465a4e9b9efa331272dce5b200e314a72dcf7318c13a7674e900718a13a767b98c5e9cf339e48038c4c9cf33dcc62d4ead9d5a39e48008b749cf3402c5c14eada0122e4275aceb51d5a40045b94eada0162e0275ad009171d3ade75b8eb520022dc275ad00b16fd3ade8048b8c9d7f3afc75b900116dd3ade8058b7c9d7f40245c54e839d063afc8178b3a9d7f40345a44ec99d923afc8178b389d7f40345a34ec79d8e3afc8178b369d7f40345a24ec59d8a3afc8178b349d7f40345a14ebd9d7a3afc7578a551d6d3af672c8a7e9ff73fec75e8eb51d5a294a7fdce5914f93a867508ffb1cf23a7472d8e9b201d443e22490471119443661c8c37221a30dc16d8c38a21b1d9444d510b8f1a0be44474feb8baa17642ed85d71fd218fc71984590d6a3f647f54ed7913e0fbc76b5029981a303c7e390289f3f38ec33986430c2540861f790209fe738ec7f94d87913e0f746c34f51913e092c1ee8f5111be0f427eace351fa93e0671c8f809f431f943f38fa11f3d442671d81cd060a071a883ce3700de093403651059c7204bc08e81129eab38dc7aa4f6f82da3dba6a6c2a311d60a926abcd571a9a0a826accd4f1ab20a82881c2a7118e0a82880c88d09de243c77350ff8322236c0ca50fd912a170448885bea1f7227c1e888df07953dfe7bf888ea1f338fc04a50f7879e227a87ac3c7113d43ce1e8889ea1e3174444b50ef8b9a225a876c5bd112943ae2dd8894a1d3170444a50e78b9e225a872c5cb112d438e7228606a1c3164c44850df84d6226a86ece3b0c25436e7248840a1b31f1444e4e4b9c9621b286bce430cbd3936726840ca1ab033c44650d389da2232868c4eb1119433e277888ca19b38fc25d50cb8e26226a864c70f1135431e71d81c6a18b1c4444d50c39c7a11ca860ce470f3542fe34c8898a17b1a5c44c50bb865a227285cce39022542de134889aa16b09b444d50b384de226a858c273113542be72382fea15b09c444d50ab9c8215c2854ce3700d9429e064888ca14b034c44650a381962232850c0cd1119427e068888ca13b08a444c509b9c6a00d284cc1551125425e1138898a12b390c0fa509386662272848c32f1139))) (q (q (ReplayFast.packedGroup 6 0x409a982c6610cce38ba92ec5b1112944362ec849921dd497e332881ea45f1344260916aa02318747d153039d022a149819010a007318c8d78c649d0322447408894a42b48544494ea191223a848879002a4b7496c44d922f24be2262959cc39186e4acc886925d11314ace959888ca6073af48995301899a127483152ff87360e0297ec19f249641ba7c8c89f07de3e4297dc805100638ca97cc16700963e2297bc2d505ba22a297ac2e3058d355e6ab8d5921494bce72884a305414bc68858783054d471e8e3889ca5df07841559102a5db28ac07b8a28a5d701343c3888ea5d3227444c8621217e383c83652e7859a0b1a972c89d0aa2186c7d152e383d20bac15352e1911e4b7e26684cf1c5d494e44d925311314b767178dc30ab63c1a96dc0c1017a437a96cc8911c5e39bc2a39220a5af36cc6de905aa5ab45d416687569b5736ac6d49060a5a741946d89060a3d3223428c844323d24b4648690cea59f146c28e88aaa3d347a444652cd89163e92965d2c1121a3a5a7dbc88f1c6611647db52c9911e145c24c9064a58f34b4022909aa58b0e741c052c3829a052c1a74f55893a3d5274bc8950bae3a5a960c8950bae15447ef52bf8c8e1f8a7accf5911394af681f8e0720e54aee449805111260e9c08f81331cf94ae62f988909bd741bc6f590eca3ef22542f991f6a56f079486352b5913a07440e58fa310462262959d2b30eea0b6c44c52b38ee6226a958cdbf1b764342957c88f09463cca926c5230a4222aa6e4cdc924994ab60d7888ea447226477c92231c65494644c8ef924a148765ee8bf3180a4872955c8991df238cc31090bea17b42f485f52a987e20f4a6e6cdc91b9a39d2953c383115148ae0d4922a9b9b37346eb905aa54b09ec13c8f84a54732448ab921325433d0c64f529f8c2a437277fceff1f1137266e88dc920b54a766458c9aa5372a9c0b38aa8a53304641ad8f1aa52f2a5c8905295912a17642448e74a52722542f785d521f94a467838e2ea51f2fb47fdcc01182d39d644a90eb123643b27cbc8971df23fb47cb4ec19d8239d47fd528d8a4a4282945d047088e428a944c47d21d5492e9258894a50f2e745d85285954e166c5545283992e201464c4d3da1aa34f48515281981a0aec607527fa422424a93ec34b11d20d3a922c8951122067c922854d1bde41e293dcc7d191549e65658ad2a3ff1b148ff5277835e064a92ace6f24a9374e475834ca49f226c77c8e33249e1aea7c9cc0d1f26303a6edcddb1ba6431293ac8950a9a17bc7ef52739f2a37547d2527183ce0d1a937c61921b949b61d48892a4d70fa41ab834aa4d308341048e2ca4cf116435a52658a8e38ba931c8950bae4912930cc871e8645446478c9f2425497e5ac8f5d16b5497661b917b1871496e5ac8e9116b548461ab9210a4b3189c3e65257833a066c45452558a86422290ed14922e6452c617914d1d3a487291ac5d52469494e30f90bf1c1a3e52928ce331fde187c85ec9092179493e30f8e031f2949366e790c4a38b225c2eb91c4a497154c44852499122067c7ee8894a48f3c3c24590a2a48b22540cf8fdf0a9a2242921ca2b145204040838e30a483079c7c2523f9bda3f7a91bd237111d48f60d8923b874a393a91cce331dd218f43905237835e41a291ac5db115548ce6028c1aa463306c617522f96b2473c5ad522d835e48ae09a818ea40336dc6d7905aa43f224490f9200a45306ac78a52279df238cc31e86baa44b176487552238c4241c2910d0771b7241e290fc91b1f7548768a88c6f2426486e63f9219991e327a90bc647106e1aea736ce6d1c61485665c83a91975484e896912b1e7241247338f571d9548461aa88a8a41f36d46df905aa41b190430d87a521b9482e2ec8e32a41317648665207836222a2902cad315d1480e2d1907aa40341ec83e819f1caa3c128ffc899088a20a48fed03f125241c28fdc48120c547e644c8ef91c66188475251f78a9a41ba8fac35507320d3a8ebc88d1132110c81f91d71b7e24347d951f3888a40fc6e08fbaa3e337cc6f390f0a3df226441191ed8c4e47ae8398dbb217d3c7644d8eeb1dd2122478e51e9888614647d951e7913a208c3ce91a2a3cb127c83151e3911a1dbc22391e1911a122c2f990d2a3bf066c0d38f04a3bb225c1fb811f2089476e7198e0f1c0e41b28ecc85b22fe226a8ebcdbf1b76433a8ead06f1ba63f7a8e9c6d50da222aa8e8c88d0a2e121477851a3913a463c8d15197a32e225a821c89b10ae410a8e7ce9103ae226a8e6c75d0eda3d4a8e5c89d20fe463c6db91c99b7a41ea8e3c551100a41b28e2c55921e1470e312906ca383042c08488a8a37f10f473b51bd911a3e848c78441220146ee30b863721b946e6177809d058d46de24c85df21c946d66ec8ddb21c546ce21f8e76a3630c1c1828e2ca35f1ec418e889ea35b420c4739084a357390478151a99b9a375c83251a7911a121c28b8ef09ecf225c2ac8f66a34b38cc77c863f0d75468e44e907520fe18842a88e32a34341fc7058fa2a33f1d6c3b38f529d2f1544875518b9136462c74b519d8f3e1e84717519b8c3643727f7cfef1131466644d848921da376c8625197893217648cacf35123e439a8c9c6191f3d46263cf9188a323056c0b08f02a31f1fa48c6c7eb1c65462e0398e579cae22327e2c897210e) (ReplayFast.packedGroup 6 0x3dce7b98c1318593ad675a925b1d5a2e9a9f4ceb517454cbe75a8ba09ee73dcc9974e9d98623a729e2c0b727894f9e05a84c3111d4f9605a84d1111d4b8644885f711294d369a680a9032606bc97051db912a227444885531062475483c8fdf1b8237bc8ed53bf9b3e4efa8cec63b23394e666cc9398a333466444a524b833e492c83c510da21a225a990c66126414f8e0cf924b20ed4b2e96588949ba7052c0a68dd325854ad60e792b4a41b19ac90651938dce464a8bec20722f937763d4889f0f3a1ebc6ee889ca03f0fc480f52dd9b364b7295bc319256d4f8610083152439479637891e4a7bf1b347e486d724294d9664b8c991bc24d92864d0c911354f762d6847d092e418a8fed1fd11314f6e182825703ce3f8a8c4c6e723113f0e2028fc310863f029ecd25d1caa17a40c753d7a39e221c3175307a60e2aa2892d13122494f5673985ff1e0945a68b4888ca04f409c44b53d38cfe19f471753d190524af29e7c315062e38b29e6cfa9218d3d6e3ab8f5b0326132c054888ca79730bc74e53bfa77e22729e4c133278f014484d53c5817238b29e1d2bd1c654f0644680a721a94efe8c7855121b14ef6448843b24254eee2a59088a7732274726927ea55305b495453b7a5ba38ba853d09f119e429a9dac30f062238b29c5c895271641ba97ec8950bee154c9c592fca71b4e3444e53b385e20b1a96ecd971b2616ac96e53b1815602bc7164f79911e41344608f78a297452c8a653afa08e42927e8cb9517394e5e9cb8fd111514eb660b93aba65e30ac7b953a98ffa32629d3caa71ec62aa29d2caa702d22aa2791c88f00a63c8a9d1c29317f14e864468ef1120e3eca9cfd10b20994e766f88e32a73734946918a2b1452490c07d888d2636223a918cc0524623a727e8cbbd1fa22efa8ced19d0c2e43729cccfbd0c3a43729cbcbbf177a09049cad02b113139e65de88ef177d45968b28e78a7271bb4125889a9e9319bc7a45391913e419c47a90f6a71f03dc29a888ca3b3476444a5373898a11fc2d69372a71b154c4128fa2a2ff22548bf84e309be3b4c9c5c9231f954e2690880ff020a3eb29c3c891088e17ec83b53859af638c29c1c89715be40dc5748afea62722442239312a7030e741a688eb269d4c5e44689ff262d4dfe895921b9eba486a9becc9f22554dee3c3888ea59b4b3444d5379912a17cc81a5377912a175c73a53758dde1bc471753738de2128483152b784a6072c0fb92b6a6e304f46888207007a4d9a9b7c03d2139404e07980f520263b7a953c387254d40b6582902d15be2ba29b6c197119e063a9b5c88d0be64d8a9b4c0af21354d9e7168fab21354d961b488a8a6c722343b48447219d3e2e05590a89fb7325c64c8fdb1f154d8657a932715ed409644c902511ca420a9afc555112142a603c90a8a6bb025c04c8e2ca6b70b5c454535998364d5e64f8c2f191e3a749aacf5d18fd4d4e47290b2a6a30e741a3534f873a0d3a9a6c4d509a638ba835d069119a41aa748d1750ebe42ca8e7d1cf1d2222629a5c89b2162230c85a4e578a9a38ca787cf0f1cad4d2697d8e3d1c614d1e71e82b71c614d1608e83469f1b226c3af8f8ca68738f471953418c8a437299fc8932132230480d533da39e187486f4d37911a00fc16c909e9a7f34fc69b9098a67745d43af90dea67339cc8784d4f9d0a353c834533797522f1c5e4902b172a3b12706d0bf23d6383471951e5899a479292ed25d02de225a6aad0a31aaa428276dc89f02da3b6a99ac247014e0bac9734fb58a2e3ed2999c88f20ba244c82f512981e603d4454521d8492079c8c350039afa38c2909c8910aa6209483b53179d823aec9768a12a547116c8d94d6d913a186c73450859132425c4769084a16f226c85b88f121bd35c66b88d6d1e0148567208e32a2af455c90a92a2a2af227490a8c9122ae4c5c90952b3a42a4acc8018bcd17be2f1c90e5261a42a4982740d21524253a8695990031d42496c7409128a2974acc8a54e79a0064acc73c50079d02400c9598ea124b6401c6464f73a5663dca898ce812261403692d900ca0133a0492d8ea120122eca75bd25b1d6d44567408ea1222a2c5275ad25b1d6944e692d91389d7b3a0475e4e599d423a0472c51339d0244ca88dcea124b63a0488d8bfca0033a0492d8ea1200144667508e8124b6446288bce811d42445a889ce811d42444a88fcea124b63a0488f502f9d423a0492d902f17b1449e7508e81224d4cc67508e81222a2c3a759ce811d423aca75dce811d423aea760ce811d423b02807ce811d42403c5754eb9a6063ae28b1ce8124b63a848b1512da42a44b27bed2151ef944be90a912e9d37485474d512ba42a44aa8a7d003229d4536801914c9d3b4acc74e4e5ba56630d472d532fa00631b27aed00318dd3a467488f5d11354cb609781331c594cae08f9086a65340b45648ad2a64f179c2f28e32a64b0dfc65353238bb23a9a990c64324dd4326864892921894c7e5de8ff7177d4b363b192cca35b226401e91ac9e1f3c3c44a531d83fe0814716531b9456147c514528f91362f947ba928ea63304d40d48196a62f327c6508dc5190e322a98ac6251c654c4e2f99076a623325c97d8c98a61f3a847408a971d654c368ba82cf0ead4c2e22a84391ced4c2681c8bb117262e72983caa70b3e2242813d0e51246)) (q (ReplayFast.packedGroup 6 0x4a7a6f4c891088e20a46f454cd9ce64db2a64d4c91129532e8948e62a993215ca63c553271548a626484c12452223aa62c67729871e1c3ab4db79b6e3bc2a60ce5f21e945de30e9176a97f4a0471894bd981a0adc60754bba5923eda9a3cc0d181e4a049a38f92a8d322743129468a9533814a5454b98c861adaa5bce3f1c65376e7048ddb1c6552d622d9332a9235244719502f9a5a40ba88cd11922213e763c38f9ca967303415a8c0e9b6336c486854b18fe21fd445554af898e10f486954ad8f56464aa55c53b1c6552a635b890b0d75529e42b92caa94b2fbc6004f558b5a3d5279fd2eb009a3cfc3ab54a38c3a4b32a50c6cd1c65527e37087810ead527644f83d507ca43caa4dcf7517c54c3e2ec85d7246a1b2c7194f579daa3fca824d0491ead399649a87630dc2455aa08c3d507b222a2930d1d910ae42ea8abc4c10f061d5aa3dd47b24b6455c9309410a56751ec8ab53fda7fa51ec9595473a8e639949874ea1a8f64982740d47b1d014ffea398e6527fa4ffc7505007a7fa51cc73293ff200d44469fe9110a01351cc73293ff201144567329473222945069fe91409edb4ff47b64e599cca396288dd3fd1cca51cc9ff911aa2333994a399118a22f3994a399116a2273994a399112a23f4ff4a398e6527fe447a893ce65224d4cc6732947326613ace73294731d653b067328ec09f3351cc7cc500fa8e639948074eb9a8e63ae2981d47326062b1c56e5163a7fa51cc73293ff22c53ce6a3d8f389eaf51ec7ab5499a7fa2f72a4bd47315895256a398ac2a9274ff45ef54918c7e469448586b69f073e0c832548f8f16523622d86b0a81f3a9ca07548b913e0f541f390f2a9134ac47748e331c0e432a817c04321353c9e7048f26a417175c905540fa1da43f48ec940ea00351cc9fe8e6520024444a3e902ea90f48ac71f92fa9c8b39144544ebf9d7e3b1aa42c8252895414677290509a7334e46a08f88a9070bcc7275481864e0d4aa3fc4451c653f1644b811f1f8951f673c8ba8a8f733641fc8cdaa05b2bbc8165191a3223d74738523f9be648faa3cc5dd030a225aa3bc43b24c93c9e8378f2721d951d644d86e10ec64312a39cab924ba2aea994c89715c22bb49945453913e514c87a517ba2f62262a38cd411c6151be60d9456a8db4d54647546b8ce619e4717536f85b24dbaa34c89d0fd241d29b1d2cf0be24d8a735c89d03aa39aaa33cec528cb3b0c806510fa21e22428afc07b049a457aa31c63f0d6d518615288cb054d517e57a818315ed51765158a290a5e516e29688aaa62f38bc9ba90dc9d77399475d93169ccb279c4f48e65016a223aa09cad515d2504a795c3f51e5551669978bb4a8af4f2c9bf54558cd619c4717545391f63f0275dcebb1d824c6c50a545191361d7c7ca544f89461c82a26d3c505d6507aa25c935103d4d168c281e9268944168c29104a89312147e55215856e1cf490a51bf898e46faa23d35f27153f265de8fc9177d51167638aff1625510e5de93df177d51068618e32a87f35a471852ef84964bbaa1ed28f27554bbe78192ef054601d471854398ec650e26f5d03d1bd550ee7d7804f0d6d50e624587169d8f4ffc763500da7fe4032764d3ff1d9144de9ff91369d074ffc7415001a7fe400288cd3ff223140be9ff902ea86f3ebc35b5435913638c478181d32159485690a8e30a867223c04d80f7209950c60ee90c6a85f0b6444d5051a0a250b61c48380a85707ac35d54299f5e014497586b4a84f06a40c754258162013484d542383d240846b18346a633100498c4d4b849e1bb444d4d459a8a352c7ff54218ab639749a888929aa70a9c6a9829ea83f0b2c12382c6a83b40cc5fc5279960640b481b9278a83722547f690fca673223c0298e629ef7064c7bd9338a8334a047c98e3d1f593fbe44c8ef91fde11148fe522b86d60db47185327a64e225298cd319119e48aaa0bcaa70b462aa2a0acbbd0dae2efaa09cb0115924472a08cc7318f94d261b69348a73b48849ce9078a1c343844849078a81f42ec9afd35f1129503678790eaa127390c719534986d64d226b3cd672125502e3c08e92a81304dc7bb54079cba42229adc2e126b5469e8448e5d0ab6224c1d383469d6f223475b8907234d5016448885725f9500e44782f1009e426c05f8e84a803176c87753ff96424b8458f5133a2662a5c54f53fd97aa2f4c12786ed11354fee2f9906e9d0f131474353f9913a154c31393f7a0da24e47d151c3913a215c2ec85d7231e470c71953f58a4a14ac71953f3858e0b4416488a89e170fc478550d9913a4364495907ea7e322ac2ed885121d94fbe7df83a703d223e41a4508b9a72350484550b99cbe4ed485c4f7b9ef6064a9f6c89b0eca43126f5cdeb1c654fae30c8e6121b9439e73981a921cd3ab660b8c1920662fe47554f3b8e5e3cea8a7c24f0dd2226a7eacd951fa93ade75b888ca787433c9e14eb7890e145c7d94f5d82ba05947814fd59cde3f52757c3ef063a3efa89ad1351d5e2bd457b8aed15c2238456f50b188023ea487a51aba76a0f7487d50cfa19e37448694e239f46388c8404e899b7e36d482f4fb9a34622748c78fb9123a215c8408e890c5638cc8d590b0a36f1f5444b8f53231e1f648db4e5b9cb63d728a6ce5b22993b1e7638eb6a26744cc55a4f5d9eba453a92dcf5d1901) (ReplayFast.packedGroup 6 0x22643328f86ab3b026484d559b9f6a4e82accc07b1ffd565e7b69142a3e337ccaae91f09ffb12047fe5595a50a505c7195207834e481a8f9d1f31131564e44e88952992154c42b84891f9a46849ce50d783d6435a8f6d1ed1131561e3939586a7f3215c9fc55918946225a6f7c8950a9a41e46f790fc9e9b122c7fe5469913a463c83f94691e99563e9ce907ea7f3227441793f8ab1b04d42038380ab17057c718533f86d20d8c45455878e463ba42229586a197045408b90b8a1bb07ac86e4ecd9c623b3402482369d9743f483c92211d954a766438f4325393c7678e8ee92195560609c95809ac7358c6b5933ea17b42f444c55898b32405aa11c3ef284541ae4478053037241aa8ded1bd1f42121c9d055879e963eea9d4d3a9192d46a696991a925f54c2e9858e2eaa0f1f943f39506ab0b0fb4a414fff912e0fc408f8ffea657225c1f8932aa52f449494b94949d0b223c6b08e84a68b0fbc9a2558382320d6c93e506b911e0bd48355581826238b2aaccac915a6556444a557f95fe3b22a87d50f1c5955469979550a32b465444b557d9796524aabdcbe31d5555dea3290371129445e44a91172aed55e68158b94aaef40dca32557589823edaab9c8990cc61a8485f5571975240aca6e530f8d924c3aa78d1af29e1391660782b91c8955be6ce8f92a9e30c0ca78538395a64e0a9bdc09b26f5353603c8d4caadb126479a5359a2a22fb47408c0726b155ae3b194c29c1b22542eb85ab0a8a43aa939d2731c1a3e52ab4d2351fbd3a7660b8e9caacf4f147bb549ba9363a72a5ad4b51c5d4ece04e93b2aacb4fa45da556398323a72854ced521513d5e7d48f56aac3088410e9022aabf37bc719555d922a3cd29bdd3e526f5530e26094c2a6f74dec3ab5045912e0fd40b89044aab7482c87e5559a2465492765cdef1dd13ce679c8ecaaaaf4e0ca7b555594564fd4514506791fa419a8bbc7a522ed554e7609120aaa32ed4aa7cbcb292d410e12c9042aa9b223c9fa920b08b2416aaa5d20b21d5552651591c11451410e1f790f4a82b542ca4c94151d8a4d84a32544197265102852d0a5214245ac7879042aa8f301c60d514183d63e1275ac85f1c955106805902b2a153b8e0b98ee29e1b03bc07980f11e1951463af9451219724448654ee3912e06e4771546f980e51ba70ccc9726923262855c55121554d1668b8d132689500e052820d280542e668d8d17217144160ba8d172209385e39b8e170e723864a2053eb8cd2366c9f5519d9b2a36648ce53719a2a344c9b85137a26e3ad2741ce831d6944e689b91389ccf3a0c89c4f399e72399aa49d49322815516a498bf2a92f524c5f85133a266525a764cb191d9152565599494a3ef38248fb5489a912226aa26c1f92899460e20191829f3b1da47ce51aba356227a858d0b1113d4406880888ca2ef1b8c8bb54afa95e2232914d3e524514dbe9b788989e573cac44f4fd59b223f529dfcda3277d4e666ca9398a01b46bc3d9528fa5c20682a86c6eb2a193d5623f8f54a37f19bc8df549ba9364a3aa9bd5372019550e1b883731dbd550680b85e30fe6392aa58d4b119313a1676f8e84a6634cc480654f3a9e6325a763cfff1aa2421aa09caff1d7d5496a929412a22b4454763553f913a208c3138fa2aa7b1e0ca9952178f02485aa47c647291d54ee26284c71c5d54e62fe8eee9f333e648914fa78eca0b647d3553795924cc2a9ac78325be54ce49a87569ff73fec74e553193fe4002722d4b31c8a40a2a4ccbc9293154be7d78f88a9c7100ca714ea1a6aa3a82786c0f5113a0c0ca088f0caa4b549457f4e9983d63a626a1cd43054d511e76e9446aa1328ac5149509248537266e487491b9554b617188a89f4b47641ee8fa49e4f47641ee8f26aa57219c4319528a7e34fc444a5529913e0964a2955279ef64b848765525a06e2b82a91c79d289554869b68f050146397a835d06b111d547e44f816d0806514aa8ed25b191d538e17581f929c552865de8bbf282a528299bc4592665434e3f792ce9b6f36dc8694e79a93239e499b551b9762542aa65d4cb111d54666068c0f056a0ae445453fd975240ac9fe5517848e39c415354a99c1e52a2a8ac1032711544e58b8ec8a70b325c9158c989a87354c6a19384aa232ac4a4a550fa63a3572a86c4812601542e5e39498aa1339049fa55079d16463a980c5ad2601411608d9044a9e753cc64c55058ab21fac2a895038bae42aa82ad055215154067cc8ad4a2233e6488e5215981a303c9409214a8cf519c8884ec39d864034a7fcec528864442a7ecb9f176148563a19214a9f72f1ca4c8beca7fb2ec49fe54f998024eb2a7bcb131d8d400e1538d53200553d60f190c6a43345449aa92191d0153ce1bb83791c6153c67e9889ca9df325ca438c98a9db3a6ca75d1671935526e5f78c011d5a526c60b54e980ea3de2a73c04d013245f2990c7ab264153962a690fc9eaf3d5c71654e384b20b3c05382c6a0d701f483554e190aa214445554df8c4e208c42b8fa2a9bb3b14888518384b20b3c8c154db9c0637fc7ca54d98b5616b471754d78c4a1f328ccd06b111d523e7d8948e9ffb225442b8ffca8f32bd4a3c8af69b7b36f486851f7912a17cc8fb91991c655356447878b09464192a69c07501f20acc87c54d1977a474c5df51018882146488054cf8c76)))) (q (q (q (ReplayFast.packedGroup 6 0x4bfe0fd92feac3b402cb0e564b8c72185c98b56498ec6527ab23d53f0a963982b22caed1605590e44f83ef049643eab20c7fb0ffe22aa85dc829217558fe44f824b1cfd552e44a86210f76552aa0acba92056546ab0ed61d28293e4644f824b1f214f0e44f816d2c5547ce04d93329bd3223444c8769088e37a48f993c2ac7b325ca7783391a75518617282a928c152dea0b94b6ac771d8c24584f6ac7335847814d4b913e410cb1b83ef113643d43b18d4b2a6557de19d95f69ed33da444f5637913e0fbc7b0543f913e3b6c47a8f609afb35f4766518783c6461a6a8c1cb1d1957fe22c95fea657225c08f8d3b26563ffc6a8943eac6358c4449540b8ed2502a75fcebf112136d66da86baac6b224c029963391260474b18c3a71cf958be78790e8ac5b4c9c7e5562b913e0fc47b0560d9c5e3d24b0656298c4238cab13c88f0a3a1dfc83256259f5e49b473e5031a4da39f283ad075123a420269ac5530b2935d66ba8d351c59517ea2f903126c1588e44d8f0326a53c5e3b78f169de70f7477952ff87124bfaac4c38925893ace2c288909d7f111c83b55599aba0c949205297a8e62b2488e8ebb252e556444a8ebf1d6651e49b08e4325353c2678495889cef19fc73b5013a0260d841b39128ac431b1c11f8898ac3f36446c9946b0f021ac2ae9c89b00e2574a6dfc6b91df6450282ecdcb20ba36fc7195599ab32225ab0ed47d2a15586e5d895f5aa1657d45df5613a8f2584ab0cc5250a56488ab0bd3b51c5a3b54b0ac1cd29e93bce1f78ef29ed30fbc7b455e39e6a578c8725613a06e4d8444b8e3d28be38c2a66c89d0f3a4e32adfd5bf299a409aa81c54d2a05584624490cca8e335aca38549189361ca43904f97a32e47147cb9490a16b028c01e90b4ac1f39bc6e1944aa96f4a14a5b929aa0770ff4ac24d8d9e1e42da6c7cd8f1b1a40ecac24fb1906e3ec440f5543aa8644a29c1c16d112a2b249c14e4d833a3932736ce2f0c824c5a694cd291c7a39b2a1fd43f023238c2ac7c891113a154c41295fb1cde563ab06d3752681582e9058894ac1320cc41c9234ac0f011c731558d84065632b02d1d9108a43cab01c89f1cbe419aafed5fd113d413e17b904eac030e541cf88a8abff1b1477d55fd8626100410882131cbe410a933c6c524cd57ee44e8553104a468284fc88d21aa427c82393e2a497209492555f9a65a3dda740c43908ae39da937d30524dd573eaf4931ea2932fb4603914922964544ae78e80ab23223c73981a92b224182afbc33d1cf957d6a8594150d9a2ef2af9d26d0d6157c69d595ef9eea305a8bbc67522ed419e44f90671f814bae7d792eb0d6157b61768e4eaa2f36946d192ed2aaa223a878c54f100a1f32a0fc2ef283d432e8998a851d79403e44d888d11320b643bb51159136093c379550f91223d641c84e95911a411c74a5587ab0e2242adacf492b69564eac988909e3b3c7444d4e8d9d1a543a759ceb3222949566cb92549d673acc80750b59a2a42d2ae4ceb32b9137be6f78890a3e747cc44855d99b365762a47cd91291d56ae3cf95aaa6831e7c9a051f19bce47c2689cd13219553c618994f0a087410c44f537b814e4dea85ccd1321713d8644f8f6121e944260fb9108a1f301c487c555d912e55748784ff384ba3fcaad4ce732b5144166899104a7d736549f54e6d9cda3032a96d52d2a2d57ae6908d1d253557a66938d2325353a8644e8c751d41579e0f08edea8a3514444d55e59e4a3ca477d5441a8822262a8ad5151135578e92e83f9108e43d28ded1bd111957869698e32a87f406c69d943eabbf2094a345431839250c2aeed2212b7957664488e6f1052576286fd1cf21bd39b660792811cd954560e590dea07b40f444a554d8bae55329c4d3892a2a03f47d655db912217cc90955d98a8e4c4a92ac55724a94abe7d792aea07b121481e548f906e523aaebd1cf215957562cd8e329a77406c69d8e7caba70abc8594f8b80de3e2aae8ce5f276248b29e6d3cd1c5944260f29108aa3f227c12c951eab9f327c647935527963dd460d4ffd9ffa225273dc89b0492072c8564f5990623d626f6cdf11bda39ea9a0c61b268147a6446876923d1573644780f505ce4132ad0cedf20265682ae5c88d007e03c485055c9a01e53daae3cc19275557163e681eb06ba3e12ae1cd3d1e054d76447935d1c5a013473155c185ce22a2adfc8970bfe409aaded1d5247e38ca8e0d1c122524ccaaddc8990cc63fba73fc89f07de461487d55a3ab461b6473f4ff3863e3fcaadcce2d1e2642d699693c6a6a7226c9a990b4a4f32b4c9948aef24f1531e44a85f3298d3bc6446848b0ec63bc2adbc7810cee191c35854859caa5212a9ec4c12a7956d671792df236556ce446925722d556c612481e7220543e6157807501de43e2a92c2eb03d2354a807cebb22622a7ca888ad5201e549444a5507911e463ca83845920b939167228c0ca9d3223c07794e8a6632b8499854b1a962325a9fecbf927f956be5c99570ab5b4e4c37483ef21e554fe8d783032a7d56ae321919aab17225424094c8a6a30c4c9a8529b954e2aa4449929b2b1556a6728850920d1569e781934aa8ab51549cc8e2eab4b15ec2bc9072a7f34fe444e55a3a46a1b6c73f55a183be0d42acfc88d0ede111c86850c38b46430a85dc4471f75359e6b390ba9f0f) (ReplayFast.packedGroup 6 0x5a8a7ddc33f068639f26d7d4b72a01586eae7961b250a4442ae7cb9511322ec4b0d950b2b9e44426d9cdb31b5e3eeab67d3d32d9b592c71956cbaa023e62b64cdb31b5e41eaa8dcba92a355b1e1f7830321e55a8e71296a29d931cb4860557f95c22ba444b957f1d9251e45649110a293226c5f29148ad8b12149ce4ebf9d7e2242b61c27b050a41a2b60c3ef27b6530275fc5531d7d5afe66492311f222f8cb5156bd913e0fbc18990f2a92f3b941c04ec3a23a51945ca889929ba573c8004d7b981a303c9408d7b0e861cf47615613ac26519a984d54f2612525ab5dc6431b6956de41b95b69ebf0c0c7af56b9a7364a6ab5bc3e707ae43eab5ad645159649e2754cf0f09d23aa2b30d1d910ae2124b30538f911a4e3c24290d0ad674484888946517525374b399000ad6304d49625537a8ca51e4a9b500b973e402ab57ce730bfe063ab56c20702725622b55cee52b1157be37686e921e93ab675695eead530d2447e834ca4ef026c93b5055a3b241529cacc97100232627e4cfc927295a9eabe947d29255a96aa99110ad47553ca4b947da8fa2ec2b50d0b51c593c5e97085eb03213d2644c8f491e2e38baa8fc89f07ea547ab4fc40106120e02b4ec6e927263da2b4dc89d0aa6214c41693f69cd74d7c2a9889d07ba39aa75fc891105e3afab03c88f01e2581a85fc6ad0d4a42faa4ace5521313aee75d9495152e4482b4cc0b3035e063ab4acac92d2a2252b4bca972aa55a56a2294f7206e2b848884ec3ac263b0a7ebd45321ea22748d78fd6ad2747644248fc0ad2337bc8ea94d79c66463ca6b568f9e0642cab46c89300a606bc6b0568b911e284c98d9126ad132a1476055d9950a447292cc82f24b152362cd907ca8d73644a35948cad03448c9944e8f80a63a3a987d30f241556c6ad8919120363c0408c80471e0556c644995b1220638b41a29680accf227c125966707b643ca8cdc8950916215ca635305a60a466a848c899088e1da481f508fa11e239c8484d8f95d255fa760cec1292a2a5caa94e2b950a449289eceb922795a1e9819123226a5914b434e59a8be3962a4bcbcd292d55165e69544a9272f34a49513b979655129f4d3e9227538969f48bb6a65f4cbc89d4ec996023b22a7bcb0129ed432e8658ad6a26744cc56b5123a2662b62981d133260551cea399122a23b51cc88e5125a8e62b5275dcebb224944c675d91309d833b04892564bac9638baaa5c7b92a95354668c8d509c4f389c7128e2b11323c9433190bcacd3366cb345589860256226c4cd891b1d4bae02892ea9cdb51ac736526f9b3649bab0bcf132c2d3d367a68894a03f407c44b4fb39f66224aa91c8372a453c5e78b8898ac2b07dcb0a4ef384963bca827c1b5209d56460d79590a16b07f485a52559b364952853d0a711193e0e7c1888eacf3126cb3c4f9b9f36226268bc25b1a2d4b46968888ca91f364ca474d979b2e5762ad5c6612b5547c68f888969a2704bc68954df8aa6537a741c4450d1a1a2478e53418cd21bbc9a0513da26a44f286ad0cb1616435456c8e832a262b2493c5687aa263a0a89ed13d1d055a0e865930315922b5c89a96831ccd3f5633d8fd4ad0b00f40999425840a5092b41c8771615517e76091309fab116c7ea5645912e2b7c81b9644a8f351e4af5941728bd42c676a90b0a1ab4c0c56c9134a30f09248c35577ab324612889d1132aed51de44688950be6122c8f0947720dd56bead78898a2f72ea45d88e789d4328ac2978a28a46331d48a2914b24623a82870d0e111213aa64468ea922f643526d8cdaf1b614cc6222903eaaef55dc99853ff8a0a140c3585007a00e4ffc64e5681809a39f2756d1611d5959fe942941724a13ca67928f290d75438e2f890e2acfb1a041018756a03f224c0d4816d026a407a6f9cde71be63cd2ad3c89b0496569ab3dd04720ed593e44e88572c9d5306a60889eabdf2f9444d91612bdd36d66da86b0acf312242ec87292199545644a84892991453e64b8c9910060daca5b88909cf339e4a855393a726453c44f4ec5a7ca13240c75499aa165264a3e8ec49c9f0bec1d18e4ea85f50bca8a56778f3a3f5aa27c865289d488e44c882f2445415642490669d271e1c7494d179a32345c82a4fb380a63d1a968d2d11f65407e4498897073a407ab3ac4091e7159ce5158a2927364e3ca215671981a1cec6074fdd912a17cc7ee535387820eec9a9566f82822a5c5539656a27b49e4a89561f959249e27cdc8230c363e6aa13d32d284d4cae8858787233135de8ec8849272156161d595849e17346c68a889f06323b5a98bc645262d407e449901f1e1635dc9954da99b52587a7c5c24b1c5a397c7c5513ba27644f4a3e8bb4a5df0fbc977566d959249e2b35c3ed299559a63c3864328d61ac2890cebb2241599e1f78e71220559963329226acc7226c03882bd05aa42b2af3d01327023e1408c95e6acc3590c44d565f9dbe404c0f08f84acbb03bc03a80ec9a43349c69095a71135596e44e86210fd241d2b2cd37528154e0e585938329ed595e54f9510acab4e0c7645075a0ea2272b29c4c113fd594610090c6a6df2264103936e9e5f22347da8f2ea7ef4fdc44e564f913a1e7c8084f9591361b847ca53d19132111c9e85345874e4d12b26cfbd2bf53d4644f83ef06063d426f4c8990cda224444c88291bd1)) (q (ReplayFast.packedGroup 6 0x5c6e71d80c525c22244412855311364dccb8d8899285e39bc76984e727c546e644d8f7517ca51945cf917b17da551c8a69151225a3ce4824912b193e51b49e58e9d1846458416691b9263a56ba9b2c88f26ca53a49c2571b912220942a98d9726e64e1c2bb96feae33226c68cc133025e223c0d7809b07de3e2c68c831903ce58fc92083db29e6398c80982f707fa48f2a79c14702920d1a91dc2f7247548668a68e9d24313f6e7ed94f329d30b9ca744f799136223c0d7809b1cc63de402691aaae2f21e4b8b56eb9d822b4c44b8adf2aae40dc88e96eaae2f226c43a8f90a1bf031c06290df1e7940f644c9091207a3be2b8ad15121c1363e63a8d8eae2727fc44792ed142a2fbc56496b2aa835384aa088aaa62f370c98b5685ad0a5b02b88c3a7111e5bb417a94e91f595c3e63a91471d56452cae38d8ea8df51bc8245709a25a5c22b86d0491e715c2e5428ec09e233ebc788529d98fa44bc94e8f391d3641226c7cc7d1b1d5b9e8a1923322965b9a870d12d1e13327cb84d7091e71561e44895870a9a3c24870537fa25a4f2c9bf8f38a6fb4df48245709a25641229bfd37f209149f679c9457a466515c82452519fde49444048db49b1f31d444e9429254244ac8248f391efa36267a193549c4f31f4a145153975244fcabc932e9bfb37f48374f73982e3dca92dd25b22a5354692d8c90a6ab4d548a95429a6aa3242ac0cc071839451e60291469d63301460e5303a6063ac275cceb91d6144d69819134a25b3324896512f999244ba824ccc92091418e7879062ab6356c44494d119a2a3444ac088372852426ab14c3dd2c515afeb5f889ca30f3c4c8c356d39f9a5b4a98bd3171c5d357e6af889ea153344485453059b324c1268dcd1b1aa15c063399700ae075c0c44e5057a0ae224ab6ad6d5112555b6ab68896ad6f092cb5b56c7ad8e227aa35cd9328d538a67148e26acd33664b3452ff86024bfa6c5cd8b1b1149be6cc926ea11f423c44e5473a24a51ca85acd1121694c2698496e8a24b3aec89251d3a3a6425a85dd0bb11215be6180839d2df148c641b925ea273332444b903715be4c0c75891232c8a44e489f8f6d2462553ca2c8d8f15922b4a8e2c89710ca4712a88c43f276d4b063af92c12d8d396672c9510ab43404c1d395a1023249f2b83cf6d22895c160269184aaff22645c9957eaabf4384910955eae071894401906c9bdf48848ea8def1c655c063c086410d795526aa483612485393e1f581bb1c9d5bfe9ba920d1c5d500644b885f2801597e1f7965f267156760298139041e5672b7ec75b2179480e448844524054726448844523913b8e44b811f1dc54d662a590eaad672ea45ca96b311313ab68098e629d8751948a79110ada75b4c83f5159a2b23a52b59d6b3250a3b0a9d5cdc120f5363e44b8adf206e363a959cc75113a332444f8bef180e306c9e59355256631f49d58ead1f222f8a8a4d02b17525164abe8c87113a3d0c63a8cc9173a5054a3e914920664d647c88be2adf700f47685187a30e5a828b4c6b312661adaac6c2032b1a4bd4b004d599ab245a2b48d2212d21597617a80532cb93a3e03c8e8eadf30e24ac655bb913220a4add56f791321994b5e92c19fde476494a569f826a0e84107969e9ef3226c9ae81cf269609ec1428f78a8f3223c03a80fb209936be1579348aa93490c1b39548aaa32e4c44c8ba920565542addc8990ebe56ea7dcc787113a20bc33195ff1f71349e6938daf2aad55fe5ce94149b0f227c1258d86a9d74594a7555a9ab52449cabf94789a473474a2194a11a464b048ec96229c5b3a3c4475057a68a225c82b81a902da0c6495d95991c595bd685a9616a1274a14a0b9092ade72a14890517397f245cca3e8c04ac272fe48a39143180a3dd45f196d0a8fb44eca3e95449af7508c76654bd972a22645d48c0d181e52f46bd873d177a584aa31cef928c638ca959c40525655b0644f840304b20c0cb6056f1a46a39d2b77cc9719324ea470c88010bb2122424c904b219b4934866511997523b0c8159118add32ea4ab296e8a553100c95451b182664cb48d89270abe707acaf956ed86064082b75d4651cf32e7c5d88e789a4b55e488c4d279a4e34947e44d1f9b3a367ca504d1d9a3a347c7e456e9aa9e55e4b685435a86a2262ad4ca851d75424e849929aa2e354348c48e2ea7fb569c0e9929aa8f733245fc8c8728f64ff49d58c73182e3e448b851c5a38a56a472956219efe43aab36d1232cda59529accf6d2da245148a59358abeb27fc446950b2bea2ef45df91112c421b34a849126aadb1764ab656e7a79648666649218adcb4adcb5056e3aafe2ba2b14d1d927ee4b048ea9628adb74dd4b6d5641ac8238cab70d1af0f463d82b6fd0d9234256f2832d3f520c951269269064a64f41fc993944927395a964488a85250a5a92b6ed4652c39357e6af9104a5530c0c95456dba7ba38bab6cd49917d9471644b88652389468e6cf8da3234555fe5429124ad03517cb408891150a4494abf4fe1a4163f82aefc89d0f3a577aa8dc6a30d5e546ab6bc49d232951e65749478adab39040af85a69a8f223c1789269015a351a954c25107ba4aa27f0cfe11c6541a6a8595449a8f351c83456d3a0ea476486f5695973a586aa8dcbbf2a354c26ab29308a8f35114a3c9694ac372e54b0d56d1973a) (ReplayFast.packedGroup 6 0x4d478a88971e0a4b84916817724ba0e7477b971711225af48ec904124c6404c44e8553013606bc09a8f15112e224478292e11dee0e74189922d02ee4974820926320262274ac583ef104a56eca7395d11c764904b818edaa0274144add4edb912239bc4128dee9a3321dc44781af0136346444e830307de48ec76d825d04be4cb4782936d033a05d48098e5e9db7285443b888f150a3b0486a8b0b28be448c04d81af159249e4a8991531a3222747c88be31eda0fbc91d8f43060631d46538c8715a62ea4b8b889125da3b6cb6394531abe225c56f955723b20f6492e8177206e5594b74929529e6477c78292631d5a223c0d7809b2c0e122c06180c51cea4d742ee92411f5a534c9084ead93fe4474a328b9f22f62fb4756889d1f222f8cb748f6d1e8631d46439033228a551cadd914d22a244b479c90492256327ca3693cb2d0a308a756cbf922e6451c600914d22a244b479c90492256327ca368e9d268e54641cc9298a9e7223c0d7809b265a079c92094f31d5944ee89d8fd128f94d96abe96a71fa340ac7e84d1990ee223c04d81af1a323c149b6819d02ea05dc1f7923b26ca097476a83c120254d9650a8877111e2a1404d81af15924bb468c8f1515be5c5c9b6925d11223c149708f4d13fe44745858ec115a6555c44b903728ca2e7c8bd94c92b16215c92485dd28be448c93c95130aa62ea4ab290d522a6545493194a12afa4d941f7888f035e026cb038891104a5c5c42b855304963d4438590f920da4e3491591af1f7a4904854536597c62fb40ce91df2c0e0fbc91d936528fa209465386772cf6215c924889125c2562c412855322ee39bc9f18def1d96189431e8f950eb21d84b04944b1b523ef2b3dcbf922e6451c60095bb2cf615dc2b98e6f1cc23ef430e93991f4607ac6c1567b990e4884b3d8f931d3a396c8a8912d1e7241248958c9f28da547463993ad18465094b605013a6ba01348098f85051e0a2491b4d8386063df687d83291f0942a671a94c09a3321dc4479717013606bc0978d1902ee3b8c0ca94051e1e42a268cc877026604bc4478891104a5c5c42b8553194e321c50a8a851d824354585945f2246026c0d78ac924f2544c8a98ba925da4cb48c28ed51e1639fc1f78d1903ce490476d925d27062f8ca798329112e2b7c94a8f6d2dd2398c6399037233603bc4ff8e19269244748369465239e189c5cf917b11322e545f68e8d2886308ca6e91612b024f2ca368c9f2256412479c8f7d22aa45348a290332c25413e1cf904eae2f21d4b8b8877111e026c44d81af1dee10049168177026a3c146c1903c9ef3223c04d82e901ea3c8a6c1d059111e014c1d0819d080204d40d7809b2672561417a80bf2b3a4d9c7d481e307025adc11b8d83299540f643b9717111e026c200922d02ee06bc09a8f051dee226c81e889d07ba092c7bc80bd017e4b6c0e796c2a86b4eb46c7503dae2e21dc447809b11361004916903d286a22629d5cdbb2755363690595bd1d4e47646c6503d913621dc4479717013610049168135112206bc78a903d1e0a497477b81770aa6225c8ef819d25c2100409a9666ad87226c125888f013610049168177035e04d47828ef72ba24d74026909b01820df485996c321e54d0641b889725ba198c97088650f02191c9a08db509425a3c729847d2cc94d0641288370c8e4d04b068e6f1b524f8a81ed7170802226c81e971706260e7443b888f035e026c09a8f05033a1004b0f8e4f2846597a81ecf911139587e43b888f11222094b8b8313073a321c5f28a15150a3b04a2f9123026a1004b0f809b245a595486a938327d23db40d78f15112e40dc44d8ef702ee2b7c92e8f05033a4b848ef8ac925da2c2cb7486771eea581c1258f5107de413cb30914518e64d94931943511322e4c81e8b9d13fe505488e8bed28ca551cab8914d22c2454474e946d193e44bcb3a90491d36326c6458c7d275a308c16682ef22f20b1aa1ad4e727c2397ab47d0351d4e17649135719a5c2498c8ea9226a0a3539c828571790ea5c5c44e8877111e224404d97192d1e1e7441b948510f23ddab47c88f11365c6443b809b1a3221e47bb571990ee223c4489717113a154c0d7809b112e5c64b479607267250d444e8891104a04dca9154359e0a02f40608879035e026c78292e12cba226c1258053112220949b6925d074e3584a1a95f71f12590c9019628ad1f5c5c44e97190f3a223c44b8891104a226c0d7809b106e548ca42887110e621e49ec95b1849621dc0d7936d02ee05d404d8f05033a4b848ef8677112220942a983ef2b6256dc90b8faf2d924c3cafb96612491599e1258891104a06bc1f795b12b6e3ebcb6495f72c52590aad8d23b2b620e641a0833b2ccd5c6644d8877111e06bc04d971900a60e9cb4783fd07f6092c1f78d1905ea4ce4ad08f05017a03041db90b7216635e4742568fae320e9c44d8877111e06bc04d8e4f2c0e092c1f781e91a324ce4782936d017a03040ce90132b420d241dd81192d1d5c6643c8be510ee2c2c50a945f111e2a1476091232c8a544c5d481af01365c647828ac915a6555c984968722a63db444d8f75228a0fbc1259607033a477c6438897206e2b7cb8b8c73113a329c976936d1abe48ec92e817726ca46e488e89ff01864d7418c81e724825c6c881966706c23c0ab4acb952d29))) (q (q (ReplayFast.packedGroup 6 0x4f7c78292e126da49747a28c75113a21d4653817502ee460c6118f15112e539450a8a851d824354585945f22462b2493c951322a62ea456995572aca4d9456f96071cbe38ec9138bf9233221dc585888f035e2244542971701362b2468c93df26da05d46538f0525c249747a28a151d822b4c78a955702ee4354a2f912324f2544c8a98ba92aca4d9444b8adf29ca21d472f8e3b244e2fe444e93b518ea460c611903725da4254448887310e220a49708f45113a073471d867729ca4e1c82091bf26be07ac930821f218d410682088371122122c06190bb1cea398c2ed85d51f5e57942d09462a12b27fcb75911d227651945cf914722e6452c9e5888f10ee19dc68c8837112220a440f887310e22c2c0d78a852e2e026c56493df26da05d46538f0525c249747a28a151d822b4c78a955702ee4354a2f912324f2544c8a98ba92aca4d9444b8adf29ca21d472f8e3b244e2fe444e91831846581c9768d8f0fc242544488fc7242a59c46d98f4b22d236ec90f5095a75a30048df89ff2dd62fb45f183dd23f546665ca8b9d2c262ec48a59199212a5b1a90bce610cee20dc32388650f02485ca488db5247238cc2508e07262d46fe41488370cee030c7318faf22d21ac48df8ef90e9a1d3c9ee960e9e8b19dc41b96771ffa462473753dfa7be224468c8135026e20dc09781331daa19dcb3b889d10ea0fbca29537faaca2e74b098bb12296542c8a8917326fd3f6e7ed888ea7bf346443b8135111e224409b8837013604bc0998ed50cee59dc63a889d194e06bcb038a15150a3b0486a8b0b28be448c56492792a26454c5d4971725da49749c1816d2aca4d9444b8adf206e4f7c44c8b932afe40ac414913b1e8a21c44398dad1b3e4a142a6921525264c4c8a289ff223a5194ad78bef2a8e453488d8865242e1b043619540a2372fe46008e9d1b1e3dcc54b911a9b5b226441492c0a923191c3c09490a7bf21dc0998e5f1c7605b444b8a15111e2a1476090d51616517c891809b035e2b2493c951322a62ea49c1956526ca05dc92e8d19026a224409b8837025e19dcb3b8c75113a329cb03971725da073443a93df17f2460c6118dad1b3e539490a85f3228627fc8a596eb227648cc9e58d8f2af64eb26d6c877111e04bc0bb918318462c2c0d78891150a5c5c5648d19026604d46538137106e3b5433b967724ba2854760938302da4354a2f912324f2544c8a98ba92aca4d9472f8e3b113a073443a93df17f2225c81b93b515be31d49768dad0be627fcb75911d227651948a38b9f229645cc9e58d8f1aba471443b8133026a329c0978ed51a32223c4488137106e19dcb3b8875161606bc54297171592497450a8ec1270605b40bb90d528be448c93c951322a62ea4ab293651cbe38ec44e81cd27be2fe48c18c2325da36b42f989ff2dd631d489d91472296225c81b8adf223a51945cf9173279635740c493b50bde17d4ab08ca710ea20dcb3b8d8f113a07345d4954310521f8440f5543972a1f84a258fe51eb221cc81493ad2a863002ab0c8732ac235cc787874d0d761b043618fed29c239d26b9c89d039a06bc04d8d732ac2087c10e82211e1e42847a883ef247639fc786910323b2392486487411e5147165ca94bd18022fbc8e294dd042e2ef2abdcc0117da3d445f154bda75a571c7ba94bd2af5471644e8ba92a85357644e8177276a397c0e68d5caa872fb45f78be329ba0f746b3931e9b5b21dc0998d19026a223c4488137106e026c0978ed50cee59dc44e8177276a21d4a458e5f039a05b444b92dd031249740d797171b5a20a4aa1887110e61d44730874d238a3a048d986bb234a4c3c7d784892082503cb02838d071659aaaa1c891111e21d441b809b0cee59dc44e81cd1c761d7c414887110e64714aa1889d111e087c10e8221248e503c2ec8fed0d6e3ebc6d98e631c66390c30f8edf1f4a359aaa1d0c72656122482085d921d24764a07935f21e60e341c5908f07da550a6d6c877111e04bc0bb918318462c2c0d78891150a5c5c04d8ac91a3204cc09a8ca7026e20dc76a86772cee497450a8ec1270605b486a945f224649e4a899153175255949b28e5f1c7622740e6887527be2fe456f889718ea581c5ca8b9d2c262ec48a59199212a47ea8cccba917622fe45428891181a303c9408f75242a1d0c8498be31a3e553ca85917317da4f2c600970f297a444454b9552a12b22748ec83dd20822f8ca50954f2a1648cca88cbed286b4f2c6009434a3f75b1c44e504d906e1f8440f5543852a0a74aa1904ca657224441488371df21aec35b874f1f5e36cc9958e331ca2187c8fd95110d35460e98e9182a38b22440f5863f218e087c10e8221248e503c2ed85d5241611146d9921f0b4257929efc88f15be225c44e809b0cee191c43286e10f0256dc90b94911f5e398c07793df244e39048e28edf052e09fc1ac9094a44f191c447878110ca1b84a48809b2b6e3ebc73180ef2126510c41b8ed50cee36d4819889d206e2854760945f224649e4a898ba92aca31d49769239244e39442508b9523324edc5ce82ef053636b45d88c2323562a5cb24950b2a8a2f8c4ff9713228a447caa391632296558c7b98d8ea9cb175ca724d1990ea21dc44781af0136346477b8135245a0c4c7828177033a404c1df923b04ba579c9ae501390ee223c0d7809b1a32) (ReplayFast.packedGroup 6 0x1e748f7951529ad4bb65c98b0b142a2a147608ac915a6555c5ce903715be4bb499c80c313fe4474a32944128be448cb2295131c4a500c6119687265e5a9cb2e960727f221d407b8ca7297e59e4add54bf97f2584c8b993cb1cb6363c1d383031f5a07a41f78f5106a62f8c08c8bed297e53e2918c877111e435483593f7013606bcb88889128625c5c44c93f90cda21d471680791ca204d409b8133276a224444c882924623b5444c93f9112e1f7c76b925d1ca64b029fbc88f21aa21dc04d81af1c5a01e4835889728625c5c44890b527ee10047f98f0525c2562c44790d5035e026c44894311c5a01e485a93f708023fcc02996332c2d562e44e855310ae20943ce95152b16593cac74ff3825e585c44e88370f3a52129fbc87721aa42d4447809b035e38b403c906b112e50c4b8b88912e22585cb50889d1c76154c42b88250f3a20dc9fb91cf1fe65214a258f0527b24b84b485711825e05d49b656919122562c73796909bdb22442f98ded24423f82a18d431113243541d39717111e22440d7809b1052581cb2e9711113a154c42b86272a7e41b491590209ddb5374959540382ea223c02981af01360bc4a018eed1a8e3c8c06093b2a863435485a83a7111e06bc04d82f52cba38b40f4934500f23b54b5091851e2650c46bd50d5880a43529f8caa715524c1c2d293f0a1ab2ea4b8b8a1528be21dc4478a851d82448c44881af01364bb458590d5159249e4569951322a63464b0393df23be3c1478a936d25c2067444b8adf2aae49740ba8177206e55949b294e51ffa22645c9957f27f21d7c5ce913b0cda47b463a925117f2584c8b9914d2dee0f1447a825904ba092c8278c2326ba2f8c7ed93cb01862fb49aa89ff18024474a3295af1d56571c63e95bb1aa24a846ce912f242a59d48b294ed2091494632388650dc21e04a489250a3db2264a8a882f23da4aaab7bc877111e2244b8b8ffd113244ec0d793df26da026c78a875f1e0a4b8444b925d29ca20a443a96f6a27721dc5858a15111e2a14760809b035e2b2456993df1e2a555ca2f912324f2544c5d495651ffa55fc89d971711321d7c4488d191e0a4b8444b936d24ba539486a915326ca05d4b038ca725ba19b44148fef1b3a545494a921518ea212c8a28f3704b2092c76a8c2317c638d48a58bed242e551c5fc94349e6f22649fc88970ebe19b44148fef252a476442596c69ffb21dc44788912e2e026c0d793df1e0a4b8478a889726da4974a728a15150a3b0486a8b0b28be448c56492792a26454c5d48ad32aae55949b2903702ee05d456f96071a324bb48c18c231ffa0f1479b825d04963b541e0935d17c638d4a73804d007a030cb748ca71e8a4d9c4ff92dd18ea5bac88e921717da51945fc8b9f228e30048b9914b2796363c9d694bd297e086410f8d669ffb3ff49138877111e06bc9ef936d02ee539c7d48d1902ea3b9441b95d101363c140ce971711224fe482881cd10ea0e541cf93cd2916532c894925703d63ebc17395cd05ae45a414090ae9ffb489c4478877035e4f7c9b6817529ce574471d81771a3220dc92e809b1e2a225c782819d25c2477cb8b88910cee21d47fe888f29ce3ea4772838920a20734a458395073e4f3480e9601299607ac12094369ffb227442b879d2a2a3ff4ac756919122154c42b879d104a5a42857c6c7215d489e43b888f035e4f7c9b6817502ee460c61188912e2e026c78292e11e2a225c92e94e5142a2a1476090d51616517c8918ac924f2544c8a98ba915a6555cab29365206e2b7c68c92ed194e21d496e8f45113a31d491385771cc2485c54b8bf92b9e3454026803d26ba4d9c06189ff2dd6447489d9465228e2e7c8a591732796363cb59875f2642086410f93b709020c0c8fd55cf942a21dc4478a851122489c54b95532e2e34640d7809b27be3c5444b8f0525c24db492e94e525ba15dc90b8bf91cc23d1463a867710ea329c0ba81772306308c76090d51616517c8918ac924f2544c8a98ba915a6555cab29365206e2b7c9768e5f1c764edcae78877111e06bc9ef936d02ea05dc8c18c232e2e346404d8f15112e224478292e124ba539496e92270aee485c58592ed150a2ea456486771cc2285454b95531cbe38ec9db875f28f23b04a2f912324f2544c56995572aca40dc56f963b13fe4474a328b9f22e64f2c2408f45113a07349da8875194e43548a993651aba087c8fd55cf972a2e74b0995cf229645cc9e58d8f2d6627fc3b180c3098a3a1c3ab8e51273d5ace88e96b3294a52f2b1dc447098a3a1c3ab963b1ca2442ca1951fba81e3b04a2f9123159249e4a898ba92aca44ec5fc889d29ca40dc97691fb23b20f745f18ddb17da505c60091192e1d51e644b9037142a3b04569955715be5bac73c89ff28ca111c26291110eae4f74b1d910b28f2424a913c877111e2244b8b809b035e34649ef8f0525c24db492e8f4518ea227478a889725ba21d4653817502ee460c61194e5142a2a1476090d51616517c8918ac924f2544c8a98ba915a6555cab29365206e2b7c97692271c6a3454026803d26ba4d9c06189ff2dd64474a328b9f2af6224444b92dd1cc23d1444e8677106e53943af88292642086410f83032c1e1204a0785d9209a4caaabdcb95242e2fe48b99613229a4f2c6c7957b2979489e43b888f11225c5c04d81af1a32)) (q (ReplayFast.packedGroup 6 0x92c1f790f31ada029c336816d112e4974a18970d27aa49dc82dc787113220942a9816d112e49743aa874b2c42416c6f38ef9266238ca82dc16d112e49749dd8e2f093a4b4c82d56218bb2588299fd40d1136237c7c8889d2cc25c5c99f88192862226490687a725be05b444b84a3014e19b444d82cd24ba37ac7de96db26e6418c84f533f9136092c1f788df267e53040f3940d1f222274b3090f32e2e154c95a90c72bfa52ec2bb8f64a67f21dc053940d23be226c12588df07de43cc1ed8f91113a5984b8b82cd104a154c71a933f1c6a226444e920d02da225ca1884a324ba1e9c7de92df2db64dcc8318819213d4cfe83f94bb2bfa0b1c97a82ed052e4cfc7c2509f90ee05b444b943109461e1c44c887111be19b4412855324ba427c7c1889925c2498c924922123f24794b8c4f83a7aa49dc9458f8320fa58646f1cde31edd47963ad9608a977226444e920d02da225ca1884a32cc2226c16688250aa6092c92e83ef1cd241fc8e78f650ae639bc96f96db20c642b4157828326923e127b2c89d0aa6209483f95fb10ee05b444b943109461e1c46f80a7113219b492e881f0eaa1d2cb8693d524ee41848f88f652976411c3aa887702da225ca1884a311be49dc05393d51f06483492e91e524621494852570da5c24884b6f540d97ca21dc0b68897206e2b2456f8eb916165c5c5c98e67113240ac5d4913f1eda226c12588df07de43cc1ed8f91113a5984b5b82cd014e20942a98c731eea05dc92e8c87026a04dc0c4932d194e4c4c54281e713fe3af475d966d27065544abf914517da551c8a6940d07de05dc996924103ce38eca1888df014e226433681371bd622742a98825262606243c3966111360b34125816d112e497425188732e1a1e9c7de92df2db6479483190471a7a4f0497491cf218e42b41618f03247a39041b0922308b24702974c89d1dea471c911570d913a226443880a7104a154c83f88010e965c34974540d97f235646008e9d28da45548968f39209244ac64f8e19270a1764a068d3cae2f226c1668877014e237c7c88c7304963dd45f2816d112e40dc5648adf1d7205dc0ba8c871616538c98e91832e2e2ea4509945f22665914a89913722a63db4841831307760c648c28ca72ba64cb401e92c7152e4d9c9c2962302ee461471a83bb062646bc33b889d104a154c44d824b02da225ca18829704fe4d2c9a991cf03a63c3c8408e3127f248ac08c8e6d2d5215cc6c0562397f2450cb118145154e595c9c196e9246645348a8912d1e7241248958c9f28da3a746008bed1cf251948888a852aa5588e44d8f7517ca21dca71816d159205d40bb91831426517c8999645112e40dc56f8eb91616544c89b91531eda450c5d480a70496237c7828a851d82554c9c196e9246645348a8912d1e7241248958c9f28da3a746008bed273639e44ff9465018a4444af496229b0349b440f508390ee538c33b817511be05dc053889b04965c5c17682cd263a4bd4a1887871f222274412855302da225c92e83ef243a43ccb5b94c12cc24cb41ed803d258e477c9b388a91f5e0e648418d81267e3614b53906ca1073e14952834f258636fc0f581e102323c149758e3125c2498c9248ff700e23fb484190ad23b6473c408938cad4f473c119512f9ed244bca01cca72255535e6078f930dee4ddaa6fd1af0606537c44e51ef91360b3412c8877014e100c1f790ff1de62274b4996e125fa4e34aebcf0f2bad3e9e41483ef21fe3bcc970889d2426154cb4996e1088a10fc7d352eda7a64c2aa45d2dd27a639bc98552a78bfa18044555011913a1e94808559da2964acaac3c891105221c443995869d373a6c89750d5912239bc44e88250aa64b849f18dab29b23ef486a4dd5a5c2498c6ea56b9a2225ae4aec505982da225c251925d1ede5574ab68f071c6616cc9fc964aa0d713349ee53f598e649ea82dd25d1ede55b48fc4deb899e4a8aadac5ad0b565364737845b2b6947fe44c866523fd5c3622286c5207d4ba644c88290cca4ba49058e751fbe3c3c2f7928b1f0d44be897970ca1b715fc86d4dd59c6637546f54fa7a9b25b7aa1ad14b2869349e5d496452a26454ca2c8f6d2286452c8a8912d1e7241248958c9f28da4f2c91996e91a4e553a8bbd19b0aa64a4c42b929522ee50c4a868e6f10e61b8433b84a30f1621dc78293d52b0a56447178fbd24aa3f94719901708b23e9c82d93f5202948c6251878b014e1d5478293d52b224b4c7178fbd24aa38caac2d3d52142491caa68e749ef320dc3ce9485080a4db2716c03d1da24e2ab13ce331d123f9a750ca131d42449c4ff84c12c4d48064ff939aa5af4b5c900907aa7372b7c73c96eb273651928acd54d2141428e85180d50982147ca6a539ba736545c8ac51e5a0324792ac8c78b099e116cac850d5a3aa563a8acd09322214b96a6a92d31efe1384719958f23164b947a7915909253cd6a6c8e2f1bbe3cd29fcc6f126014c2e96f930aae2f0b3cb8b53f79cba49b41a75717a63a0b1aa16c39d1dca50b2a18c40510ee223c44894312e2e4fdc44c93f921aa026c43a81af1c5a01e499c80f31ef25614b8892311e0a02fc83583a120b20c241c0959d254e3b54a45506b90ee223c448971728624354835889727ee026c44c875f0cda06bc9188f0525c24db492e94e525da2264414855310ae) (ReplayFast.packedGroup 6 0x4d3e43b96610aa6226c125816d112e49741f79065026a4d3c8ef8f0506c606c490392f71ce2598c85693491e1e4892b10c8972c4237ccaf055698cee4dec439875b1dfa55a2ae1c49d11364b547aa90632b8642b2832c67710ee5984412816d112e05dc46f925d07de207c936883924e23c6c832932d2a420d8c7239206a0cb20942a9881f1fca49b4b048f1b1fbe200477e5627a66618047454d599ab24d22754c87702da225c0bb88df24ba50c472f932d007a49dc9ea92d320b5460643b943107de49740b688971136092c46f8f91113a154cb3095fb104a41fc9c691cf0cee1e1c0ba81772dca0b64af9940d230239542bb857324ee3aa49f28fab102638ec9208e2f100a12749ee96269d5321dc46f8e5524ee15cc2bb8f9102ea05dcb7294310f0e22742a988252cc241fcafd938d02da225c92e93d51d5205b444b87870cee154c92e8e3b1bea397c01e905b102636d2754d34d1c5e54cc24e93011d5237cc83251819136237c7c8940d04960fbc87996b723020b6444e9661271a473c2a9882520fe57ec1ed816d112e05d492e94312bba4b147db84cd093a4c047aa906327ba42b4157934924823eacb7d8e5e9f6f50c43c386771136237c7c8889d0aa62094b30907f049605b444b817524ba0fbc40f8fe524da20e44388fb727ca026c7d58e3b248249c44008e5d27763fd47174fb797ca21dc44d817502ee5b9446f8f91281a092c1f790f32d6e46045ca9683161605b4564889d104a2a5c86596452a26454c7b68677103e20e47f28ca724ba154cb3095fb20fe57745d494310f0e4e341ed8c2318e6225c6438fb71c7637d472f932d007a477c9ea8f0524ee06c4509939728be416c6cf941708b2595c35c8d9d270637049078fd91b7634d42518efd272a4dfa7dbc89b11be3e4444e88250cee207c41c925d0aa65984afd907f2bba092c1f790f307b65adca0694311f6e4b7c3a490891cba38b27dbc89b10ee237c7c8889d2cc257ec9c6940d04960fbc87996b723024f5c7a08779104a21c492e855320fe577416c94310f0e19dc0b6889702ee54cc7db882510e219dc40f926d0f0e59842a9932d1bda4904938900f1cba38549dd8e2f25da116ca4395cb26653ede9ea92772c4250ac71792551f6e38ccb8b900eabe7226c97092fd2b7a3c3c71e8459215a3c0c1b681191f0a57cc78d52c590ee4974aee82d902da225c0bb817511be04d49f08ee5258a54847d58e5f1bda0e1401e9207210a35fc8504ff588b650ac9269332a0b756f490585f31da243aab8bc4590a524ccaa15ce351d02530497d9240abbb4b84aee518182ea05dcb7294310f0e19dc44e8553104a598483f938d07b649741f78d6d23021a0ca9984cd25be21cc73790892e1a39747169351102a50aa716d43129864dec3c396610aa605b444b817711be0fbc40f8fe524da49c478d8e5f265a0d8c4008e2d1eb6481c7238efca81b1d4c43b88df02ea05dc44d9335281a46bc7c8889d104a0c4c54b91851c6a0c64996824b059a0eecae98ca7014e5c5c44c866d0aa631cc7ba8be502da225c92e8c87286241ac82d857311363dd45f2816d112e40dc5648adf1d722c2c5c98e671132237c0ba8177266a40ac5d4913f1eda209454b90cb2c8a544caa89145194e029c33682cd0aa6497473796ff0c3646ec7fa8bf91dea482c4ff9233229a42ccb17874b1f35416e82d889d109e21dc0bb91851c6a0c6499691af104a0c4ca188787113221c4053866d059a154c125816d112e4974a788fe510e61d543a58ea5113220940b6889711be497492a92ab104a49749708187244249b492a908923f239749268e7d2c4a013499952aba7aa49dca2492ab1df24cc2752cea5093a4c0483193dd0b6a5b4c91090791be247e2752c8991c5e4c1430d869d1d49416e9c695fb20fe5c3430d93d524ee416a835cb0b02da2b2486596452a26554444b90371eaa27fc5429131224241ac90ccac902da2b7c75c8b0b1726399c44c902b175244fc7b6914511be3864849965727064444abf946517da56bcaa39161243158be2be962f251542ce44d824b1eea2f94564816d15be237c92e8b0b25c243a45428f0f1d7644848599383055655fca5b8bed22223004a328e9d2b5e51b475591551ee654b68968c7d1e72322c8248ca12255512624c9448a81b237c0ba817711364cd43a9940ca18f11147c34de782ee397c9968e351f7a4cfe2a9887702da225c46f925d286212746e392fd21d64f5493b92d32c154cd69349334a81b226c46f8f91113a59840539717059a503499f8819286222743d287a725be2264336816d112e49746f58fbd093a418c9ee907ca67f4cfc43b80a7281a477c44d824b11be0fbc87983db1f222274b3096b72e2e226441285531cd241fc8e78de703ce49048638363058648f4a964de79136092c46f83ef21e63e4444e85532e2e226473491cf104a598483f8d6d281a0f6c16680a702da225c92e94311cbe379c2b98e6f25be1274980906327ba42b41579349254a4b9c91e8d2f1a66464480c81871f113c269888f08a0fb50c43c3889d113221c443b88df0cda20942a9816d112e497483e8899113a4b84931924924423be4aaf91f91fe21d6cb6d507da7aa49dc94592d320fa378c91156dbac121aea6f3c8771cbe38d444d88df1f2222742a988252cc241fcafd97171132))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51948888ea12c12488aa37d1532aa23db454b91452cae452c9c191512afe51ba9a1c16d24ba50c472e81191ede55b49a195a6a953226c125934b055a0abc1548d211c6a497471790891cba5aa484c8f5d28e235ac6cb95b3ab6634b4ad3542b950a4482a37d12d17da51bc79c4ebd950a3af2911cefd1d4d58e69a788190cee4d3c44d88df1f222274b3088250aa605b444b925d286258e43db92232c7219dca18889b11be3e4444e934f0f4a1e9c96f966104960fbc879855302ee05d492e96e528562094aee880f295150aea158d91101e52a2a15d4310f0e19dc46f8f91113a1e943d392df2cc2154c125816d112e49741f78fbd25da116ca158e771b4a176482390eb20b637448f9522391323bd46f58fbd24460e9c810880325f6482c9445223a86205b444b889d0cee22646f58fbd093a1edc4128ef50f0e1e943d392df2cc2154c0bb817524ba0fbc9118f0f08fa371c97d92d524823eac996907c9b2350c40b68897093a36443c396610aa6226c0ba925d07de442c9ba8dc71da643aca6385f50bb61764b0584591d52026c7d596212666490430087fd1d153aa616c96610aa6092c1f78ea903ce3564920510ba86205b444b849d11360b640ba925d07de418c9ee910b1f5649046d78e7aa21750c40b68897093a59842a9889b049649741f78ea903ce49040e5836d2215488e87593770bb23fb44078fe6ac7350c43c38677113621dc46f8f91113a4d3c3d287a725be092c1f790f307b65984a0688250aa631cc0b6889702ea4974643906d239e58e4911889b11be3e4444e96610aa6209483694310f0e19dc9a7817702ea5b946a98e071fe2203c35d4d53a86205b444b925d1136237c7c8889d2cc24d3c2a9882520da58e40ba81772dca0b64a068d5322ba12746c891cf19321e1c33b87a50f4e4b7c9eb86310c6a3d0474f915b0ef2570c04d818b031a403c9ba8dc71d3243acb0584591d121ae2807cd910f0e19dc3d287a725be20942a9937b1eaa4f74438880f201e384c35a8faf08b23e2474a948d1c65570e6c88b952d0621dc44d817502ee5b94a18878711be3e4444e934f0f4a1e9c96f9661281a308c639824b1eea2f94564816d112e49746438b0b2b864dd46e38de7267e2fe4a63921d264a27fc5428a971d76432c69355c38f0e19dcae194c51eaa4f747208871101e38cc80784590d9e1ad2911c8991bd618847de9223074e07a4810942320764dd46e3954b1c7a400c11a94f51f56379a911c89910e21e1c33b88250aa605b444b925d2446371c875954b1fda111493391e5207d488e0b68897093a226431091cf0f0e19dc3d287a725be226c1258f7517ca40dc564925d1616531496a8f5520c64f74342881b101e27fc8568ca724ce44c415782ab152e488c89995091c825914ae19513013655445099218a0770e9ca18816d112e127444d824b24ba4b5483195c3215a062c0c68f0320760124811d1911f1148668939218a3172a1475d4d27a242349a8aec7870cee22743d287a725be20942a98fbd25da3f5422d8e77208e45747038ff10d7145769eb920b0c6a43ac8ae8f0f2316408c6e893329aa71e1c33b87a50f4e4b7c3438deb2a663ef44078dc724ce552ab1cd1cf28621e1c33b889d104a154c44d824b02da225c0bb817524ba4b840c4818725fa492492592211e1e482c70386211fe22264b7282d90d721aec8568faf25f249b4b1c510bab864f7488587831aa64d229a7c8771136237c7c8889d2cc24e348e78553104a41fcafd96b704960fbc879816d112e4974a1886770f0e4d3ca1887870cee21dc44d88df1f222274b30938d239e154c412907f2bf6092c1f790f302da225c0bb817524ba5b9416c95f3230237dc9628e550ae639bc93b934d093a371c99f8ed321d63eac2fa85db2c16490422c92d30ffa589a962c89b11be3e4444e9661271a46046fb943107de49740b688970496154cafd882520fe19dc3c3817521e64b149f2809b1f564f84920881f1fca2004936883910e249c472e93bb1fea38bc6e38ed321d63bf4b8b960aa58b50c41f7925d02da225c44d824b11be3e4444e85532cc241fc8e7878702ea05dcb7282d92be64b14266849d0de2371c75490eb298e079c92085d91ab14b166fb943107de49740b688971136092c46f8f91113a154cb30907f239e1e1c0ba81772dca0b64af990f307b65adc962817502ee5b94a1887872cc2154c92e86831bd638bc8448e5d222a49b41ce8fd2a22b05b444b925d07de49c41a38e5f03d600f435c845920b54b169eb92c51e82207c37a926d0ea24454251871d1d5249c472e93bb221a50ac9ba534f913221c46b6934f1caa15cc73792df093a55a4a188787113a154cb30907f1136092c0b6889724ba0fbc97088cf030e5b7c8e4933f08b2480c96a93331f12014caf95569a4ee588473985fd0c024f54a9092410ffa200445595690eb6371c7c3857d1da54d3e44e8553113235b443894310f0e19dcb30938d239e209483f95fb11360f6c0b6889702ea49741f7970d1bd64d3c9f2809b1f56079c92087fd100255a48d4855302da225c92e83ef21123974a109064a35338bc24e8dc721d6582c8d484592c4d4d3ea188677113237ac438878711360f6cb3088250aa6092c0b6889724ba4d3c72e811927764b7c71795c31b8e3b4c87585ef0bb6582c4398747218d) (ReplayFast.packedGroup 6 0x3ef49768e3525f63b54b86545590ee05b444b9395233627fc92e8857252a154c94994312a1a51bc4128ac91d7a44ccb22903715be3ae45859513226e05dc0ba88df07de321ca2a830306260f0418c94df230a31cc80895fb194e512c7d5932d11322e5471a803d2bba387493b96a1265e38bc54b8a1317524954b44883928b25554a50938310e240a4893957d173a45dcaec961b22e62fe4b099465229a53745f78c011d3a51b48aa91a7192e5bbc19b8d56a34f0f0c8705455a4ba05b444b939510ae4a54a18950d28de20942a983ef28aa0e9c0f49021234e0d7497d901125d9515692e816d112e4e5442b92952862543441283ef0cee515443b855328de4e540b688972862543442b917d0cee49740b68897252a209497095dd24c6564c70288032b7652a4373929ea2fb1e1c33b925d252a20941f7917d07de0d743df94a921ba3e128bed01122fa20143fe880125f6116497690891cba37040f5834726a236ea8bec17702ea237c92e83ef24823eac72f932d2a4238d49618e2f22fa4224a258e5d20e1515644c95bb0c4e37ac87892551f0a3984a2a570da4825302a2ac1eb28a936ee936944a9b8320942a98db50d7220e46e08fd91b763bf42ca5071a4da3c6a86ec6e721b94e569ca91af0f4658e29cac875104a58e4189887711be4e540ba817706325a8444c866d10e621c48c2805128de512c70e932d1f560eeca068c2311363e44125855302da225c92e94310f0e1abc352909120e2226443888250aa649740c3924b2e1a3e2442787bd1ec61d6c85f5071a7aa49dc83891cf1c161ef4690934b296e37341578e1917ca21dc0b68ac91d7a44ccb228897206e2b7c75c8b0b2a2644dc5c9932f1eda329c44d88df1f2231cc7ba8c870d4a2a5c848965713fe4e0cb688b9d228a452c8a8912d1e7241248958c9f28da4f2caa38bed2dba50ac88850718d4a1abc3c388991c4642fc83891750e921d6c82390a128b64cca9cac87702ee58e418c932d02ea3eac8ef946f104a0c4ca258e1d24da329c44d88df1f2231cc8c283bb281a308c1258f7517ca154c0b68ac91d7a44ccb228897206e2b7c75c8b0b2a2644dc643943122a61e1c41c8f6d10e24e544129639062621c4a25883928621e1c33b946f1c3a49b443b817706324cb40ba8fab230a0eeca068c231136092c2a9816d112e237c92e82d9007a574ca2e88250aa64974970818727c6492c910901b1b1a390c7078e051c624be435c4d8d91360b646c6920b03a63a9c7188f0f09ce34e469b545da4ee51748e78e0b0f7a4d2c85b905b05623c3c6cf8d9d08b243ac2ed96091d163f6486087492665517644d887711be3e446398f7517ca2c2c0b68ac91d7a44ccb229513112e40dc56f8eb9226e454c7b68313152e05dc18c932d24ee284cb4493832dd245148a5943102ea3eac9ea824b07760b64ae99185007a1e1c5d4944b1c3a49b471a8ca70aa649746438e2328ba4d2464b9151225a3ce4824912b193e51b49e592332a8e2fe45f684a323e2428c78793f91cda422472e96a90506546c9a592af043236846d28f1126cd4abe509889b1f2231cc1258f7517ca321c5858c9722a244b479c90492256327ca3693cb2466551c5fc8bed1cda39e484494651cba5aa40f08283296e4d2c8888219224e4d9c95789fea72b55448a2914b272a0c4c65383bb17ca237c970818721be2a1491089ff1d764e0cabf8bed2a8e4f2ca369155225a3ce4824912b2c7a327a9cad52127aa49dc0d88a132d124e0cabf8bed2a8e4f2ca369155225a3ce4824912b193e325c6f0939506d24bdcae993491a5a4e12a8dca13172a2e74b0d951b224e3ccc4ff534986724d249159449008a48bc6a09098a03704640af901aa8df21d4a37885710ee05b444b94312a1a20942a9817702ea237c92e83ef24b246bc3d287a71f7a4bb496f8e351daa53040f392411efa5c0c836920b239e43ac37d87091c6a19dc6f588991d1a531292cd25d02da225c94a919b104a05dc0ba88df07de49647e687cd11323d7c312861d1bde52a41ad832906aa0d5cb63825d1daa3eac99695211c6a00f471792551c6638f47188d5505ae0b8490354a98606237c92e83ef2482397c71a96ad1c5e512c9fb90889bdf4b846f7546f90ea226c12588250aa621dc0b6889702ee05d446f94311f2258e48d7831307760c648c2907528963eac99691cf24da4d2ca3781e92d42014444c861b0c4252a446f819d030e362c81154a9aa424f540d894a9093a4d0cb5490991136092c9a582ad055e0aa46908f5d28e235ac98995b2a8df226c1259639077621dc46f8f91235e41d48e78d2126960abc94d8313194e50346118c731eea2f9464c816d15923af48999645112e40dc56f8eb91616544c89b8c8728de2f9443b816d159258e418991af1136237c7c8889d104a2a5c8659645112e40dc56f8eb91616544c89b91531eda512c419883928621e1c33b8ba904960eec83a91cf1a424d2c157929b0aa641fc429884f193205dc8c28e3506324cb40ba8fab194e50346118c731eea497464382d92da63c3ca2f8f0f239e20942a9816d112e4974970818727c6492c06290e924421a2474a85d5261e482c2278dff200a1ae4b6a92f92b4d517e93b93d51426517cb2b9383261245148a59151225a3ce4824912b193e51b49e592332a8e2fe45f684a31cf2)) (q (ReplayFast.packedGroup 6 0x1d7c33b93eb0c3207aca288e29217a5bf41a386c10d3e39746e78f7b2b763884a54547b9c5e151c92a908925265064add8e5d228a551c94a834722964f2c42881eb052251ec7928ca7102a1aeaa54cefd29c941be1488bf8a5233e141a781eb1cba4fac9484f8da4224e2472390152c1239d2a03c8df24ba0fbc782952126f649c4a038e60a9b704d4996925f1c76079c9368e2f068e501e2a394069fef21dc585816d15923af489996452a26225c81b8adf1d7244dc8a9946f113a237c7c88be31eda50c43c3867717524d3c7a1830318ea05dc0ba925d07de321c970819d0336233c0c4818729ca2a147fb88292b0e19dc6f5875f10522a1492e816d112e539446f8f9117c654347a1830302ee05d46439299268e536c8ec885112225b1cad682591f3a308c4ff8ebb27065ba48a2914b22a23a0cadd85d921fa151c71786191e323e34714857f2369536e33b8deb105249740b6889729ca5434181817702ea237c1f792951df256eca16944b29b61b9c73092d90a8e4224719906f2952397430f86f706ba435c1a354db9df219dc6f5875f105251fc71792d90a8e42247198e5d29b658948294ff791322e54a169459194e57b49368399074a5464a4e8259077a35948d6d31f2a9e54be8a292649acb1e1c33b889d06b63e1484781eb1aca54bc358549daa32237c7c88be31e860c0c0bb817507de321c879949d28224e5c16b954f228a499498e92f4abdb0c0c46f817702ea2264a168ca7172a3e445f18ba91e860fbc6439299268e4c7caa7914524ca0964b6082cf27b64c7497a95ed007a46b49b392111fee3ebc6df526591be308c8a59151225a3ce4824912b193e51b49e592332a8e2fe45f68e652a1627fc5d88ebb27062e72ac3d26d073a497a8dac73910e221cc82592a723693a0e61188291e8650b4653912d1e7241248958c9f28da4f2c9198bf91d06561c83b8f8d24c951fe3af93eb0c32536ca3f869aa69f51bc44e830310ea4d3ab7ec899261e5bf491a546f82da225ca18946f0aee38fc8d787a31f7a5434b1c4e3fa8de15cc2bb88250aa605b444b83ef286238fca8688571cc239bc9e990110c3a4e6418195c49b3313346cc93752a6a418c7484e3f913605d40bb8e3f2dca22649ca83191f560f0ca0683bb0606092ca3785731caa05b444b925d28621e1c99f8be510ee05b45648ebd2266591444b903715be3ae45859513226e226c0ba81771c7e5b945c9932f1eda237c44c866d272a461402881e9074e3484a378e5506323eac8ef83c3281a308c1898ca7060631cc7ba85730aee209464394310f7a3bd479e89ff20b221dc0b68ac91d7a44ccb228897206e2b7c75c8b0b2a2644dc0ba81772dca2e4c9978f6d113246140288c230626329c1818c7307760f0c1258f7511be50c40ce8187150a362cb188f891d76464419c9383192e5b448a2914b22a244b479c90492256327ca3693cb24662fe49ba96ff26024834a9a8f0f1d21416693b93d51e0a284c0d8968927065b448a2914b20b20da419c8363290e4bdc69f94951a82428299fd38d2bf6473c30d8e6f25be127499f933b2989416646f8c87192e5aa48a88e5d225a416479c8bf928ad38fe690939507865034611887702ea0c647d58313194e0c0c63983bb1136092c7ba8be528de2a5c2b98e5502da2b2475e91332c8a225c81b8adf1d722c2ca899137190e50c48a987871eda38fc5f28877161605b45648ebd22665914a898897206e2b7c75c913722a63db4690939507865034611817506323eac1898ca7060631cc0bb91850776226c1258f7528de2a5c72a855311be497464382d9007a574caf5965727065ba48a2914b270a21dc585816d15923af489996452a262a5cb2b93832dd200f416c94310f0e19dc5d4824b1eea15cc2bb8e550aa6225c81b8adf11be4974919954717f22fb42518e7928ca4444b798e6f1cda592c99e87bd1e1e4bf487594c724ee4f548ac5385a79651b48aa912d1e7241248958c9f192e38649c28339066a0dac2ec80451a7652540c394711dc245ac2f990e89c7f2264aa89145229638fc8e78e0b0f7a186c9a58e6f25be0abc99f906a9c7f19dc0ba83191f560c4c653830318e605dc8c283c31caa209446f8c871dea3cf44ff8e3f0626329c1818c730786237c6438187150a3aec9c1957f17da551c9e5946d22aa44b479c90492256327c64b94ef067257a271fd27714265a249c1957f17da551c9e5946d22aa44b479c90492256327c64b931129de0ce419a836b1c7e34b4022949528e245aaaf4c3351a755bce9b989ff2de557ae44d824b05b2574caf595e927f934869ca83c3281a308c1898ca7060631cc1dd889b04963dd45f2946f152e15cc2bb88250aa621dc0b68ac91d7a44ccb228897206e2b7c75c8b0b2a2644dc0bb817511be49746439431193241d48e78d2126960ac4157929b2cae4e0c9f48f6d219a5b9444c8b930c365b4473792df228a12748a59151225a3ce4824912b193e51b49e5923317f24dd4a9a933ba0c64cea866d07f10a6213c64c8c7317525ba48a2914b22a244b479c90492256327ca3693cb2466551c5fc8bed094621cc9ba957f05b25b4c78793012dfe2e545ce8bb12a162ef45df8d1f28861b5498790cca72b21d49a7546f82da225c0ba88df24ba0fbca18946f272a543442b929528aa46bc3d287a30f4e) (ReplayFast.packedGroup 6 0x38ec7d591df1cbe15cc9e985771cc22a5c49083ef1ebe31d492e93eb03d618dc3208f85296e2fe4b2b93832dd2451ca5991d907b24a54a3f926322de06c4a90516fa7d618640f5916f1f0a4e2480a54b39e860fbc64396c704b2308c409914b24ce45448968f39209244ac64f946d279648cc60694b3242a09d4963923d043e08747269210a8ff3be4a3f4ff782da225ca18934f2a1a51bc44e830324ba0fbc7fb8fbf1cba3c1c9e996f5113220a444c875f1bd638bc9f586192ae55bd60bb81752de93fde43a867710ee2c2c0b68ac91d7a44ccb229513112e40dc56f8eb9226e454c5d49431269e5434a37889d060605d446f925d07de3e445f18f6d1fee561c44c8b95236249b41cc83a5073a236440f8ca71fca3d64413887328960e7465383a5073221dc585816d15923af489996452a26225c81b8adf1d7244dc8a9946f113a237c7c88be31eda2ea47a1830318ea05dc0ba925d07de321ca188133031a4cb4b378a851daa39fcb609241270647641ec835b27125ba47229015228a49949bb931ea89749dc509926b23b20ef41ec8e4525ea308ca2593e51f5638ec0f392411f9e0d6c976854724aa4a4c98f968922722fe4a4f90170eb23bbc91a8eb4a89721dc585816d15923af489996452a265164a378c75113a50c48ef8a85293946c643b8b0b02da2b2475e91332c8a544c5d49587172a516444c8ff7112e40dc56f8eb9226e454ca37889d11be3e445f18f6d269e0c0c0ba925d07de46c4a2591d907aa0f6473685472112397478d91f524e23eac72f9521007a06c4903938905ae40549fd90a09cdb497443b816d112e4d3ca2591d9252a51bc44e83d9077a19dc18188df02ee561c44c817516162b2475e91332c8a544c81b8adf1d7244dc8a98f9117c63db47fb8b95175251648d8942d1fca329c93b83ef28621e1ca868e6d14261e1c0b68897113a0c0c46f925d07de365471a84cf08b65304b608e7724e2308c439970b1cba4e0ca2184a30dc25004a9a95391b5539b67308e2f1c763eac72f952123be4f5401e81b12aea39740a5814326ce2a9c54b931d2cae308c9c1944309463994736955d204e185438d95852a9a40549f652ed904e1e1c33b8e2f25da116c73b86b50b0e3acc9878fdea5eb0ef40bb817511be029c167931d23be4bd4a08526b91be49dc509839d194e23641d283991752516433b889d1e860c0c63a817507de321cb6395ad04b2097476a940718463eac01e8f8524d6477cb44938326b639349c4939721424dfc3b19156aaeb4a543c38f1b068e48449c481eb05ae405494f90a126ee55d2a25d46f113a0c0c43b88df02ee561c44c8175161605b45648ebd22665914a898897206e2b7c75c913722a63e445f18f6d1fee2e545d49459236250b46539277142649741f796c7280e0d1c72e8f0710ee05b444b946f113a0c0c1f794311d7a2c2c56491332c8a544c81b8adf1d7244dc8a988df1f222f8c7b69587172a2ea4a2c8ff7113246c493b8a1302ee05d4a168ca72d8e501c1a38e5d04ba3eac9ea925d04b2308cab69521152e050c55396572706510caae85d509463dbca0088731daa38d49a786770f0e5434717944b104e19044038fe8a89721dc0b6889728624d3ca86817511be51bc44e96c71daa38d47178ff716162b2475e91332c8a544c81b8adf1d7244dc8a98f9117c63db4ac38899172a2ea4a2c91b104ba54840d88fab27aa477c01e825918460c0cad6867702ee50b47f28ca724ee284c3c3925d07de512c43888732d124e0c5ce94db1f0a0d1c72e956d2886128c7328e6d1f1a05b492e956d112e543471787870cee128caae8e6d0c823dbc91a87030e0e3f6486094c509f61ae27c6c6151f1a0b84ac2540784b2308c46f94db173a5a249c15443973a2ea4a2c889d1e8631d46438bf926fe5afc9409442a9b709dc1488c0d29b546c633b887702da225ca18934f2a1a51bc44e817702ea237c92e83ef1d7a04d4099818d265a46c46538fe51daa39fcb608e3b1cba04fc8ec8c231e0e2a5c5538e2f25be4bb4b2b845b270639dc4388873173a411cb7886e129ae536e5fc96beade31e1c33b94c5261a1d6492396f0ab0f20a4ac3887711be3fdc1f7925d02ee51bc44e830302da225ca18934f2a1a20a433b8deb29b649dc3af8b0b15923af489996452a2640dc56f8eb9226e454c7c88be31eda2ea463a94071ce606c40c5929128f60fbc92e946f113a0c0c9a7887702da225ca18950d0cee37ac9488ff70ebe05dc41494db280e062c0d381b111be49dc5098b0b15923af489996452a2640dc56f8eb9226e454c7c88be31eda2ea40ba942d24be21c4b4493832aca41bc8ec83d91f1941be43b88df07de49740bb946f113a0c0c0b6889728624d3ca8688290cee37aca6d9277142605d4a168a972d124e0c65392910ebe501c7af9299248640dc5648adf16165b1c12c825d1daa3e74611803d13fe449cb5c9465173e41bc44e942d194e069c0d893eb03d619041a38bf902965afc9b394b3043e086410e93b8a0df38bc2a392552112506472e96bf20de0d1aa3dcb932aa25164a3d91d907b24a549c495bb29ca49549bb85f31c5e3c3c9d78f18a8f72e4c1f7925d060605b444b950d0cee37ac9488a1302ee20a4a6d88df1f222f8c3c38f432d8e56b412c8c2310e221ccb8593832afe2e745f6947b23fe))) (q (q (ReplayFast.packedGroup 6 0x321ca1892e121fa5394542935f211e0d6ca0c91acaa4349dca908a130362501cb448f8527060d6c1ab835526b642846118ba91b464c7c9bf8e65251a59e2850d4431cca42849c4838d1c9943f643b817504ba3eac8ef8259161605b45648ebd22665914a898ba9172a516444b903715be3ae489b915328de227446f8f9117c63db4a1887870cee3d0c63a925d190e4b840ce818729ca43f454285d92bda52841cc83a52a9e5464a974f5b9846227446f8f9117c619dc5d48f4318ea05b444b925d190e530c438887313fe3aec9c196e92886128c81992d9a8024514a6892649aab4d3c40c8ff70ebe21dc585816d15923af489996452a26225c81b8adf1d7244dc8a9946f113a237c7c88be31eda19dc9a78f43060631d40bb817507de321ca188deb1aaa50b465392d91eb638ec3738dfb1bf23eaca288fa510ee397c01e88df2a4205d47d5875f28621e1c33b816d112e05dc92e82591d2621cc40786bb27fe1ac43618fed0d82439c7d78e2126ce3bf410f8219043a491ca074fa5a1e60f647d2830310ee05dc0ba83ef1e0a06c480a938924824b0c72f803d248e08749b34f5b90ee237ca1886771bd635546438b0b02da2b2475e91332c8a544ca378c75113a0c0c7a1934f1fee3e4444b903715be3ae489b915317c63db40bb8175285a329c96c927714261d7ca86878707de49747178f5b23b24a5497a86e117f2374c6118dbf1b3e535c8a1914b2e1645449c1912d2dd249f26dfc7870cee3d0c18188df1df25a249c196e9228e452c8a8912d1e7241248958c9f28da4f2c9198f93283236fa97ac3d923b2377c43b88df1f220c0c0b6889707de50c49bd93d51e0a06c497a8e93101e499c9278e0d1ede40548a093fe9eb749747fb887702da225ca18950d0cee37ac71785472526321c5858ac91d7a44ccb22951328de31d444e83031e864d3c46f8f91206e2b7c75c913722a62f8c7b68d5502ee05d4a168ca725b21d7c3c396c72b5a096476a937b1eb600f48ef93d503623cd442885db1cea491c16b82e1044a088c93f4f3582da225ca868e2f1bbe4974ab686770f0e1d7c46f96c7101e499c4398871060656b412c8e931e4a1ad42818f351ede482c30f8f910f0e19dc18195ad28a221c4439880f1c063fa26dfc4591b7d374e05392f51e0945069c49140a5eb06c4181817702ea5b049ed931d25ea00f49b383551ba54b663c3867702da225c46f925d07de4b84a7292d90dce37ec6fc945120ee49740b6889725c253940c3875f0f0e19dc12c8e9310e6203c93386bb0d621b0c35f86c11df23ebc28384fb1baa3bfca705077a1e6476494a8ef9101e1aea96cca8524ba05b444b92e129ca19dc6f5882917c654345d49037159205dc0ba88df161638bc96c85471b2e3e4c83b89ff0d123aec54b938322425ba48a28f1d17f248cc8a69151225a3ce4824912b193e51b49e58e9d184630048c18bed14264e6a78ec75f0dc23c726aac877161605b45648ebd22665914a898897206e2b7c75c913722a651bc44e88df1f222f8c7b694311fee54345d483ef1ebe0c0c63a817702ea497409a8133031206349968ca7150a3b5473f96c11c764904aac91d9184638bc1ad821d0442365c921924713fe355485093771d764a6c7d680f1268e4e0c50996e92dd62a5c8a291192b393fdea37889d060621d4b1c534fa8de22740b6889724ba50c49a7950d1fee24842b98e6f27a63c64b7a88990ebe4fac30c95a523d642f48398e010afa556a78cc16d112e50c49a7950d1fee15cc9e98e6f1242497478c8875296d3c6644c875f0c32569478c90bd0afa506aa5bd46f113a0c0c43b88df02ee3fdc72a8175285a329c0b6889728624d3ca868e6f1c761e1c5858ac91d7a44ccb229513206e2b7c75c913722a62ea47d591df0ae64f4c63a8f9117c63db4a5b8b9528b249ac8ec83bd07b23594a9081b12aea0e64542949caaeb21dc75e8ff711be3954a18946f113a31d49a7816d112e54342b993d302ea39bc71d8fab0f0e2c2c56491332c8a544c81b8adf1d7244dc8a98f9117c63db4a5b8ba9172a516493591d9077a0f646b2927714265a249c1952103624f541ea830302ee50b46538e5f007a477c2bb8e6124ba0fbcaba8e5d0296050c9b3931d2aba0b5c10a821b26b648448464d65972a0c0c46f817702ea50b46538ba923be05b444b925d030e498c54295ed07320e94a4e526b90ee2c2c0b68ac91d7a44ccb229513175252dc5ca9459112e40dc56f8eb9226e454ca37889d11be3e445f18f6d060605dc7fb8e5502ea50b46539431269e54347378e3b1cbe00f43c38fab23be15cc9e985771cc23d0c63a925d07de321cb63825924d621dc46f946f113a5b1c12c8b0b02da2b2475e91332c8a544c5d494b7172a516444b903715be3ae489b91531f222f8c7b6830302ee3fdc72a8175285a329ca188787269e54347378e3b1f56477c2b993d31e8631d492e83ef190e4b840ce818729ca2a14af6926d07320e946b29519235949ae93b952127aa284c0d89689280e4e0c7c296e906ae0d549ad955d1cba0d1c935838d2a324e5c542952eaabb308c44b956d2886128c73286412aba428494f954ca96f21dc585816d15923af489996452a26225c81b8adf1d7244dc8a9946f113a237c7c88be31eda0c0c0bb8ff71caa05d4a168ca728621e1c9a7950d1cde) (ReplayFast.packedGroup 6 0x45446119357225d39c673892f72159564644b903710ee06bc5098e73150a2274412855320fe46843c38ba917ca2c2c919954717f22fb4251959125ca594c9cd4df1a8da4d5464f912ea49721dcb1c831b06323eaca37840521fe2a1475e889b07de2b2489992e1060622741898825235e154c1258fc320fe468454b8ba918e63dd45f28c87161604dc46d8133290a4cb4925939d24423e2c936959922be441c0378df12a2e4d84509938b15be5914b4484852a265a1c56989ff22a6555caec8f6d2dd251948a28b9f22f62fb4aa3914d23aa51b48aa912f193e328464b914f29de322c19c91191a3a31f484591611ee634dc5c9911ea3ab226c7ba946f27963a746118c0123de0a1c5fc523fa5c219dc3c395dd247e56f48ea8e550ae6204c22c8db526da3f9c6fa8e73035e4b7c82e563990ea51bc44d824b07de101487a4d5588b639daa37c87510ee50c475e946f1aaa2274b7a88df113219b418196391cfe1d7c41483a72dda0d741f78fbf1cba4d3c0b6889724ba47fc8ec885510a22444ad6937b10e6203c8ef916d11321d7c414835d02da225c46f925d25c206740c394e51b1656ec90885d92ada391c87485fd254e3e1c79290daa2db4f54ab695bb0a9a5394a8192930b023e1a8ffc87728de22746aa96f5060658e48ff81e9074e45b4b7683551d7a237c44c866d1cfe49a4611816d159244ccb228897206e2b7c75c8b0b2a2644dc5c9932f1f222f8c7b6835d07de3d7ca1192431f7e39749a7925d252a56eca7292630be649dc54b89ff14262a1494b8b9d1c4a206c93a526982ee05d446f83ef014e0964175926923be48f49f94e7f82da2b248999645112e40dc56f8eb91616544c89b8b93265e227446f8f9117c63db41d396ed06ba0c0c1f78fbf1cba05dc0ba925d026a04cc996813f1daa39fcaac8a97154e4764104965718464e0c5ce8e2524eb4a5465388990ebe20a4add85d729ca49d49bb95030bea16048fe90730e0a303c43996bf1e4a3ad45fc4d5590ea355444c8ff70ebe2e4ca18867710ee2c2c0b68ac91d7a44ccb229513112e40dc56f8eb9226e454c9a783ef28de22747af830311be4974a9790f323b24a54add967f1b4e175ca72926324ea54242f985f513fe396443b816d112e51bc44e830311be0fbca9790f323b249746aa8ff7252a56ec9bb8f0f29ca17cc93183d916162b2475e91332c8a544c7c88be32aa222643af94312a1a2ea45c99459206e2b7c75c913722a640acabe88290cee4d3c7a18c7502ee321c09a8137265a329c6f58a851c764904aac8e2f06ba377ca81858120e61c14607914524ca0b049e082c3247a4e2272cd277142639649c19149113a21dc46f8f9117c627fca1883ef1ebe369ca84830321e647640b6889724ba498c93b8a131cb24e0cabf8bed07b22c2c5648ebd22665914a89955117522e4ca2c903715be3ae489b9153113240acabe8f4318ea321c05391df1e0a06c440d8ca7142621cc72491452a8e45348a8912d1e7241248958c9f28da3a748b090fd2b5d452661191491036329a8a4cba928b240acabe889d1e8631d46439148a1fb519454b90fc9c9354647249028aa5f355443b8b0b02da2b2475e91332c8a544ca37889d11be3e445f1955111323fdc8ff8ba91726516444b903715be3ae489b9153205655f49a78f4318ea05dc643943104b20974611932d1036329ca97927714265c2c9c19149a2924dfaa97c16d112e497497094e5150a3e4ca974ff7a8de227418188752c71355643a934f103221dc585816d15923af489996452a262ea46aa8b9528b2225c81b8adf1d7244dc8a9946f113a237c7c88be31eda50c47fb950d0f0e19dc9a783ef060631d40bb817524ba54846aa8b9510ee2c2c0b68ac91d7a44ccb229513112e40dc56f8eb9226e454ca37889d11be3e445f18f6d28623fdca86934f060605dc0ba925d07de04d40998189031a4cb46538a851daa39fcb608e3b248207348ec8c2306464a547ad86e128864e0c75d89ff091617cc7ea8dfc9eb749740b68897252a308c5ca889d11be3e445f1950d17523d0c63a8c871eb61e1c33b84cf08b64c3473b887110e6203c82396f10d6a1b5484b4f5b9c5e377c2a392931eb61d8c3b089ff1d764e0cb749443094640cc43992d8aa4350b4653952123b20ef41ea83d9252a359493b8dd31426308ca0c93e51f5638ec92081cd10e221cc407835d064646b494a87870cee364c22d8e8128d6403473b86b50f6a411c700930f1d3e38cc74c92750dc21c7c38c930d1c96474a8d6ce2f1bbe151c94991ad142621dc585816d15923af489996452a26225c81b8adf1d7244dc8a9889d11be3e445f18f6d24ba50c4251940129a2423a8d6d4432d124e0aa0cc8df24ee284c44e830302ee05d4a168ca723be3c140d89397211f2ea4a2c889d11be3e445f1954f18463d0c63a8c872d124e0ca219033228a2a1493250fda24e44426b2c8cf1ac95486a37889d060621dc46f817702ea50b46538b0b02da2b2475e91332c8a544c5d48d55172a516444b903715be3ae489b91531f222f8c7b694311fee3d0c63a83ef190e5b1c12c825d1daa308c7d5803d23be548443b88df28de2274b638259060605dc0ba942d194e2c2c0b68ac91d7a44ccb229513175235545ca9459112e40dc56f8eb9226e454c7c88be31eda3fdc7a18c7524ba)) (q (ReplayFast.packedGroup 6 0x564c1f7946f235e3b7487a904321ee57bc785825f265a4db473981af2616227456491332c8a544c5098a851d825a1c569955727d23db41ea81b1034e0f649cb8f4318ea308c40d8ca7103240dc56f8935190e2ea4b7494db172a2e4c6f5875f1f3a4dec78b8f8517525a5cb5c4f859f0a0d54193938926b654648a2914b22a24414a378f0b07de43d412f932d2c7257bc8218edd286254348af8c871daa00f48538f0f27161534741530b9016206440791af2a1a24d4439887107de154c3d387a51f7a4c2c96f8e351daa4d14882832b0f0e531422d946b1b9239dc83086b503d63fc4719930f1f0a471c40287091d2e53242e285812155564e43b8ebd15be225c81b930328de1014785915f17c60fbca188b0b29c6097c12c932d18464db40d781b1034e284cac9889d18ea0c0c7af8ac921ee44cc1ec96452a2644dc5428ec115a6555c9f48f6d25324d141d396a127de560cb768ed511322e4c0a1924306aa0c8cb688b9d154e2a5ca8c969f2aa64514653911122965194a209530a533101444b959329c60fbca37889d060643dc94c91051ab62a14193938124014a668af8be310ee2c2c75e889d159244ccb22951315be225c81b9303226e454c7b683ef28de0c0c87b83d91ebe3d0c63a8f0b04be4cb49b681af1426069c0d88259184658e437694312a1a321c76a8e35150a3b0456995572dd248041ce942d25322264abf92431f3a2fb44ff911d28ca56bc8b09581279651b464f929106aa54648a293ad2296496c94e52919f0a4a440f5926f29b154c67ce95312565536e43b8b0b1d7a227456491332c8a544ca2c83ef1ebe3d0c1818c7504b2308c44b903715be321ca188ec115a6555c5ce937f1762536c73290332a163e144ff91452a9244748a594651dd9480643b8b0b1d7a227456491332c8a544c8af8be328de3c2c12f932d26da06bc5098ec115a6555cb748adf112e40dc981913722a63db45d483ef060643dc1ec81b1034e0f549cb8f4318ea09646119639190e50c46538a972aa65ae47c283552a3245148a59151225a3ce4824912b193e51b49e592332a8e2fe45f68e6524015ae6ab283ef113a3d7c7a18c7504b2308c643829129b64dfc5cf8b9528ca3e744ff96b8ab27538c12f96390dda51bc2028f0b126a457c42b88252b264d141d396a11132537c3af8627204243c49395593904a58e442b855310ee1014a378f0b29c6097c996936d035e39cc12c86ed2862543449a887310e2457c3c3959328621e1cb1c88570aa621dca3784051e16538c12f932d0dda543449a887310e20fbc18190f706560ca48828f851f563b540f590ff1e2e38d49cc951529b238bc924926325263c1c2ed93f71fd1564e8088fcd2bf64e3473795931c724b7c9858e2f298a482c22d87590e123f2c6e485ef2c81564e7d58f172b25538eb1c94312a1a51bc2028f0b07de21dc7e18d5f28a64e347d5889d0c3a43fc4128e6f25c2564a8afd63928de0fbc125840510ee3d4444e88571e16357cb708fab271a43fc385940522bd58e643a9638a2bf457c44b524b87f60f6c7e0563990ee58e418d83191f56226ca37840522be21dc1f7924b074e1014a419639235e0c0ca37889b04963f0c9c691cf06360c647d590ff03363f041eb83db113a20942a9907f112e538c97e83631ce1538e9258405113651bc1f7824b1f82225ca718c2310ee3af456491332c8a44d45859513226e40dc56f963906360c647d590ff150a0c0c44e8825235e154c7e1907f234207a41d38c731eea2f946439431192e5aa408c95dd0b5a44bc92583a703d25aa464b8405113651bc1f7824b1f82225ca718c2310ee3af456491332c8a44d45859513226e58e4181889d06360c647d590ff1f864bf481b8adf150a066c97083d707b620948d7855320fe46846398f7517ca321c09b88db02664cb409f93e3273a362c7c58a97220e2a9c2739517272e284c4ff95c9222e4fa45cf8f6d2d4640248a2950b22962fb48a8954723aa56f2897d36d2d5e06bc0a18a13152e2a9c760955315a64444aab946527d22e7c7b696a3228a452c8a8912f193e51b49e592332a8e2fe45f6878309464354b0e8d6d1729457e8af94269ce33c3c73854838362520a738ce71113556f690d912eabbb43fc97095dd2b7a395471e936d2d5e3c0c0d792f125e64b5aa71c8772c720c6c18c8fab28de0c0c44e8553235e226c125933529c638dc44c8d6d1cde3e9a925d639060622742a9887706360c647d591af1136092ca3783ef080a3f0c7e090ff271a0f6c1eb92e10336473c925936d1eee06c444b938b1e1e48fc6f08e70a47f226c7ba8be510ee3af4a3783ef080a2b24899963906360c647d5924b1eee591489a8b0b2a2644dc8a98f6d0606227441291af152e4db40d78a132d122b4caab96e9228a31cca18824b1f8643fc9708553112e4e2c8d0907f271a48fc2d68a852aa656448a68c8726ae226c7ba8be510ee3af4a3783ef080a2b24899963906360c647d5924b1eee591489a8b0b2a2644dc8a98f6d0606227441291af152e4db40d78a132d122b4caab96e9228a43fc54295532862154c1258fc3234241fc9c6923f112e16b4970938b206e3f041ed83d7033606c49cb8adf1ce61e1c5d48c73190e47bc3aa82af1efe424cac791111ada51945ca8b9f22f653745f691612a8e3a748a68df0a6af) (ReplayFast.packedGroup 6 0x548c44d946f106e35dc8d790eb02ee0eec73996d6aa47596c0d796d6adcb05d444d81772dca2262b2dc89d104a596ca918577106e21c42a98787112e21cc96e95b5260a482cb0792df093a4b4ab6bd63f00a257da753c3031aed4a8e6bb831310ee51bc41b92a3113a35dc8d790eb0cee1014753936d1ce650c43c3889710e62094a9188710aee3facb6b946f106e4a8c44e8d77235e43ac2028ea72bfe50c444d824b2cd23ebca6680a301424612a66c89910ee4db40d8889b05b222742a988971e2e43fc0ce90551ee253349c591912bad5b5eb0794d92dad3a9eaff889928de4a8c44e86772862225c43988250aa620dc6bb91af113605d40bb8ea706fa0c7c1bd8fa91f564dbc01e9371239e344481292eb2d36420471186d10daa1b5c95391b69d4f35dc92e867728621e1ca37889710e64a8c44e883710e23fac753817701464612753cea72d761164a45915f1df6127492486cf0da651248ca4ea7a8de50c444b88370f0e19dc43992a3113a20946bb91af10e23fac92e889b2bfe226416c90eb04963a9c71d86431cbe1aec975907528de20dc951889d1aee46bc8758e732bed41d68cb918f20ea3dc470395049d4f227441295230aee154c41b960f22be4b847538f0f08fa463cb695449909e4a9aa82ce330b365412affc87728de4a8c44e8677080a20dc6bb91af21d650c43c38897104a596caff920b28922f948158ba910ee3af444b903715be4c0c58592a3080a399c44b946f254622744128d77235e596c33b94310f0e57fc9058877106e43aca24889b05b251bc41b92a3113a35dc8d790eb0cee20942a9824b286205dc1dd95eb06fa3ea49b880a3007a344497580450d063ee484087d5285d57ae6bb81772bd6028c8c255eb91363dd45f288771d7a2b248999645112e40dc56f93031616544c89b91531eda35dc1dd95eb235e4a8c44e8825152e595c9c196e9228a31cca18946f049619dc3c395ff05b249749ee8c232296329cb2d920b10e220dc87588731b8a2ea49a08bf924664f2c9aa912d1e7241248958c9f285231f4ad893ad142630045f68e7928ca444454295529ccf2e4c733913f1eda35dc44d8f75159244ccb2295132aa245141898d770776497444e88710cee50c43c3946f2bfe101441b91af21d6209463992dd1136092c65395230aee55fc166889d104a548c2bb875327ba56aca6c557f984655fc5fc84a32dfe4dd4323944f05623662abfd25d10e6371444d8f7517ca21dc919914d27964d548968f39209244ac64f942918fa56c49d68a1318025a245f693832afd51269b68e73035e0c4cadac89d10e2225c43988250aa620dc96e95230aee4c14ada96d72c1d4c163c3889d0c86186c982944921014d0692e889709464d049ea9194a7bb227441295230aee154c41b87530eaa4f74ad5918f2c1e418cb6952a3860635daa24c751289135de43a889b1aee05b4202943e9aef21d4202889b2c6e35dc44e88250aa651bc3ce889b2862225c951887325ba092c92e817502ee0fbc8c3933521f622648ec8d6d1cd219b443890d925be473c3f287e7221a43acb1c80a31eae59dc737849d29c6463c22295a3232a39d42fe92a71b8e467c3be8756a9c7176423e8e74ac732264438866d104a225c4399639231e1114a4595a3093a225ca719194ab47568c44c510d913221c43368825112e20d43e887d3221a463c222948b093a43bcad1c5d52b46467c81f4d779f22226a831c49d20c543ae09a9484a5471014a378837112e226c125887728621e1c33b92a3113a1e742a990eb113257fc6bb93e50136028c7f3889b112e2274412879d1132154c125925d1cbe38ec1f790fb23b241fc8d187e50fce3bf27f3d39121ea3f9c6b683f91ce656d47cb4d77912e51bc951889d104a1e7487588992cb619dca1887872bfe482c2a988771aee225ca3792a3113a20943ce90eb1132596c33b94310f0e57fc90585531136092c92e83ef21f647646b691e7249258e409a915e9aef4e4487f8d771ada56d492450eba54651bca18889b21d658dc051809b27ca227441285530f3a226c44b824b24ba397c71d83ef21f6476483f87e50fd61f9c77e50eb913658dc951889d104a154ca37879d1136092c92e83ef21f6476483f824b10ee43ec8ec85530cee50c43c3946f106e225c96e887110e63fac87592491fba3b4401e94c11c764b7c8af813527aa49dc8cb95069fcf3de409a936ca8931f9c3f294492a0d3bf633b8787106e4b7443888731fd643ac7ef8efd1fce11f46e894b49fcf3f647f35639912e17648cb94e3a4924f528afc8250f3a20dc44b9523290a39bc9ea96d6a85f497444d82d9113a225c12594310bb2465c88693d525c23a9c787942f2da6397c3ec92eb26e14a8e7c8889aa7bb19dc3aa87532b564f749db8e6f254551be43a946f07de21dc2028f0b22be06a4b88936d02664cb476a94c12b3246bca71515fa8de1014785893522be2f8cb1c83ef10ee3af4a188b0b112e2b7c81b9593235e206c4058edd21ea410c87b95ef194e097c611932d26da39cc0d781b1034e284c985889d18ea3d7c1ec8ac9150a44cc76096452d0e2b4ca89955727d23db4a6d9345074e3abcb5095832dda050c44c8b9324860d545538a970ebe5b445ce95192aa6494c8a2911122965b74a9854dba2be2f8c43b8b0b1d7a1014a189639112e)))) (q (q (q (ReplayFast.packedGroup 6 0x355422d8dab266621c429192a6a49b225c24c950d1cde4b749e988730fce1f94b3b88710fa21f4c92690e52c221ce49534d1d9a3a4854b734ebd880a3af444b96f5286251bc95194ad113242d4a40549190ca5242a40c3ef074e07a41818ed7220a0474a4090f6adeb4a8ca3794312dea52b444c4ebd90ee3af444b903715be4c0ca3792dd254650c45858ba9106e3d445f18fb1026a10041848ac922665914a89913722a63db4a8688730cee1e1ca568899172a0e24a2c8deb26ce4db49c881af0362069c1ec83d514264e5caa7958d184639cc37387ab0c864624b5d96691f3e533c63a8faf152e4dc4b448ad32aae2e745d8950b17da3c5c9bd88710eb21d8c37f89ff181e513c8a2954717f2452c9e58c01275a31f46a892a12aaa368c7b593551d36326c8b391651d565a94a33555590ee0c2444c8389080204d49b681a727220f641ea958d184606c49cb8b9516162b2475e81af14265a245699557173a2ec4a858bed18024eb489996452a265164aa79547279631d463e8d512542225c81b8adf28de50c4aaa8efb0bde5764a58946526aa5374a754f179ea22f8c43b8fb1080204d4a18946f112e4b7441b92a32a1a52b444c8deb26ce4db40d381b106124e441ec83d5272e2ea45ca8b0b15923af40d78a130f0e19dc7398a972d122b4caab8b9d1762542c5f696691f5e4dc437387ab1f3e462463a8643299e5aec1c4958d184644ccb22951328b2553c8ec903715be4c0c89b91531eda3c5c5428efb1b464a142a696a51ed64e2ca32848b0e121c14a6e89ff298a303ca27916109f64514aa38bf91d3a4eb4515914b26aa31f46a892a1200d53ae74d8eab29d5401e8038e9a9df7482c18484012722476471984891f964d7c8828ed69ce721dc7d88309286251bc9518897295a2264200813525ba20dca868deb26ce4db49c881af23b239cc3c3867710e64b7ca458e6f276e355422d946b1b563bec6e5933303d618fc7198e1b241621c440690ff1f560c241f7839d220a0474a4050ff8a9a50c43c38877080204d487f8f1720f24e74922938b0b2e387c2e388ab1c965624b4e87012cf9563620080a704b20b3cac6536782ea05dc77293669bd71e1c18488371c7609740e68deb2ca13ec6202946f28621e1c33b8fb1152e4a8c37387ab1f3e190c71d952918463f8c44b94ad172a5a0ca868f7918ea329c7a88be317522b7c43b8ebd16162b2489996452a26454c7b68d95250a595c1f78ad328a6555c12f96e9173a4cb45d8936d035e284cb6e937b0ec61bfcafa8c0f289e2fb48a2954717f250d2b6ec8771fc63ec471d946f112e1eac5648d9507de514c12f932d26da06bc50981a7036250c495194ad172a2c2c75e8677152e4a14b2b8ad32aae2e7489996452a263d445f196e90a9a5a0c8a98f6d0dce533c7cf9529184654347bc8ca7175240dc56f90ff1e2e0674b5294652dba2fb463a830327223b741ea938b272e1c14a6e8c0f25664514aa3914c9b2b3d445f1943128de4a8c44b94ad11322e54b41887716163af489996452a26454c7b68ba928b220dc33b8fb10f561e1cb5d86e7299e2a5c71d8d952a52308c7f1950d1ef231d465392dd206e2b7c7c992172aaa2fe48a1914b2aa6026c7d5937b1426344c3b19689263e27fc569954f224e555caec8b9d28ca586ca6e92b2aaa731d45ca968310ee2c2c75e91332c8a544c8a98f6d2286452c5d48adf150a0fbca29825f265a063c0d78a132d12554c56995572dd22e74919961b2a213ec6a3794310f0e20dc44b92a32a1a4edca3587e1112e20dc43986770f0e21c47f5950d276e51ac31f8e6f1aaa522c96e8fb11fca161c2c28583236a38cc2ac87db2a0554a67f183ef2a5146d6438849909124e2c428924d236a58427f1d4310f0e19dc95188972a1a51bc41b92dd24ba05d40bb8fe31aee1bb412e8ed51f564cb471a8dc31c5e190cb5d96691f3e533c8cb920b1c66539497093d5232a4ffca6287090e0e39d26bbc89702ee05d492e943128de4a8ca8687870cee21cc41b92dd1aee028c9f28fab276a38eca458e6f276e3554a35863f07de43ec8ec929525da38cc40f855929ca1f3c2c095029aef225c7f1817724ba50c4a3792a30f0e19dc41b8d771c761b9c3d586432d763e7ca67932d24160fbc1818837112e43ec8ec92951cea38cc384855924c653149ea93ff2bc535de44b817724ba50c4a3792a32a1a1e1c33b8837291639bc9db8d551c6a51ac9da863f07de43ec8ec92951c661564a7285870b02207c3e79502a32f225c94a91970e0e141ca624fe382ee05d4a18946f254652b444c87872a1a20dc96e8259263a4d9c71d830f1fc637ae9db81eb28d54d9e0bb81751cbe4cb471a803d1c5e4d9c7d79668a95b5434a5686771cde37ac9db4d55a5ba4edc96f8d549ef319dc41b91891cde59da951c87510ee226c12592a302da4c641fa81a928de05b47bc889d02da1014a2952a390ea4a8aa41c3ab29054a8e95183131aed4a8e43b92a328de20dc6bb91af1d4e227487584052dca4db40d78e732862596c44c90b5220e02848c25107a86251bc6bb91af113621dc9518ea7106e227487584052dca4db473981af2cb6226485a88250aa622748d7824b20aa461483f91070fba1f5c72895beadcb35dc18992a32dca51bc753889d11364a8c41b8d77235e0eec0bb90eb2862) (ReplayFast.packedGroup 6 0x38ecb30958e9b37348c6cd958f1c5e4764026963e9dc7225c77193c302da58ac18c80af2bf136d69de8fbd112217cc9918553104a4b2cafd907f2b1e38cc9ce8641102e36d26cdcfbd0cee366c37791bb2dfe56545ca969522222fb4a3294dd2be1348e4468f4d295e348ca508f0f26f138be7de88251c5e39bc7c0881f1cba40c291dc16d15be2b240ba81771616224c0d78c8707de092c7ba8f51247631ccb4696e7194e0c4c1ce813527c25af477294971ac65adc72f93b107b60e14026902f1e0a4bbc6b895c0ad1b092c1f7817502ee224c0d792b7074e014c17a81e91e264cb4b468f891a8608dab73cbf917ca2ea4b74943d2dce3b0c73c541f911a225443b88932c0a47746c796c59122154c41285f3035e0fbc1258f511e16357cb7090552762531cafd907f2d8a063a78ac877112606bcb0291dd1b1e02cc78a94af1b1e4774b028893283e06bc44a888d257219dc43b937311224ef47de88250aa65a6492e93231a3604cc02694251f12443c909907b0ae65b3268dc1771cbe461468d541f816609441f782ef283e357c10281ff263a580c72f8d4d04ce345a78ac8971dc63c540b681332c555a6644885532572094483390552d320f749c591a120fe5b1609b96c4ad9b168c2cd96ccac0b10146c74d619ac22232af7c88d112a17cc3b1848b0dda1b9c37595ef2c0a4974a3b54a39136215c37394a2a3bb363c202888d1136225424591dd1b1e21d41f788910ec6466c2f9889d0606224c43b8edd24ba44cc37686e70dd65814a3b513393fa44c45649133112a363c8ee8f1b113622342458875112217cc8cd889d112621dc76e816d2c8a4df45859513226e497481a817507de06bc7af83031e8631d4a5786770ec62fe45f18c87259a4764879825d04b23b549d88c2329865ab479f8ca71cc62a1475d938327d23db4ac18ba92dd24dfcb738b951f2614ecacf52cd911a226c44a848b0be6497481a86770ec64b3443890c51c124e2c8fb90ed0a8e11046db8db11b724ac479790d127ca54ec70b853b1c7637d4b048e632876397aac1c3a705ea07a4ac181fd1a9e3b3276ec1af06060fbc44a8edd1e16514c9c5825f26be4cb488293b1031d3c6e44d86e1112621d48ee889b1b1e2234448919b113a1d8c33b8f1b1dae49740ba970123b248da76bc891111a226c43b8f1b112606bc6c791dd233622741818875031e04cc0978ed69b7b0e2477296b0a46f5b1c12c8ed5051a0a4c7329236ae03223444d8895091617cc81a8763271651d44388eeb21da151c3918db1256236dcb049700a8ef4e2ca3b85472a755c06b80953aa46f3cfc91b4db99b7236f28eec8971b1e05b48ee88929e3702cc9f386772c914dfe643889d18ea3d0c9bf53cfaa7635829dec8910be64ef26b0c43b23c1358e449839d1ac6358402693ce9ac7224c08c8d631e354bfe09a92fea6cb2ea49b24d8f90ea227a9dec577277958b6446848b0aa657ec880962ca57f156443287eb106e1e7495f5323890a4c8aa57d4af1b1e22540b6889711be49744468875112217cc75f8f3129ca3e4444d4f31912222644148665112a22342f98447295e363c3b48f31212247a46f492bd1df2223c71d93e7271e397c449804d035e398a75fc89d112a223444885f31132111c3b48f311d7d5c56a8e8f432e29363e43a889e9aa34a049d6520989324822a1ec89b27a2347c5f28bed1ff6396c5fc8c011eea50f46a88f5118e535466a88d8e9bd3225444c888d1b2e22442f9953b1bd1464644982a9055a464490353d197f23dd49195709911a223c98d95d8a7eb3d0c9fa55f1aa8e4f2c64391612be254747ba8f9118e65c22a57d4af10ea227a90dd12b1ff6486a8f4c899111a13048f487690cda4f42956c4c1255a3b126a6c24d1a994cde99b888e9f8b06a47e25209890a145c90452bda57a433c8eb8e32a95f21d4a574dd99bb2395ab57d3c52d5d52be446889511321da444884470be63cc475f889d295e226c2028f9aa7a3226444684470be64f447904f9b87ba092c8334f49835e4cb40c75279959249e2a57c88d112217cc44c84470ed23cc424594af1e913fee5fc8f751ff5412e2fc904a9e9322644488d97088e20a47a44de9912239bc6f44ebf9132224422385f31d7e3e6c7374f31911a11fc7984f219c661214790562ba30a58aaaf8d1612be1551e7ba95469a3f3dd48a2537fa6fe347c5f1889b17f24dfcb688d1ca1a73ed43f990d2abb327f450995d8a1a7434c7da56a5950a27f444696a51ff14cde28c93369d8f225c08f81a907e23b1a848c8990cda20a48485363911a13049b188aa9d1f223c0d780ab1d1d4df68999134ad1727f4b45888c9aa331f46a8911d2e1244b46438f391b8a4df2a7fca871a49400673c8becace759cc8894d2597523494800511da6aa45546e28c869ff33fe488e55c7a75a571c94094ff1d55481e9038f46a5474a8c43a889ea6cb55949b25711913a4e3430e958eac6b06bcb1a536d90ea227aa48c6e129214a8e9518890ae1345149d6914b18fa45546458ca12e11438665390e0a54719dc2028877254606a40b6936d02665c4476a813726320fd4a378875106e3f5a951d2a310ea3af2951d46f112e4a8ca188877113a1e742a98857104a40447e687e50fce5434a45946923861224a02924d026a100493b8499276e39bc96e92df0f0e)) (q (ReplayFast.packedGroup 6 0x223c44685f32202122c9c5854d0a8e1d8c6b08ed89dd7443c8f04ed99db23baaaf7cd8f06065be4449940323ba223ca57888d07de13043b18787112257bca9982592041438644688912336226a8aad15521c15476712954f24664f2c72d94fd29f630049d6951d22aa44b49fa8f38a80710146c753f5a092451c9fa9402a0430e9c17581e907de4084a1183a703f24b8ca928d7cadf35be488e8d8f1ee60c4ca5783ef2c6e361cb2193e124ba476471a888d113a4b2c44a91dd111e1e1c26093371b1e52bc4488e6b0be6531c7f0847f2c995af612596bcadf3363c2008f72a23b226c6c78f730626477444794af111a224c88e8f731126226ca57888d11225be48cd889ca23b1e1c2608763223a04d4a9986eb27261b9cad6881b07de3da48ec8d5f02ee2254b558eb6a23b10046c75581980256049e5946d223a44b479c9049228e500c70c8d5124f558d6449812f2c69500e6509402a28f327ca014e25973e3892896cca72259524ea499146aafb55f48a1502da926450a8a2d49322894496892902caa0354048165499a9325512b15d62b113d5a06b859680a6474c8c44a4fc59f8a225a925d24b113d5396a7288949ee721d47b95153a26e454a7b9c8931b1e3dcc44e88951c563d7c7b6925d02ee05d47a88d8f060622348ee888f09821e1c99b8677295e226c3b1964910ee1b8424583ef04b24f6c87d932d278a47647758de528ea175c38d95269edb4774446888f1ee63d7c6c7889d06061e1c2608d4a9ebf10146c74e2b9ee6225481b8d8f113a0c0c7a18c75111a477444784c10f0e4cdc4fe913114264c6cb859123152e38ac8168893194e2ea489a8c8717f221dc1f78f511ebe2c2c44d8be32a261014245913722a6352c7b68ac924ba05b49c18adf2aca5ba4aec914728ca2e7c73c917317da45346009151225a3ce4824912b193e51b474e949b25023e4c94d937929fd3dce44691dd111e13043c3933713fa44c4509931b2e16448c54b8e2b205a329c5d491351b1e3dcca96925d11be05b4b2a889515922b7c89b9153206e2ba4aec94132aca4d947fd9373294e2f94b748d1f10ee2c2ca328e7917da551c44893bd1f7a223444a85f32646154c41291dd111e21cc3c38f5127522a9c55492852b2a16948d0884f10a64e9c967875d1fb23b229d4c88d23ba223c2608787266e21cc9d488771616529c5f2889526e640dc5648677194e2ea498d8a131b1e321c4fe824b1eea3d44639914d22a244b479c90492256327ca368e9d22c234945438fd5104a17cc2a98fbd2646348ca6e8b9510e25bfc9b596df0ae614744278fe526c54ea644a888f27524c449649209264617f42fc8f3aa94f22543708857294e3ba4a1c920926293fee4fe91dd14262234447931b2e1638ac5748895206e2b24aec94131752321c5fc88771eea3d448a18b0b18e651945cf8e7922e645347fd914f112245448cd912d17ca3ce45f6921b20913fee8a68ba913fa4774509888d111e4c6cb858a971c562ba444a903715925764a0988771616519473c8f7517f213043c39337190e3fec44a9037159222348ee888f09821e1c99b931b1426321c4fe87632336529c5439119293651b48aa912d1e7241248958c9f27524c4496491d1241217f4300904a9ff72f945f68ffb1d5651b454391550be644b49918f08aa5b3dcc6c7824b23ba22344478d8f112a54b4a6088911ee64dcc9de8fbd0aa617cc412887309821e1c99b889320ce415478a83dd10e2468483f8485273a563c7198e551c761bbc3fd87ff1e9e4b3c27283ef29aa54f46af96aea98310146c7552d912a40dc7b991dd111e22344fe913114264c6cb8591231c5640b44498ca71b1e21dc1f7824b1eea3d4458595132a5a3c2cb7090551abe2b24a608be511222a1441294c70be6154cafd9473090a41fc9ce94452b2a3954b7493d113fa44c48ee8a13111a223c98d970b22462a5c8938e2b205a224c43b8b0b2a262f947cc94452dd22fe489a913722a63db48a18ba91b1e321c8898e7917da50f47558c232ace2b7aa60c88d23362242a96c4051b1d5c5654294729ee7223444d919b11213aae54b8bf910ee30045858e9d1a4a396c7558f732a3a5c548aa8c732a593ade44688911d6e17ccac751dd90ea47729f0c31307de092c9f094c0a3bb4774b028ee31f222272780cfbd1122154c44685f327622094a578893035e0e9c99695b91e0239f48878e5d20f63c1c2d1859b2d9d3c5682a938a9dc758148ee8d8f112621dc7718f15184621dc5858895112627f48988a97231658148ee8d8f295e223481b8891150a17cc890941f24ba05b40bb81752cda4e0c7a6968727d22f947b6923b1b360c4c09a8ee5285a36d495b80531cbe4da4887881d242536d618993730f02497433b96611b69366e4468895277a3c54a578d8f23ba581443b8c23206e2a5c4fe8a852242507c4499131231659b49c188910be649747a68be5161605b4b4393e91eda48ec9b98fbd264605d40bb8553104a19dc0d78d9b256e014c7898e5f265a4ec47c48e2f278e1bbc8dd910f20f6168caea4d9b911a225444885f31b1e507c92e8f4d17ca224c4fe9131152e462c81b966d10ee4e0cb748ba9194e4ef478a94af23ba58146118a8522422c2c0b6968727d23db491d93731f7a2b7c564932302ee19dc0d7824b1ea2366c099932d230a) (ReplayFast.packedGroup 6 0x3e4c54291209dab224444d94471b1e225c96e888d0ec63584730848b274217cc6db88791126434c0d791bd10ea227c9da818f025e04cc76a96c6ac2b0c3c12e9614a76b227c05780ab276a4e448ec8e092716376486255f990f2226c6c78891288e225c96e888d0ec63584730848b0be636dc9d08875113e46f412c96c6a88f511c8698891112646f444685f31136122cafc544790ea227aafcc3f502da21d443c95f9208a04bc188811b288e42e2afcc3f502da514c12f825d276257e2880c89121a646f4446889b0ec6122c6c784c1220235849d0850109fa13fcabb88752a3e225c96e950d1cc21014a808dc327a654cca67959b24163d9c2ac952b21c9547e0b683f52a3e54cc376887928a546f644d8871111a17cc6c7889d0f3a215c4128553294641fc8de84c5098e20dcb0751bd913a363c446889b0ec621cc8de559b911a1304acd50d3aaee226c448888d0be6223c260876323a2122c9d0851b0a3a358488088711b1e434c447889b112222342f984c10ec64744b88887502da0fd4a8f887928a64e4ca6250d3912e4b74a8688731cc254046e193d3299e38cc869854d0ab2540c2cc94e1271555de43a889ea5774aecabb5145a28a5074a495711913a215c6c7879d111a17ccb8895df097a4402758cbe32002300475893cb2ade3622a80cd8f25ba22343b1953b1ac24eda890cc7513fa44c4891913522425404a8991532b2e452c5d494af2d965114b74928724664f2c6c493ad18024004b3994fa9b47223c7478f48aadf55bc6d195c6a0032ea48004d89913a31d46c4556f97c6226c9d6956f2b8f2ea4ae3552ba4ba54aa6c4ce271b1244b479c90491e86451a6c7cd8f23ba0c4c870901ea20322342f99100a0d341a4abc9498a3bb438444b91dd111e363c44684c110ea05b43c393c323ba223c6c790e1210e224c44a887720ae1e1c4fe9131111a4c6c509970b224644d49948a972d165a048a9889702da06a4acc8fc51d8e2c2c43a84c115c25b8c08f83f1190e4aa42028d4b1e1646bc1819185284e4cb471a8d31032e39f479692e1066a35a45648c971f925764a7b962d175255942608787080a352c1818c73184619dc5fc824b1eea3f0cabe914b22a244b479c9049228e51b49e593d12dd241a45f292872ad6591c5ca562d9136215cb168890a787227418184051a954aa620192a8a10f21d4843889d10ee363c18190e1112e224c08f83f123ba223c446816d035210149e194531a92226c87a8e64a10f363c2028d8f21c2225c0b688930352047c1f8908710ea2254446940910ee4aa2a04c87723ba43845708a97111a223c98d8d8f1126225443a8e6511362b24aec8b0b112e4f0c1818c7306320c6c5f28c2313fa44c4509970b224644d4994968b2d0250248a98ba902da06a47ff811f07e2421c76384c1190e224454295a92dd254dca7e970722965b849c982551d9e4e8ca059427265a34c45ca8f892db235a4ac08fc91b4634a4a8e56e19122209444a888d277a363c870889310ea47744478e651136225c9e1831906360c0c1f8816d2dc219dc08f81a9210e1304a57924b20ce5a4c1eb92b9271a35146ba91cf2c564cb46988d2b032e39f46b7926d07320e94947881f115206942b982d31d465964a87909ca55305b4954826521eb098c1629426a5534aa444d885702da0fc487a94531abe46bc18c93c4a55305b41f893c325525b84128831b06325a4c9e2d3c5257150266c790e120ad4ae695c94091122576c41285532bf6110499356e3ae165b8a870c87521c252bca0196f91b1e0c4c4498891111a477444784c103f60fbc0f492ff1136092c6c396bd2c6e22748ec83db24ba225441294c7259639ac2f9847f27c204d4b5894831c6a01441c28fbd0f0e4644afd92f31f6a417c7f052ffa1c252bca0196f91122223497f919b113943868708f911ea222727c8c9fd226222348ee888f2636284cb859123150a44947c887830982224425190e1280652bcb7c9039226a363c6438825112a40dc9b985f310ee154c5859513226e4d146118e6517ca3f0492e816d27064c8c5648adf27d25c24a328e252a9e4a0c80594fb2a8e4f2cb838e5b22a244b479c9049228e51b47a88c729f8343847a89345111a22547c8889123ba4384a018fc11b1d5c1e7ba9706a0174ef48058b951b2e5bfa941c88f192e3264941931110063ed482fd6c920bd3f069de93731f7a154c2f98825111e1e0c26084a307de092c7e096931e4e3c54ac795fb20fe1bbca9e917f09ca417c7a796c91c654d1644994af2df2363c8709403256e4d14a264f91911a363ca0190e104963e4444e94af2df2224444a85f30aa63c9c56489fd22624774447931b14265c2c8918877161644f493c951323362f9481b8c732bde3dd45fc92b72072321c4499715268a5114542944d27d245546c783ef1126520c54b8ac903d2092c44691dd111e4c6c50989fd28ca444cb848aa715524e9456f816302da3caca30924b1f1d455661195971c4a452caa793d10f0e4f2c99b91549e4f2254242932324ba3c528aad46d26224552b63c3ef28a65b1c92e8f26abdf477444784c11119438644d888d23ba223c870889d2bde39943aa91dd111e226c8708895111a2274af78e651122224c6c78259295e5be40fc889b280622348848ed923b2580c05c93c90ec63baa76cc89b23ba))) (q (q (ReplayFast.packedGroup 5 0x3c9c7195131a26221d444f513190f2434c89888751ea144c689890d3111e363c7e18873113a1e7443a8891104a21c495bc24b1122367c449889d0aa622342f984c11b1e52bc95b83ef1e4e463c83f91d9109e5a4cb30960300a207f409995f71ee2062c84d910f20f64b447b14d9f913a154c44685f30982363c6cf8da1088214647978ee70eba45d478796d30fca1f9c7a992a7246a3d2c8715131a1a644c443a8f50a26327f48988a13111a223c98d970b224644d454291251616544c8a98d8f0cee1e1c7e18873106e227444885f310e23fac54b8553104a21d43ce8fd509824cdc5d490d3049640dc5648f272e2a463ca22907f2aca213cae49285260e565431f8fe8a5a314743ae92d0ab932234447931b142627f458595c91b1e22743ce8dc518e6308c2608fc30f0e4cdc33b88371752434c7ba8bf91592444ca7e9069205a4f448a593cb26aa44b479c9049228e389c9d68c0120022f9442b956b23121be437e946b24124efc78f4fd5911a223c2608fc30f0e4cdc869824b10ea3d4444688911faa363c2f990d3295e0b2c33b84c11f8622743ce88250aa61d2c3a991d11eaa463c95d93b72da641548dd8f0f24ba40d471951899b1e2234245918910ae45c4a6c9358a57722742a9888d0be6363c83f91cb231e11049684fc39f8621d444f4fc39126225c4488fc321a606a40b6887510f24aeca1f4fc3911a17cc449889721a6363c41b88750cee227c0b6824b07ea21e443888731f863774a298fd72bf6227409b89210aa648a483f87eb1f425aec2208e33090a3f2c9d085e123995aee6c78871111a21cc7d08677106e17cc9688ee70e8a121423f918f2d7639ba79cc8791e71434e44990d3035e223444885f311361d8c4fe91312316448c2458d8f295e46f48808a15288e225c56f96b5206e21d496e889f23c24f9c26284c72a76370c9e98e611c76528ca6788790eaa1d3c61192051d1e4ce46d1925d02ea5394adc910f21a24e3ca555205961627f48c58ac9240a511463a8d8f1136223426384c51b86533c44f95130ec644c4891913511262f8ca578ba922a620dc8c98643172a1aeca2c96d1250e45148a5946515922a5cb525465a8ca3ac45fc9491291240d492e8edca3c3363c4489447112e4b7444d88752202224c86991bd111a17cc3b1848b295e47846b093a11b6e443c73088792bf254cc708889f1d1e58547a48175276256e27a4d3b51e913846708878117f13846446889b09161d8c44893a11b1e511c44b92dd1ac23984afc95331c22308c439887913fa2c2c54b918b23c62e542f98db710ea40dc8808a1521a621c45f18ed524ba5394564919b27e2) (ReplayFast.packedGroup 4 0x22743ce88950aa62234a6395fb20fe12148c64f4d9122225444e85531b1e22342f98fc3112604d4200889b0ec6122c7a6885724ba3f2c95693a11b6e375caef4f77880204d444b8f7703520fd482280af21a642c29e7c88d0ec61b9c9e78e609f87225443b8fc2a1a705dc055818e9f873f0c44e90d310ea3d427e1cd8f106e22347e1966126e6363c44892dd27a61e7489890d32cee521443c8d8f112222349b993bd276e38ec2f98875112606bc9b6937500a658d47dd95f727623d849ec817726463c029bac88d26e6363c44892dd27a64ef49ba93b7233a154c41285f310ea224cadb96c924163f7a9d5c89127565b2422090c2acc3598443a889eacc3434c43a96611ea22272b30d0d31f8622344498875295e44c4b3088792d1a5b12b30d6611b1e21d4869879d1ea22272b30d0d310ea3d446c7889110f2434c43a8677106e44c47e1889d2cee52148c78893035e363c44696c52cc205dcb8295f6a31f22742a988251b1e20dc44685f3298e41fc242847f231e39bc9d596c929713f7e0d7889f1b1e2234b62925d02ee3f7c8ec96612c7e0134afb5131a1a644c443a8f50a263227443c888d112217cc4388fc3111e154c412913110ea363c3ce92dd26da21cc869824b1b3e4adc6c7936d049622343ce937327a6223ca4792bf2c96)) (q (ReplayFast.packedGroup 3 0x3bc46c792dd10ea4f3c9da4f779f86224c43b8d4b10ea3dda6a5cfc3112610048c78309295e352c0bb81751b79352e8c78fc308020c24447888d09821e1c43a8d4aa31f3f0c44a8893080222744488135231e209499b8f4d035e22342f98f6924ba05b444b932310ea472c8ec96bca397363c44e879d112a154c44685f323963f0a8c7c8911ed23d347e1816d112e10048c7887523b25af299bcf6902da225c4488f4d1f861004446888f09821e1c99b889d1f862094a63887523b25af28e5d4c723964eac7d9518f912a22742a9888d0be6363c412879d298e19dc8c792209ed33f0c2008f4d049621d47b454c79b1e) (q (ReplayFast.packedGroup 1 0x100409a918f1a9606bc869922d02ea5aaa916c89310ee352c7e18401231e22449168f771de622347e1813508024ab444a888d0be6226c3b1848b1b6e) (ReplayFast.packedGroup 0 0x112a3f0c95188929f873f0c43a889e9f873f0ca57889310ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008008000000040000000000000000080008000000810100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008008000000040000000000000000080008000000810100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008008000000040000000000000000080008000000810100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 59, 87, 103, 174, 207, 219, 235, 251] 0x800080008008000000040000000000000000080008000000810100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
