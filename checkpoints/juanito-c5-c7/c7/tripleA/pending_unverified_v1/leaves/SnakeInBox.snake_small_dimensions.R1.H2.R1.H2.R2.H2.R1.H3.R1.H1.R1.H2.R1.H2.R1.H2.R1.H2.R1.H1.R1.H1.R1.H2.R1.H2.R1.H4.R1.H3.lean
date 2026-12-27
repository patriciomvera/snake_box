import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x10960b414)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be1842f85b) (leaf 0x1e23b4688cd))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x13766727e)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x11e22443883) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x11fe3846e)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1e43b837) (leaf 0xc5d84306))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x1656c3298)) (leaf 0x4e01c)) (.fork (leaf 0x15a29451885) (leaf 0xf35df258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x113e2043e)) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a432829) (leaf 0xba56d2d8))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x14d69328a)) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x13225c43817) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x12c651278)) (leaf 0x1ea394718c5)) (.fork (leaf 0x1fa2043e87b) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x181efc2a8)) (leaf 0x1a624c29813)) (.fork (leaf 0x17a2c4568a5) (leaf 0xfcdf225c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 25 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 38 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 31 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 44 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x10de14426)) (leaf 0x19a31442845)) (.fork (leaf 0xd219431825) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x14267d284)) (leaf 0x1fa3e47a875)) (.fork (leaf 0x15a27446885) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x126e46274)) (leaf 0x1c237468861)) (.fork (leaf 0x1f22043c869) (leaf 0xccd92242))) (.fork (.fork (.fork (leaf 0x19216424809) (leaf 0x173ee02a0)) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1722c454829) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x119e2c26e)) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b42682d) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1576a7290)) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1422744d895) (leaf 0xee5d5254)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x130e5a4b2)) (leaf 0x1f23c474869)) (.fork (leaf 0x1021fc3c861) (leaf 0xd85a9248))) (.fork (.fork (.fork (leaf 0xf21842c849) (leaf 0x2b7)) (leaf 0x1d638c35863)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1035ff260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 26 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 41 6 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 4, 100] (by decide)),(inc h 55 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [88, 92, 20] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 30 2 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 47 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 36 6 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 60] (by decide)),(start h 3 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x10be10266)) (leaf 0x19a32462885)) (.fork (leaf 0x1c22043085d) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x13be70280)) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x19226444885) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x13a844)) (leaf 0x1fe3846f89f)) (.fork (leaf 0xee19c2b837) (leaf 0xc958b240))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x16c6d129c)) (leaf 0x6604c)) (.fork (leaf 0x15229c51827) (leaf 0xf55e33c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11662526c)) (leaf 0x1ba35469895)) (.fork (leaf 0xf61ac3184b) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x15369f28e)) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1722844c895) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x13d84a)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1021fc3b85f) (leaf 0xd55a3344))) (.fork (.fork (.fork (leaf 0xb215c29847) (leaf 0x15787e)) (leaf 0x19231c24847)) (.fork (leaf 0x1e2304588ad) (leaf 0xffdf825e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 26 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 48 [46, 64, 112] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 39 7 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 29 2 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 46 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x11161b268)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xee19c31847) (leaf 0x11b886))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1448d8)) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a2644a815) (leaf 0xe55c3250)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x12964b494)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd0599244))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x17aeee2a4)) (leaf 0x11e21c07807)) (.fork (leaf 0x1d62ec568ab) (leaf 0xfa5ed25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x11de34270)) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21d42a835) (leaf 0xc257d23c))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x15e6b5294)) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1c22844e899) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x133e604be)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x11621441803) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822f45d8ad) (leaf 0x106605262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 27 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 34 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 49 6 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 37 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x10a60d418)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1be1fc2f84f) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1408d0)) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x3185309611021c41006) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x121e3c272)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1ee1e43b837) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x168eca29a)) (leaf 0x60040)) (.fork (leaf 0x1ca2a452885) (leaf 0xf45e13c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x114e22442)) (leaf 0x1e238468891)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xbb56f238))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x15069928c)) (leaf 0x1fa3ec6e8bd)) (.fork (leaf 0x1422644b895) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12d653278)) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021fc3d86f) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1857032aa)) (leaf 0x1c628c31823)) (.fork (leaf 0x1de2bc5388f) (leaf 0xfddf425e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(inc h 52 6 (by decide))⟩,(filled h 31 (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 45 6 (by decide))⟩,(up h 126 [125, 110, 94] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x10f617268)) (leaf 0x1151c5)) (.fork (leaf 0xca18c22825) (leaf 0xb5d642c6))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x145683286)) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a625c4a893) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x128649490)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1776e72a2)) (leaf 0x10a20c02803)) (.fork (leaf 0x15e2b45582b) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x11be3026e)) (leaf 0x1f23846c899)) (.fork (leaf 0x1de1fc3782f) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x15aeae55a)) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x17a2744a81d) (leaf 0xefdd8256)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x13e8cc)) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021e430841) (leaf 0x12581a))) (.fork (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2bf)) (leaf 0x1722dc4c897)) (.fork (leaf 0x1822e454899) (leaf 0x104e02262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 27 2 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 42 5 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 34 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 48 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 37, 61] (by decide)),(start h 7 (by decide))⟩,(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 92 [96, 84, 76] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x10ce12422)) (leaf 0x1ca32462885)) (.fork (leaf 0x1c61ac33863) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x13f6774ec)) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x15623c45883) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x124e42482)) (leaf 0x116a2b)) (.fork (leaf 0x1f22043c877) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x16fed829e)) (leaf 0x7c078)) (.fork (leaf 0x16e29c51827) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x11862926c)) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1b43582d) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1546a1540)) (leaf 0x1fe3dc778df)) (.fork (leaf 0x3605009912c25044018) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x12fe584ae)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xd65a5348))) (.fork (.fork (.fork (leaf 0xae14c23817) (leaf 0x158900)) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762d459833) (leaf 0x1015fb260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(prev h 40 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 33 3 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 59 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 46 7 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(prev h 36 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x112e1e26a)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a433849) (leaf 0xb85692d0))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x14585a)) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x16e2644b893) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12a64d498)) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0xda1342580d) (leaf 0x17e6f52a6)) (leaf 0x12223c0880f)) (.fork (leaf 0x1d62b45582b) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11ee3646a)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x161ebc296)) (leaf 0x2023e4788c1)) (.fork (leaf 0x1822844c821) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x134e624c2)) (leaf 0x1fa3c47686d)) (.fork (leaf 0x3105209411822042804) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x108609264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 28 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 34 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 31 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 50 6 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 37 7 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x109e0c416)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x2023fc708df))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x13866927e)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x12e23c43883) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x120e3a272)) (leaf 0x1fa3744e85d)) (.fork (leaf 0xf21dc33837) (leaf 0xc6d8630a))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x14d86a)) (leaf 0x5a034)) (.fork (leaf 0x15a2a452885) (leaf 0xf3de03be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x114621440)) (leaf 0x1e234466851)) (.fork (leaf 0xf21a424829) (leaf 0x11c888))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1468dc)) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16e2644b817) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x12ce52278)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1fa2043e875) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x1558fa)) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2b44682d) (leaf 0x12f82e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 38 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 32 2 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 35 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x10e615428)) (leaf 0x1aa31442845)) (.fork (leaf 0xea19431845) (leaf 0xb4d622c2))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x143856)) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x15a2344280d) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x13b8c6)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x151872)) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1d22e454829) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x11ae2e26e)) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1fc37867) (leaf 0xc057923a))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x157ea8290)) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12b826)))) (.fork (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x13165b4b4)) (leaf 0x1e23a464869)) (.fork (leaf 0x1021fc30841) (leaf 0xd95ab248))) (.fork (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x2bb)) (leaf 0x1722a44c889)) (.fork (leaf 0x1f22e45b899) (leaf 0x131832))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(prev h 26 7 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [92, 116, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 47 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 36 7 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 108] (by decide)),(start h 5 (by decide))⟩,(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x10c611420)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1c21842c821) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x13e6754e8)) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x15226444809) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x124641274)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1f21e43b875) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x14f86e)) (leaf 0x73)) (.fork (leaf 0x1ce2a453827) (leaf 0xf5de43c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd618c2582b) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x153ea053e)) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1b22e44c895) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x12f65727a)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xd5da4346))) (.fork (.fork (.fork (leaf 0xb215c29817) (leaf 0x18c7112ae)) (leaf 0x19a32c2684b)) (.fork (leaf 0x1e22c456831) (leaf 0x130830))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 26 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 40 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 33 2 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 54 0 (by decide))⟩,(forced h 56 0 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 46 6 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 76 [74, 92, 108] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13583a)) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0xce18c23827) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x14968b288)) (leaf 0x1f23d4748b9)) (.fork (leaf 0x13225442815) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x129e4c496)) (leaf 0x1ca38c51863)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x1538f6)) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d62b45588b) (leaf 0xfadee3da))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11e635270)) (leaf 0x1fa3846e8db)) (.fork (leaf 0xfa1d432835) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x14b866)) (leaf 0x2023f4788c1)) (.fork (leaf 0x1c22844c891) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1346614c0)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x12621441803) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x17a2ec5689d) (leaf 0x107607262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 43 6 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 34 6 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 37 6 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x10ae0e41a)) (leaf 0x1822fc50841)) (.fork (leaf 0x1021842f859) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x13ae6e280)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x13224444885) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x122e3e272)) (leaf 0x1c237c6b85f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x14e86c)) (leaf 0xc3)) (.fork (leaf 0x1ca2b452885) (leaf 0xf4de23c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x115623444)) (leaf 0x1b634c49853)) (.fork (leaf 0xf61b435863) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x14785e)) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1722644b895) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x12de54278)) (leaf 0x1de39c718c7)) (.fork (leaf 0x1fe2043f87b) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0xea15429845) (leaf 0x188f0a2ac)) (leaf 0x1021fc2083f)) (.fork (leaf 0x1e22c4578ad) (leaf 0xfedf625e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(prev h 25 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 39 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 32 1 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 76 [75, 74, 92] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x110619268)) (leaf 0x19231c43847)) (.fork (leaf 0xee1a433863) (leaf 0xb6d662ca))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x146685286)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x13225449885) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x128e4a492)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1528f4)) (leaf 0x11221404805)) (.fork (leaf 0x15a2ac5188b) (leaf 0xf95eb3d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1388c0)) (leaf 0x1c23644c859)) (.fork (leaf 0xfa1e43a835) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x14a864)) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13365f4bc)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x10e21441803) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f23645c899)) (.fork (leaf 0x1f22e454899) (leaf 0x105603404))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 27 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 42 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(prev h 34 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 37 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 92 [84, 76, 124] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x10d613424)) (leaf 0x1aa33462885)) (.fork (leaf 0xda1a432863) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1428d4)) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x15a23445885) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x125e44274)) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x1021e43a859) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0xb214424847) (leaf 0x150870)) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1d22e4548a7) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x13783e)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1b43284d) (leaf 0xbe57523a))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1488e0)) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1306594b0)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xd75a7248))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x2b3)) (leaf 0x1ca38c32863)) (.fork (leaf 0x17e2e45b837) (leaf 0x1025fd260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 44] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [83, 92, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 36 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(start h 1 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x11361f43c)) (leaf 0x1de3446788f)) (.fork (leaf 0xd219c24829) (leaf 0xb956b2d4))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x14c69128a)) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x13e2644b817) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x13c8c8)) (leaf 0x1d2394718c5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1548f8)) (leaf 0x15e23c1780f)) (.fork (leaf 0x1622b45588d) (leaf 0xfc5f125c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x11f63746c)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfe1e43b867) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x14c868)) (leaf 0x42004)) (.fork (leaf 0x1c62ac51883) (leaf 0x12c828)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x13f8ce)) (leaf 0x1e23b45686d)) (.fork (leaf 0x3105209411021441004) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1fa3045e89d) (leaf 0x108e0a412))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 28 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 44 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 31 6 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 1 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 94 [96, 78, 126] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x109e0c264)) (leaf 0x1822fc5d83f)) (.fork (leaf 0x1be1842f857) (leaf 0x1c237c6e8db))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x137e6827e)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x12e23c44887) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x139842)) (leaf 0x1fa3746685d)) (.fork (leaf 0xf21dc33857) (leaf 0xc6585308))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x165ec4298)) (leaf 0x54028)) (.fork (leaf 0x16a2b4548a5) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x11462126a)) (leaf 0x1e2384688cd)) (.fork (leaf 0xd219424829) (leaf 0x11c808))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x14685c)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x12c6514a0)) (leaf 0x1ea394718a5)) (.fork (leaf 0x1fa1f43d875) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x15587a)) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2c45682d) (leaf 0xfcdf23e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 38 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 19 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 35 4 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x10e615266)) (leaf 0x1ca35462845)) (.fork (leaf 0xda19431825) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x142e7e284)) (leaf 0x1fa3d45a875)) (.fork (leaf 0x19a2b446885) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x13b846)) (leaf 0x1c234450861)) (.fork (leaf 0x1f22043c859) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x173ee05be)) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1722a444829) (leaf 0xf7de83ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x11a62d26e)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1de1fc3786b) (leaf 0xbfd7823a))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1576a754c)) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1422744d88d) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x13165b27a)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1021fc3c841) (leaf 0xd8daa248))) (.fork (.fork (.fork (leaf 0x1b21842c849) (leaf 0x2b9)) (leaf 0x19a31446885)) (.fork (leaf 0x1722dc54899) (leaf 0x103e00260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 26 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 41 7 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 55 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [92, 68, 20] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 47 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 108] (by decide)),(start h 4 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 92 [91, 84, 76] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x10c611266)) (leaf 0x19a32462845)) (.fork (leaf 0x1c220430859) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x13be704de)) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x13222442809) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x13a8c4)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1021e43b875) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x16ced229c)) (leaf 0x70060)) (.fork (leaf 0x16e2a453827) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x116e2626c)) (leaf 0x1ea354698c5)) (.fork (leaf 0xf61ac3182b) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x153ea028e)) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1b22844c895) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13d8ca)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1fe2043f877) (leaf 0xd5da4246))) (.fork (.fork (.fork (leaf 0xee1642b853) (leaf 0x1578fe)) (leaf 0xf21a42c849)) (.fork (leaf 0x1e22c456891) (leaf 0x1005f925e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 48 [44, 64, 112] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 39 7 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 47 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 46 6 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x111e1c268)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xee19c31827) (leaf 0xb7567236))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x148e8a288)) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1aa2644a885) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x129e4c276)) (leaf 0x1d639471863)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x153876)) (leaf 0xd212414809)) (.fork (leaf 0x1762b45582b) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x11de34466)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ea1e43a835) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x15eeb6294)) (leaf 0x2023f4788e1)) (.fork (leaf 0x1422744c821) (leaf 0xf15db256)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x13466127c)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14624c42883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1fa3045e8bb) (leaf 0x106e06262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 27 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 43 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 31 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 49 7 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 37 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 94 [93, 96, 126] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x10ae0e264)) (leaf 0x118a2f)) (.fork (leaf 0x10aa13) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x13a66d280)) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13222443885) (leaf 0xdedb636a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x12263d272)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfe1dc33837) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x1696cb29a)) (leaf 0x43)) (.fork (leaf 0x16a2b452825) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x11562326a)) (leaf 0x1e238468851)) (.fork (leaf 0x107169) (leaf 0xbbd70238))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x150e9a28c)) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x13225c4a889) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12d6534a4)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1021fc3d85f) (leaf 0xd45a1340))) (.fork (.fork (.fork (leaf 0xb215429845) (leaf 0x15687c)) (leaf 0x15229c14827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0xfe5f525e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 25 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 39 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 32 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 45 7 (by decide))⟩,(up h 126 [125, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 35 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x10fe18268)) (leaf 0x19e32463847)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb65652c8))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x145e84286)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a626c4b893) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x128e4a276)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x152874)) (leaf 0x9211404805)) (.fork (leaf 0x1762b4558a3) (leaf 0xf8dea3d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x11c63126e)) (leaf 0x1f23846c859)) (.fork (leaf 0x108a0f) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x15b6af55c)) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xf05d9256)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x13365f27c)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x14621c42883) (leaf 0x12589a))) (.fork (.fork (.fork (leaf 0xf616c2981b) (leaf 0x63e)) (leaf 0x1c236450899)) (.fork (leaf 0x1f23045c899) (leaf 0x105603262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 42 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 34 4 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 48 7 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 37 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 61, 13] (by decide)),(finish h)⟩,(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 92 [96, 76, 124] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x10d613266)) (leaf 0x19231442845)) (.fork (leaf 0x1c61ac31823) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x142854)) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x19623c45883) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x125643274)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1021e43a869) (leaf 0xcbd90240))) (.fork (.fork (.fork (leaf 0xb212423845) (leaf 0x1706d929e)) (leaf 0x7f07e)) (.fork (leaf 0x1ce2dc53827) (leaf 0xf6de625a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x118e2a26c)) (leaf 0x1ee35c69897)) (.fork (leaf 0xda1ac2682d) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x148860)) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1762744d81b) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x13065927a)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x124818))) (.fork (.fork (.fork (leaf 0xee15c29817) (leaf 0x18ff182b0)) (leaf 0x1b634c2d853)) (.fork (leaf 0x1762cc51893) (leaf 0x101dfc260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 26 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(pinD h 41 0 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 44] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 62 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x11361f26a)) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21a433829) (leaf 0xb8d6a2d2))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1458da)) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x13225c49817) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x13c848)) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd259d244))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x154878)) (leaf 0x13e23c0f80f)) (.fork (leaf 0x17a2c4568ab) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11f637270)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x108175) (leaf 0xc458123c))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1626bd296)) (leaf 0x2023e478881)) (.fork (leaf 0x1c629c51883) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x13f84e)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3105209411821441004) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x1fa3045e8ad) (leaf 0x108e0a264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 28 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 50 7 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 94 [96, 86, 126] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x10a60d264)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1be1fc2f857) (leaf 0x2023fc788ef))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x140850)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x14e23c43883) (leaf 0xde5b524c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x12163b272)) (leaf 0x1fe3846f8db)) (.fork (leaf 0xf21dc2b837) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x14d8ea)) (leaf 0x5d03a)) (.fork (leaf 0x15a2a452825) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x114e2226a)) (leaf 0x1e2384688c9)) (.fork (leaf 0x1d21e434829) (leaf 0xbad6e238))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x14fe9828c)) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x1ae2644b817) (leaf 0xe8dca252)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x12ce524a2)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xd3da0246))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x184f022aa)) (leaf 0x1422741081d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12f8ae))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 45 5 (by decide))⟩,(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 35 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x134838)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xea19431825) (leaf 0xb55632c4))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1438d6)) (leaf 0x1161f5)) (.fork (leaf 0x15a2744680d) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x128649276)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x176ee62a2)) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0xf85e93d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x11b62f26e)) (leaf 0x1c236464899)) (.fork (leaf 0x1de1fc3784f) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x157ea854e)) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1ba2744a88d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x13e84c)) (leaf 0x1e23a454869)) (.fork (leaf 0x1021f43c841) (leaf 0xd9dac248))) (.fork (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2bd)) (leaf 0x1722d44c895)) (.fork (leaf 0x1f22e45a899) (leaf 0x1318b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 42 1 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 34 3 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 56 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 47 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 61] (by decide)),(start h 6 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x10ce12266)) (leaf 0x1aa32462885)) (.fork (leaf 0x1c220430851) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x13ee764ea)) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x11e23445883) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x124e42274)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1021e43b869) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x14f8ee)) (leaf 0xf3)) (.fork (leaf 0x16e29c51887) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x117e2826c)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1546a128e)) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1b22e450899) (leaf 0xec5d1254)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12fe5827a)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0xd65a5246))) (.fork (.fork (.fork (leaf 0xee17c2b853) (leaf 0x158880)) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1e22c454891) (leaf 0x1308b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 48 [40, 64, 112] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(prev h 40 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 54 1 (by decide))⟩,(forced h 56 1 (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 46 7 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 76 [80, 92, 108] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1358ba)) (leaf 0x1181cb)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x149e8c288)) (leaf 0x1f23a45c879)) (.fork (leaf 0x13225c49887) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x12a64d276)) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0xba1342580d) (leaf 0x17def42a6)) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2ac4582b) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11ee36270)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d42a835) (leaf 0xc3d8023c))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x14b8e6)) (leaf 0x2023e4788e1)) (.fork (leaf 0x1c230450899) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x134e6227c)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x14621441803) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1328b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 28 1 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 43 7 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 37 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0x1338b6)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842f851) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x13b66f280)) (leaf 0x1e23bc748d1)) (.fork (leaf 0x15226444885) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x12363f272)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x14e8ec)) (leaf 0x64048)) (.fork (leaf 0x15a29442825) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13683c)) (leaf 0x1ba354698c5)) (.fork (leaf 0xda1ac3182b) (leaf 0xbc571238))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1478de)) (leaf 0x1fa3745e87d)) (.fork (leaf 0x1722844c897) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12de544a6)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1021fc3b86f) (leaf 0xd4da2342))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x188f0a612)) (leaf 0xa213424845)) (.fork (leaf 0x1e22c4568a9) (leaf 0xff5f725e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 39 6 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 35 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 126 [110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 80, 92] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 35 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x110e1a268)) (leaf 0x1d2324638c5)) (.fork (leaf 0xd219c31827) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x144858)) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13a2644a885) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x12964b276)) (leaf 0x400708de1b836068060)) (.fork (leaf 0xfe1f43d83b) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x17a6ed2a4)) (leaf 0x6a0940a805)) (.fork (leaf 0x15a2ac5182b) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x11d633270)) (leaf 0x1b23244c859)) (.fork (leaf 0xf21d432835) (leaf 0xc1d7c23c))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x14a8e4)) (leaf 0x2023fc788e1)) (.fork (leaf 0x1c22844f899) (leaf 0xf0dda256)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x133e6027c)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c42883) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x105e04262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 27 5 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(inc h 34 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(inc h 31 2 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 37 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x10de14266)) (leaf 0x1ca33462885)) (.fork (leaf 0xea1a432863) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x141e7c284)) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x15a24446885) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x126645274)) (leaf 0x1c237c68861)) (.fork (leaf 0x1f22043c875) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0xd214424845) (leaf 0x1736df2a0)) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1722a452829) (leaf 0xf75e73cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1378be)) (leaf 0x1c23646b899)) (.fork (leaf 0xda1942682d) (leaf 0xbed7623a))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x156ea6290)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x11719b) (leaf 0xeddd4254)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x130e5a27a)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1021fc3e841) (leaf 0xd7da8248))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x2b5)) (leaf 0x1ce38c33863)) (.fork (leaf 0x1722dc53897) (leaf 0x102dfe260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 26 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 41 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 52] (by decide)),(inc h 55 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [82, 92, 20] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 47 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(start h 2 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x113e2026a)) (leaf 0x1e2384688cf)) (.fork (leaf 0xf21a432849) (leaf 0xb9d6c2d6))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x14ce9228a)) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x16e2644b887) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12be50278)) (leaf 0x1d2394718a5)) (.fork (leaf 0x104a07) (leaf 0xd2d9e244))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1816fb2a8)) (leaf 0x19e23c2780f)) (.fork (leaf 0x17a2b45588d) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x11fe38270)) (leaf 0x1fa3846e85d)) (.fork (leaf 0xfe1e43b857) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x14c8e8)) (leaf 0x4c018)) (.fork (leaf 0x15229451885) (leaf 0x12c8a8)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x136e6627e)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1c2374688cd)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x10960b264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 44 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 11 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 38 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d22599cae30e8d27be4f78728966327bc3934b2f93de1c92596c9ef0e452cae4f7872095d32ba438b4b2995d21c52572cae50df12c9e57286f695c32b843674b2595c21b3257acaf50d652c8e57a86b093e327c43514b2193e21a82558cab10d252c7e558869095bb2b743414aef95de19c258ecaef0cdd2abe557865e96372abc32e4a5d94ba18d258cca5d0c652b6656c8622962f2b643104b1593ba1832589c5970a492c462c68434961f16342134b0d8b16061a585c58b00192c262c984a5094e29e43018aa6960f04e42c24b0582ba0512581c0e50b052c062ca85990a4209e257fc3e50b312bf60ba858895f70e441ca8aaa95f3163c221844b0b2205fc0d14af7888613ec2884af18a3e148409a4ab791f62adc47e4adb8f8a2ad43e34ae995ca1bf45748ada95cb2b845728af095d32b9457486d495c32bd457086b495cb2b8457286b895eb1ab43578af395e61604198857e95e701142be83350afd2bc636886db0dc52b8657089f10d492b865708ab10d292b8656e8ae10d092b765778add0ce52bbe335866d15cf2b9c193858095cf00c4192857c95d72b8c575875095c71d0c55d874495d72bac5748ae50e7e1cbc36d8ae30dca1b4c36a86c50d6e1abc1a4857e95c727bc5758add15c22ac457289f10e7e1b6c3a0872915da1c5437d8ae30ce61a1457386950d4a1ae2576c72f0e5a1c0c2e3870495cf2b745708ab113e21cbc39686fb0dfa1ba437586e30da22b8c33986850d2a1a9435a86ad0d5e01841b0858095c71bac374872f0e5a19ac336806306c61602575c9ef15d61caa4f7c71d15661c7a575caeb15ca2ba438c871b0e061c144f786b70daa2b6c37d8adf8dd217143754adb8db61b924f7c7050e061ab42e186ae95d32b9457486bc95cb2b944f886a695cb2b94558869695cb2b84572868695d72b745754ae195ba2b8433a4add95ba2abc3304add95ba297456c864b0c9a190c32286350c42186c2d6861c95d72bac5708ae515d227c455887010db61b9437f86eb0dd219d434386970d4e1af436a86b70d721ab435786a50d2a1a14339866b0cda019c1b2858095d32ba44f886a895d32ba4558869895d32b94574868895cb2b84572867895c32b84557866295c32b74570865095bb297456e863694bb18bc556863095d72bac36d86e695d72bac5728ae913e22ac45578add0dae1b6436186c514ba198c33c86890d321aa435d86bd0d5e1a9c34b86870cea19844f786370c9619141a5857e93df18bc4f7863094bb2b8456e864f0ca2191431b8a5d0c612bae57589f115622ba45728aaf15c22b7456c86bf0d821ab435486990d1219dc33c866b0cc6193c32886430c72004430d862095cb2abc5728664955f1964557865a95d727c457586aa93e31a7455c869e95d72ac4575869a95631a34558868e95d72ba4575868a95d32ba4572867b0cfa19ac332865913e2196a575caeb15d219fa575caeb15b619a2575caeb15be195a575caeb15c61902575caeb15ce18b2575c9e913ce1862574cadb15ca199a56dcadf15b6195256fcae315be18fa571cae715c618aa573c9e713ca185a572cadb15c2194a56dcadf15b618f256fcae315be18a2571c9e513c61852570cadb15ba18ea56dcadf15b6189a56fc9e313c2184a56ecadb15b2189256dc9e113be184256cc9df13ba183a56acad513512b5e4d38ad58b2a2692564cac9111d2b4e564888c95a32b244454acf95922222566cac9110d2b2e4428ac98b16220a563c0090bc2002a562c0090bbe002a561c0090bba002a560c0050bb6001a55fc0050bb2001a55ec0050bae001a55dc0090b92002a55cc0050b82001a55bc0010b7e000a55ac0010b7a000a559c0010b76000a558c0010b72000a557c0010b6a000a556c0010b62000a555c5970b1a169a554c5950b161692553c58d0b2e168a552c58b0b2a1682551c4e900152a86267800a953f13340054a9d8996002a54dc4c900152a66263800a952f130c0054a958982002a549c4bf00152a4625e800a951f12ec0054a8d801612e40044a8b801612dc0044a89801612d40044a87801612cc0044a8588e6001a541c471000d2a0622d800694ff11640034a7d88ae001a53dc453000d29e6228800694ef113c0034a75800e11340024a73887a000a538c3c9000529be1be800a94db0dec0054a6b8656001a534c329000d299e18d800294cb0c640014a63862e000a530c3070005297e182800294bb0c0c0014a5b8602000a52cc2550011295e129800894ab09440044a53849e0022528c24d0011293e11a8008949b08cc0044a4b84620022524c22f0011291e1168008948b08a40044a43844e0022520c225001128fe1118008947b08840044a3b843e002251cc21d001128de004821b001528d60048219001528ce0f58004946307a40024a2f83ce0012516c1db000928ae0ec80049453075c0024a2783aa0012512c1d30009288e0e88004944307340024a1f8396001250ec0050392001a50dc1c3000128660858000942f04240004a15812a0022509c093001128460488008941f023c0044a0d811a0022505c08b001128260448008940f021c0044a0580fa0002501c07b0001280601f800493ff00f400249fd807600124fdc039000927e601b800493ef00d400049f5804a00024f9c023000127c6010800093df005c00049ed802a) (ReplayFast.packedGroup 6 0x15f2662c4330b1d330e218858e99830c4c2bf4a618872164252dca5b14c20e9a62bc56f0a22315c28a4cbf957a115265ec15d02c6161c29f859a977708fc14b8bbb028932ee0ae83f90b0d32e6284850b0b3d32de22384e30a2132d6562823694bb29743244be797ce1f62659cbe70fb532c65f387dc995f209c4154cad904e20b2655c827105132a64278852994f213c42a4ca5909e2142627cc4f10c5328e62788649943313c4304c4d989a247a625cc4b128d31266248970988f311c4c04c45988a2622620cc41135d30fe61f89b696fb2df44e34c9f97ce1f7a64ecbe70fc1326e413882e9933209c4184c97904e20ca64ac84f10ad324e42788589923213c42d4c8f989e219a646cc4f10d1322e6268920991331344914c8798962522642cc4b1295320e62489729903311c4c14c7f988a262a63ecbe70fc531ee627886a98f32df44e44ae395c61d8263bcc41136131d661f89b895d72bac3bd4c7387720ebc5554c71847602fc0714c6f812e027c5544c6d87ca1662635c26304ca2aa2634c41909e61312633c2ef05d6167a632cbef02a9318e2c2804716a93186155859898bf020c2c984670afd3176237857e98b713dc1ea851098b305740bb4c5789b22ed2505c45f170931462c8803318a216425c9cb9314162d5262ac3e30b05314e0208aa498a306fc0cf81bc93f727ec5524b29824a02645f84ae985fa15f258bc599048a0a9256cc38707062e62557c30f0626160c04d8aae95db2d7c2c74aaf82260372577c05b154927be36d86e095d72bac571cae313de2b8457a89f115622b745778aaf14ba19243228aed0b062b642be801f0c852b664f78ae115ea27c45588add15de2abc52e86490c8a15fc189864295db27bc5708af513e22ac456e8aef155e297432486450c860c542bf49ef93de2b9436d86e093df27bc39e8b310e762bb43884a5d94ba2b6458a860b0c122c5c30d85a90c3927be4f78ae9164e1bac3748b290e0617143824be78fae0f543ea4c4f989e161c5f3858910be058442e4c4f989e166c42f840510b92f9e42f8be710b9313e42f816b10b9313648d8abd1239312e6258591189a164c23e89449897312c2c0894503fa250a626cc4b0b0225140fb8942989725142428942989325b4561896e988f25fc5bb897c988b2614563898696fb270c4e28b7d188715142c34b7d938a2f2c4e14c41935631042cc8b7d135931064d58521135930fe4d98b61136930f608e8134987704cc2c24c39865a2a9a61bc4dd0a3130d606180bb0b3930ce4488413112530c645188a5085a10ac2cf4c2f95822a9a616c9d313a930ae2cc8285055130a60ab8586984f02d4058859c984b064c2ce4c23816e03145544bc5838e2f12610c5150bde146260fc6c3068a1b1260ec76507261d9a60dcb770a2d306617c857c982f2d846084c15834a16ac5a64b7789c22ddc2cc4c13955e2bba608c5670b352dce20e8b7297bf161408e8bde981f161404d8bf0981b224421088929817228c452818f032e1672604c10d0b3930162c0858717de301415a8150980f04745834c058b022fbc552804100ed300e51381429803161c093805102b12ffe2c08bb900ea011c5f74bfd86720d0c5534bfb805e010c5dc4bf98ad2166a5fbc59b0ac617e42b44bf5808615f25f9c44709492fc609b858497df014402b8aa497db13ec221851497d702fc0598aa897d3161408e813697cf05a4201858697cb16642b6852b0a712f8e2cc85710a712f862c4808302e52e3e02e8b8f15492f7e04d8b06961b163c2be841b14422c34580818904d609ea5eec0b9017a16725edc1550b0d2f6628c85f30a252f5e2c0802f00e52f565da85130a2a13442778aaa97a7110c2258bd1837616425e7c5170bfa14525e6c0cb15512ef627e8261177a14425e5c5410576166a5e4c1bd0b212d865b082890b312f1e03c8580978b11142c84bc3854e16625e0c1550b0d2efe0ff81f503f6164c2528bbd888616425ddca0f15512ee60388580976f068c2c74bb58a0a14045554bb38b26129430284ac97630b7c5d7c15f02e92eb6283850315552eae06f8582970f137c5c3858297472e8c4944ba1974225e25d4cba312552e9e5d1892c974b2e844bd4ba3924a2afc4934ba192ea2b144bb4b9f82c605025b7c3b116dd2e5e1f583ed172e16225bfcb7f12792e765bf893e97372dfc4a04b99826616125cbc58302262c0a5cacac304552e061f38b810b092e4e2c2826d02652e460708582971f0d6c02f8586971b06a42c74b8b888212925c4c1a70b1d2e1e26f84e101c12e1623a847b154d2e0e2c28b81823a2c1a5bfc939158224ea5bec27316f7148c2c24b7981da161a5bbc24709ce160a5bac48d154d2dce28e848108a92dc62b2859a96df0eac5554b6d8056009c2ce4b6b958613c420f84c496d302141b9858096cf121c5534b658b36154424d856496c70eb41da8aaa96c314b4147859a96bf1394223851096bb129c2c94b5b81d203b45544b59958a2aa25abc50509a2145a5aac1350b092d4e05f814496a315e42bb8589169f020c2c94b4d8356163a5a5c9db13d52ade55b890496932adc4814b47956e24025a2cab711fd2b6e56d87d296872b6c3e84b4195b61f3a59fcadb0f992cf656d87ca96772b6c3e44aeb95d61d8a571cae30e9d2ce6571874c966f2b8c3a54b3595c6)) (q (ReplayFast.packedGroup 6 0x33e400d8c089a7f2fac0a04d3d8afa2ba42f18cd89a77104469a4d39823e2c1a69bc5850b0201046698a011a1d34d65798043183130e61998c389a6725344a78d2b892e34aa698ca2d028d34be121823d155134b64cb850d13292ad66608311171129b653682ef14de0bac6338cb9156930d63008512984f309c61a8aa89a5712545534a2f945e2a92693c8b511622c546934d298682167a693c8c9118a237c46d8c9f193a243c4868d1913e2258459d4d258b062fac67c4add8622330a660c01f198215f263fcb5d14fa2c2259ac1e508d61662640c8bf11b12e9645f88d4990f225c4534acb912e22b25d4cba9159532866508aca995b1fec6564cab8ff632aa5f3cbe70fd5312e3c1879c991f1e0c3d14b1f8eb21daa599c7590ee131de63b8b3296572cac5994ca5994a2c7c6478ba997522e6e5cd8c4b190e2e94623cc47190231166228b3518ee31fa634c4d718d131de4f78c7698b331642c44a5d94ba2b72592ca5d16492b8652e8ae09a37297468d4ca594ba329258fca5d163d323e52e8c8e975329745d44b9b94ba2e6a625ca5d1895321e52e8c86974b29745d24c4794ba311a640ca5d1901311652e8c44966b297459a4c7f94ba31fa63bca5d18ed304e52e8c1293df29744f74d23881610da690c4990851347e105800e9a3b09ac1254ae5857e02b2570cae115c9346e57086f2964b2c9468d4c1398261bba56ecadd0ddd346e56e86f493df2b744f74c7998f2273a590cc7913992b564cd8ad495eb266c57a4c839906264a59dcb3b132532266448b20996732cc5904d199912255a68bccb312ad2ade4728ab6996323946584b1591c632c258dc8b911992c7645b88cc992322e44674ac995922282627cc4f1141325e64b8c90991b325c6464ba7974e3232558c7f5101531063fa880c95b71eb456d4c858f5a3212575caeb0f292cc65758792964f2c9c5984ae595ca3102609cc130dbd2b7656e86de964727444ea4b198c362c6263ac61b18e9312662489909917322c5914b21991625624f8cc8b12a531366268950964731344aa4add95ba1b22570cadd15c1304e56e8c1298f3270463c4b7d937e2df256ac9a315a92bd64d08ad495af267c56b4c8392ce320a59dc965190532264898c88996724446444ab791f22ada658c8f7156d2d2647a8b48993f23cc5a44b4791e22d1a64ec8ef168d2d164768b4498fb23ac5a24ca5994a22a258fcb1f1131329658f8894959322045644c4f90fe2b22569c87d15a5328e43d8ad295a321e45684acd90ee2b42567c875159d323e6478acc959721c45664b1f963e2b2a647cb1f10e532464268c90991b212c6484c939092324a63dc847192532564228c949747210c64a4ca79082329a654c83f194d2ea65d48ca8994320ec6544b1f963e32825d4cb1f1079325e4128c96974f208c64b4c99904232625bfc81f1931326e40e8c9a973b206c64d4cad903232b2657c81719592e6e5cd8cae9957204c6574b1f963e32aa5cdc815163f2c7c3fc4c4b8ffa2c7e58f87e8990f2c7c3f64adb8f822b6a642c7c315b52d0e3df8b4297431ef45a14b418f762d0259ec7b916812cfe3db8b3e974b2e9459e4be78f662cf258fcb1f17cd2e963da8b1f963e1e6a623c79f163f2c7c3c04c818f0a2c7e58f8768988b1db458fcb1f0ead2cd658f875a96731ce459c4b378e6e2cda63fcc7f16692cce3998b34963f2c7c5994c7f963e1cd2598c713166131063888b30965f1c3c5974b2d8e1a2cba63bcc7716592cae3848b2c963f2c7c5954c778e162c7e58f86ec93df2c7c3784ae195c227ba592cb2513dd2c7e36e8b1f0d8d304e58f86ca94bb29746094b4b93ae2d2a61fc9d916952c663048b1898eb182c58c4ad595aa31d256bcad7187d2b5656a8c7695af2b5c6204c83990631fa624cc491889320e6418c80989331246234c8399062e92624cc491741320e4b58c82989325a46244c8999123212645cc8b190d31366268c4a991332245cd4c8b99162e72626cc4d16fd322664489369917322c49a4c4d989a24ca644cc89174d322e6458ba8989b31345d14c8992323222645c9171915313648a8c4c959721bc5654c91992231ea649cc931919325664a8c8e994f329c6514ca99952313a650cca110723292655c81119552b6e56d8c7c96872d0c64e4b419682327a59fcb3f19612cf659e8cb297cf2f9c3d88b3a96671cc45994b2b8e0e2caa56ecadd15e92c7e58f8b2295bb2b744f84b1f963e2c8256ecadd15612c7e58f8681163a191c58d4b1996322c5430f4c439796310a68ac1e31a2731742c74bbb84722eea634c38d18d131c66388582987b30f42c24b73957a2dca57cc44715f134465bb824894b7296c2c14d0f826a1612586ca4116192ec65d885889a1b2b040f64d0b82b2161a684c1530b0d341e16d859a956b2ad41e54d0595660db2681c3ef0b0d34060d2858e99ff0a942cc4cfd8ac2166a67dc55f0b3533e6071858299ef03742c14cf58a721662679c4a90b2533c6257859299df12ac2c94ced957e1172556caad061133ae16e859a99d32b0c2624ce785f615f2672c1790b11338e0bb858899c30aa42cc4cdf855a166266ec1730b11336e0ba858899b30bfc2be4cd786b215fa66ac3a70b05334e03b858099a306fc2c84ccf957a073a666c1c10b21332e0398580999312942c94cc78026) (ReplayFast.packedGroup 6 0x2d24644890d1c1b32745a38dbb11ad382e0798b589a57080c1008d2b15722a92704c57d0b1e2d346808181062630625fdcbfb0b01331e2be809d005e00740bf8043198d37f62cc8dfd19fd2cee3c387890efa353c58f4dff87da15fa5c7c11319b9289667f8a2519bd371637586e91b8a2e3c2c34b59945a2ce45ac4de79952329c41b8cab1b12379a624c95f1892266259bcb371bfd36263cc83b30f2d356e6498b9d1ab63622644c90f191227c459d4b0f8b1e16440c08b0e9bcb161404e8de49acb17a466b4dcb9b9635942be4b3b92c22cea703c7671ae21d92702c1fb058d380e19d81429c0301545ee4d518fca1f9c6a883d90b0d2ce63cc8797076603e42c34adb979a1d92617c33b068e30bc6a64d73823e2c1c50381449aa730f42c34bc5978a112c2c94c8b87da160a6fac5850146379262ecc5d1bea322a68ccc5d1bea34626dfcc5d1bea36fa693cdf518ba349a6d4cdf518ba36a26aecdf518ba35726bbcc5d1bea35da6fbcdf71aa635ca652cdf71aa632925cdcdf71aa62e6a623cd531bee311a622cdf71aa63112598cb3115b532165988c8494bb354c52e4b259aa62c92609cd53182527be6a989ee966737dc5994c779aa631da570cae11671346e6a98d1a996731746594c8998ba3222641cdf519052c7e6fb8b1e967737d459d4c499bea312268bcc5d1a2d27c662e89f0989b31746264ba99aa637dc5d44dff9bee1d72542cdf70ebd2b8e57187789bcb37942c24ad995b20e0c2c24a6b94d62a145534dfd83ca344a5c5c59308fa2e2a6fdc52104e616626cac4f71b2937e62cc84d10a5e2f8a5d2c58504da2fc25a2cc7d168a36ec5d24b2794122aa256fc599162e077c6f64aeb95e62b9c1b38cca96632b8c598877f0efa2bac3b285cb0ecd2b866a98ae10e0a1c0c56f8b269b77239c6dd88e898bb24bc62e858f126237e459a85929bf324bc68a893098bb24bc62e89309beb263c27c898c95c72b8c6fbcdf70afa37d42c1875501421d4a6fbc755071e1d4a6fac753070e1d526a9c57f0c8a190c6a983150b052bae3bb8aea964f346c5934db58ece0e643b24d659aca36d42c74b9584ea2e526f9ccf90b662c0a6f8c5d319bd322e6458c8312c2258c4ae8d81189937be3618d4d0d8937b60ee8aa495b30e145fa8ad89bd722440c1889298cb31942c349fd93fa2a926f4cc7505e22c625cac09f04862e526f3cc4b17cd37960218b989a73026469c4de39792173c6684de183022f226efc59306ee33226eeccf50ab22f626edc033020d376604b8d389baf0a4c09681449bab111c6614dd3850a05126d6c2411b5937461e78c669b9f14542aa8cf29a3322d44648cb10b2636044ad88b11b7e231446988d111c206cc64f8aa9121e352468c4c6785d232dc2c94dbf8b26256c6df4a6d94da101c6334dc384be370a6e6c8a50ba2228a6e5c891030a224a6e4c16319b5371e0ae8cda9ab71f9409187e69a3322ac68c88c1167623746ad4dc58dd60d6c3744d6b99521e846b58cae9b7b1d9c57d87649ad735ac3ff4dc1929a253c1038205154936a62c98d811b52256c45a88c9196237046bb88d31b7a23426e1c23f04de02945ca4dc18b26256c6d48dbf9b02349a6dec1b3155136ee46985d511a136e65b38cf29b6f166c5558bb50a623042530c5910646298260bc501182d36d6448841b112536ce26b8db1883233a25c4cd010b9e2e22585cb0b163136be46988d1036a06bc2ce4dad84762aa26d5c58501362e626d4c9090896241a6d3c4d309b22aaa6d2c49119e5368e45281911145333e1388cce9b4331d417b8b189b3f0fdc20085871b3b2fbc6cdcbc70b6e334a6ccc2390b1d365e1bf838915562ed426985169b2b2ed428b4d93838a2d32682c4911a09364665b858e9b1f07bc0fc8aa49adb150c29d8d6c9b1b234c0d988d09b1717ec2a84d898fe2200a530c591088229826c3c48508fe120c2c0859303e6164257dcafb158e2f32634cac318d1361620b8cbe9b0700a4016859c9b032534249894e9aff05741fb85869afb14a467a4d71873635c26b9cd1b165a2cdc3ae8d729af7234c0d888d09af31d9c61187649aef22c446288e1193e243c68c8b3b12c227c44868c9d11b6237446988d1118206c44558aa5114a06644514d75929a253c1008203154935ce3b78b330ece2cac1ef86c514b935c61cc8aaa94c310445304d6f932e31ac4ca4d6d8b36057c2c34d0387b6340a6b5cb3f0fdd35a657a8b209acf03ec6144d5d8b2223a46ae8d65912206044494d638f3203bc3cb4d6187ae11242884d5f98b633726aec89b193e22c448788c51a32236c59d8d5b993a258448689f09ab316045f78cd2972b05f45ca4a03960a050c4f68a030b39333e0bd8cce982b30542c74d458b262d9c6a24a238b262d9c6774b8d971a288c5db4a2d8f3231cc3cb4b4f865e0cb4199858116ce2d3a4fcc585056a04745f48b0704ea09dc5f58147028a27e45168aa49aaf33041878baa9aab265c4ca826904ce16726a9c643198219126a8c7e502521f9a5d6c997175a26526a2cd450b25353e3b380c10ec930960c68c2496cf122c5b34d4d809a01245524bcd818e2f326a5c6eb00b21ba26a4c8a5032a228a6a3c143149a051a6a2ccef0bfe2d726a1ca07179935061c0838d176930262868cb4986b30d428b4b8789be2ddc04d8bdd170e))) (q (q (ReplayFast.packedGroup 6 0x32263cc879701ee3222738cb3f1ccd39be36d8e6d94ba2caa705c7991c161e5a735c6c3068e1b12734c28117852ac65678e64991303c42ce4b379cca349a70bce530f1639845d08e5d164a2cb4726876f0f0e1e9c59e8e5f101231045bf8c97189e22f42c78587106e352c63d8a5d19462cac72c8b1f1636323c58a8b3f1cce20145ce8ba3159a396c45a8d271192399446f8acf193e32a47228caf1cae200464e8be711b6312c4628797115e03dc6054cf396d233ca6b5cb770a2135466a88d6a986730cc70b4e4d9c9a2cda722ce451911379e6a88de69a33391468c4dbf9c8a36fa6aece451ab935de7228d769bef39346fb4ca59aa239346198ca4973735447268b9a988f39346234c459c9a311263bce4d18ed2cae7268b2a959330cc5644c879866321a659ce4519652b2e6198aca9a2f391468b4ba99aa239345d44c4f9866313a5f3cd5117cd32166428d51156131066a88c851881399e6a887ee9ccb30cc44d4e639c8a242a571cae30f512b8657087749cc32b8c3d54e5f9aa21fc272ecd510fe5396e619889c9cb330cc44f4e579c8a243272ace45121d394e570877298c326746b44df19be23182728c593088611f46644a9987aa2a6462d4e4f96ce36e41a98cf09c7f22d46488d26962f119c2368b170b1d36e66dc859299d72dd46754e318b2615bc6a24db98ade36e2693ce45116a22c446588df193e2adc6448d27121a38c471f4c0d8b1e22f46a48a84945f28bc5aa4d319a6205126f4c59312b636047074c31990a2b845718c331c9a35443d48ba10fe6201c68d8b2d166e1dd43c587a5167a1fc44018c9918f6328c44f876f0f0e1e8459f87ef0ffe326c5d18acd113a37345588c8d15922c6c2be8a5d16562c7c6258be7195a32a4567889b116223144708ab71c1e23044558acb186232846f48b9a95b72b6c3b34dcb91562304707ce451c1d38ae1fb84011c552d162c4811319c932066408b449c332b847268d51186639143b9878b0f4a2cf43f88803173a2c945968b370ede1e1c3d08b3f0fde1ffc6578c95159a22742c388371a9632a452e8acf1656226c58f88b1189623145f388e119562adc6508acb1182383e46e8e0e95df161c09389ff8b0e01445e04dc595ce0c8c5ff8590968f011c36d8def14b9384e6a48da318de384c5cc4a8595c232145718d51186639143d48ba10fe6201c6208c8d189e1dfc3ba878b0f4a2cf43f88803193231ec651889f16362ccc3c387a1167e1fbc3ff8c9b17462b3444e88b51192160c5988ca9159e226c45888c511c22adc54288ab1b7623045a34b319aa22cc24f7c9ef14ba2c6437586e91b8a27fc5778580950b2b845718c851c8a30cc6a88ab10f522e843f98807191a313c58e877f0eea1e2c3d28b3d0fe2200c64c8c7b1946227c45988c91962160c59987870f422cfc3f787ff19362e8c566889d115e23144708c9f1912243464e88dd118222ac44d8acf19522cc66568be71a9e2c7c6254b899712163a642cae3190a2cc46c4858696632b8c6428b311ac61eba571cae115c61dcc5428d4f0ef935466a88e190b0930ce619858f1b9630342c84c858f523212584c59309162c22570cae11c9b1cbc5b4872c9bd72c945968b2f0e06352c52e4c0d981a37ac2be4e4b96d2288a724c94d16ea253a5c5cb3d16821ebc6b187a09b9b22d446488cb117637344574c4993e231344b08c4898bf2da40418c5f1715384e0238c52968f236c46b8b49168e384a723c5870b0a2fc45818c6317de31bc15e8bc09c8b24245e2890696e3059465e8b709c8709147214baf87f60fdc5d7858695db0f541228aec997f109465f4e43888e163a720c3d507a2337271fc8ab193a231c46d4dc79b8e16226b5c587106a36246b54e3d8aa6145a6eecddd16b92d462c98b6916a238ee2218cc89c73160c5f58df29c4f160c00e8e26984738841c18b069ae335c46114bf98b362e14295848b17f138de170859a948f097c12d8beb155234fc5238cf89c0331bc6924a058b0e04745e08a051c0136b62cc8245178535a62cd8b231a5a35a2581c585023a30f4517cc6318a5345668a846d0b25378e2c88a5314b2378a5c7cb8f0b1133ee2cd8b710c0e33ea514ca29145d35c65638d7097e72fcc2c94bab8b062eac58180971b5938d66858a57178138ce6148a331a1538c645e8dcd11752a6654c85149c5f0a1c0ee8ce09c5b2ff46178beb028d38ae5ff85869b3b0ddc2bf4bff8b022ffc6c781f90082367266dcb69081a059466d4e298b060c44189858f1c4f091467b4b6996d215fa711c5891c462e3a67ec59b1972167c2478cfc9b930b7c6e44e2589ba1442571cae30f212a16571878e95c32b845424e2396d215fa710c38f0afa02a41c5858496d30de45b4858893f30acc4fc4d739ae616125d7cbaf0b1137666ec85849a7334e42c24dd189ee3742667c1df199d2ca65948584972b09745ca4df39be6160a70fc5f50aa1366e6cd85809b4336842be4e1d85620b1a5bdccb9184130d62218c5709e213b45da8da71869385e46088c31c2e22f25bac48916e930ce6e58c330b2137ee6fd8b7a94c3164423e8a609c3731cc1e34e198fca048c3f34d9d9b3a160269dc0431a75385e45d8dcd190d38565b08bfd15022a9c08e81671c0534ee2be83111a75384e4868c889a77010c2be83231a7538460298aee9c1f) (ReplayFast.packedGroup 6 0x1e2c3d38b8b1cc22d0c72f8e5d1012200c5bf8b9d18f62e8c6518acd1cb2396c58d88b5119233b46c3847d0b2223a45eb8cb117de35dc5158767182a0e745e2851099db2ecc70f8bc5188630545158c6497ef16145798b55023a0fdc2c34e2d9b3605346724e278afe0fb46fc4d9f8afe37e41f6859897f72f1c2bf8df90b360b8c1f685989cef32a473b4bc78afe37e41f485889a8b164c5118d45170a164455f803317de2f1a6efcddf0b2529a629d84eb0aa1286e02a80eb1a153a3e4f6859c9693327c5a48dbb11b538ee23e8e3a9bf337e47478af314360b1461e4a79819a34c26eec5990ada164c22384dd1bb9286e1fb85869bf32bcc7478df91bf60fdc61e85869bf32bcc2c18e8f07f637e42c484f70afe38dc61f82e90b260b8c2cd8d8112b626744e5858510da1fdc20083f71d061c142c388371a96346c5968e4d1436361c53c847d14d216442a48bfb16d205bc36d8a5d1656367c710809d012e026c04f857d0f5e0cb45a78c3914162c2455f8bc51c86111c2c78ccf17de389c6878bc11a160a7c149829d14ae26f46378e2d1ad22d4c6068bf70a662d642878ced19d206545a6c1811699389e08e85869b3f0fdc2c38af31d1e2e0a5fdc59308fa16446c3858515e62fec2be8c39157e35641388c3c94370fec2c484f71bf238dc171859b07ee161c17485931d06160c747857f0b0a286c5b481711b3e15f474d809d1c4e163a74dce9b0b25367e2c9832d066630e422f8a229437164c2c2858315e6286c04e857d065a0ccc6cf8e4f0886111c2c8858f03f2333a50dcaf31705367e2c98af3065a0ccc61c8e4f157e110c6cf85909bf32bcc74783f70b0e37e46fd8c3c9bf32bcc2c18e8f0b3215c41b484f707ee161c2bf8705139616146fc846914362f745b48e49023a2c1c04e857d065a0ccc728859b1d06288c5848c390a922f942878bf89ca3160c747858507f616245798587023a2c1c04e857d16d21664234832d1ca205bc61f89bb17be3a4c59082b7185a30a45e08e9f161139261f2859897bf0fec2c4899d02de2da42cc84690b0e3a3c2c2858310da1fdc3bf8af317be376408e87af160e027404f857d1ade0cb41998af51c9239441f2809d0afa0cb404f8587023a353c5b4895b101e3a4c74e82b718fe30a45e08e9f978a2964529806500c633425eeca1b12b637e457985831d1e0fec2cc85890ae20da41fb85870afe1c1461f89bb1396161443687f70efe2f7c3d78bdd1b0231b46a78dd902ba04746728b07133a027c0668e9f160a0b4c6b44bdd95e6160c74783fb0b1216642b883f70b0e0da42bf8df917be1ebc50d8705187e26ec4e5886d0efe166c61685cd164233944ce895b0b32161c2c287f715e6353c6ec811d160e027404f80cd0afa35bc196833315ea39241f28e9e943737e457985831d1e0fec2cc85890ae20da41fb85870afe161417282130106085c1088a1b0b362f746368e1f0942057461e811d19ca2c1c06c80d7019a316c69884dd1cf635626fcc5831d1e0fec2cc85890ae20da41fb85870afe1c1461f89bb139616143fb877f0b26257417280830b3626746b48a1b0f5e2f7470f8df90b3629e404e857d065a34cc04f80970b0e16642c4886d1a9e057408e8ce5019a0f9474fc587101e2c145b083551d3b20dc64285871a96346c5968e4d15c21e2c7308ba11cba201c6468c4f0ede1e1c3d38b8b1cbe200c64c8c7b194639645ce8ba3159a396c45a8c910b3233d426e84d5069a22f45ac86c50db6232470c4df98b322bcc5c04bdd87ee161c2c484f70b32160c2c28c430a7a2f74710809d0afa30e455f84611bf22f946e284d502ba04746728c2907aa386a5eec59915e62e0250dce8f0b062bcc5ef49f39b0e2baa740c591006637a45f58e811bb529a63628e6b14d22e1251dc5910066160c12f8a3b1482376c67c8bc917a227cc50d8bdc9bbf11f42218dde9d37119c5f94c0b81e203dc6058de69d3316444748daf1a4d35c63b38d710ec9309e46988d11b1a06d40d78c269aef346c5968e4d15c21e2c3d38b3d1cbe200c5ce85931b02256c52e8e1916562ce45548b1f149e228c6f34dc191d232c46b78af50b2237046bb4e97965a393274acd7b1a4d36c626d8db09d27027c6378beb051605125a8c47d16a129862c884ff14c135de73c8d7715513a465158b889d1f179c2bf4e378af616642b585731c6d36fe7328e5b1b7d27f64fe8c649bd3097c12d8bea9bcf323c59f8e670ffe32bc64a8de7159a37a2746cc9f11b63a247224b0996122d72745cdc115723922744cc9d1cad3a1e5958b1e9d0b378c5544af9803a2be271bce370b253a0e23a853d0aa1392e0898ce2978f332c5e38d871c9535ae7218d6a9d0329645e44e7991d2164451b8d8d1ade39e273fc6c3185e1b12692c25b04be349273bcc4b159e2f9c7328cab1162328473b4e7d850e07745e14de99cb62b3c4578e65118a22ac4708de89a2b34542348bc29bd323046f44e7b94422eda509c58717de284a73ccd2715e939de4658d099596231c61988e1156e383a509cc65142634225b6cbb919a6013c5b64e7598fa398a60ecb9d1936203c3ff8c1d1cce2c7c6478b3e9ce72b3472d4e118dd638443744e3f8efe160c3d08b3f1cce1ffc64d8b31174632a45668acf1cb6399471f4b37959a1ffc72d8caf116a32a46488acf166d)) (q (ReplayFast.packedGroup 6 0xb942bf859308d20f4428f85cd07aa33945a883cf0b0637ec52c83f70b0d29662c28de50afa04745f48c3d1d260184035806d056e056c5298a591bc62f24668858f08362f1456e4b5196a2164a6acc57f07ca29e457889cb137638dc61f8c2d1642203c5e3851f0b0a15fc2cd82e50b2613dc4ad899d0b9a1fdc28d851d1bf61ebc71b83eb07da14d443685830efe2bdc2888d4f088e163c45e83f70b0e04745f48c3d18c6025c04f8e930db63a2c6b78b591c6a356457a4af18afe17b42bf8a790a3a147c5e385851bf60fdc2c3811d18c639fc36d8deb1c9a2b846a58a5d15e22fa40ae8c1507aa20dc3fb8c850a36272c4dd87af079e0f442c1877f10da33946a78097013e1e2c5b4808300de01843b78b591cc21e942c9870517821e1c5d08b3d16560b343d08e5d1cbe2c7c59f88071006312c7338c8d19322f9c3ff8c4f18f632b464d8ca3192a32a472c8acd159e396c73288b5192215345eb4c158afe17b460a4aff863a0f1a60ac57f14f2147428f8bc70b0a37ec1fb8587023a318c73f86db1bd639345708d4b14ba2bc45f4804102ba20dc3fb8c850a36272c4dd87af1c6e30fc6458d4f012e027c5ac876f15c610041fd878d17421c1443687a51cba2cac59e880716762c7c72f8c8d0f42200c6278b3f1932399c63d87ff1946326c72c8ba3159a396c45a8c91182a164c4ae82e5010635d46308ce501b61dfc6258b3117ce32a45678e651162232c6848ca119562bfc4074c1594f20fec43684010e0a147c5e38dfb07ee161c5f485850afe047457885af1916025c28d809f16b213dc28e8c631cfe05744e58e37182a2da467280db019a1dfc72782d315fe2c12727c8370fee32143d78ae3174239744038c8d189e161c2c286db1bd63934570811d1916353c3b7878d0f4a2cf472f8803193231ec6518e591a9629745958b3b0f422cfc73387ff19362e8c5668e5b116a32445988ca9159e399445888cb19622c7c6258be71b0226ec61f8c611c9e256c251851117aa13746d0858f117a2e6c4628ca111c22d245658e551866345c46e8e0d1cae31747318c811b7e321a727cd811a1232846558aff101d30562a68bc709ee38dc60a82e519de157429a8516982b29e41fd886d07ee20dc3d7857f0a3e161c6fd8585023a2f1c5f48c8b0fee025c28d809f16b214746318e7f0db637ac7268d4f0ede352c52e84010e0a2cac59d87a1167e399c3ff83ed0efe2cc46548acf1cca05746428ae3174239744038c8d189e2b843c687a5167a397c4018c9918f6328c72c8c9b17462b3472d88b51922153427b89cb137638dc5eb8083042e084c67280cd01b2035c60a849f0a6a144260ac5870b0a04740ae84b1088e340457f8a4b9a622c145258e4697af027c04b857f1c6e30fc74d8cc90b1e22f4221859111d234646304ced8b2636044ad8b5d19920dac3828e190d861b1419d8b67157a11e45844e399c72160a53cc57f07ce15fc1f6858318da29e270bc043013a301a50cccf50ab2145a53cc585178e0b1416083f707f6161c0ae811d17d230f46318bc100c2319453c8ce49c7328dc71c4a5794de0f1a639c0551405304e36d8c129c73025c71c4a7796c22d4a52fc57d0b262c0c6648b5d091e167c1858cd714be0cdc5748a7716cd2dbe5b78c730b0e057408e89f9185134a636186c5067a34a2581c59309220dbc5ae49f982ba0ad415989f9023a2c0c637829116a535f62cc84d11af93486690852695d7234c6ae4d59961201a43824dbb812e04945834d8588c6361255bc3f70b0d32c66588ab71b76237a74ac59111d23a526ebcc2f19ad36fe6a48da31c8d35a62c3805501ea342a6a2c44709ae1442718caf70b2131265da8bce98fb2b2c61988c711ba235c7068c7d1cae398c6244bf792b608444ae4ce19c8e0a1c0a18a2719c12c2641b8c8515c62e8472e8807191a313c2c38d4b1a362cb47268ae10ede1e343d28b3d1cbe200c64c8c7b1946396458d88e90f0e1e8459f8e670ffe326c5d18acd1cb622d44648cb10b2232bc70c8ca91bde2b3c6bd88df1ab92fee1418ce09b3f13742238bd8978f0fec2c44e279ade2aec5d64d8588f636126fccdf9079e15fc71383330afe389c1978bc71b3e0ba42c98bfb1c6e0d541a8832d1612111c2c785e70b0a2fdc5798e31144616446c38ccf1a8a0fdc2c34e278afe179c2c28bf715e615f40518b8307ee161a5fbc57f17ee15f4199857f069a1b1436d8b2517ee15f41978705165a39345708df9070a0cb45fd8e371b3e2f1c6e888bd0b1e13dc3d783e3101e0fa4436835106aa0b9c4e582e3133a30fc71389bd1ad20ba42c98d8112b6179c2c287f7190a2bcc7188a23170a16444748d87157e333c4f78b2b16662cec3c687a71cc22d0c59e8e5d1cbe201c4018b7f173a325c6ad8c4f1946396458d8dbf160e2d54149826f1afe0fdc6eb81430b0e319406889ed17de35643be8aeb1a1601fc04083c714ae286456d8daf1c2d36fe08e8121106a35445528ba315a22b3c6bd8dbe97ef2fec71b8df91b3e2f1c6e888bd09ee1ebc2bf83e3101e1b6c1a686c507d221b41a8835505ce272c171899d187e389c4de8d6905d2164c2f385850fee32145798bf71bf60a4c14e829b04e209bc6bf83f7080235cc2c388370e0a352c5c1811d1bd62e9c52e809d1bae050c7268c4f16561df45708b331676) (ReplayFast.packedGroup 6 0x34246508cab17ce312c58f8b2b1aba110c23e8cc9069e1b6c3628e189abb399445888c5116a23244708cb11c1e230445588a3114a065c6d18d4b0b22357474c8bff11a235ec02781b7168e334a6aac587023a160c172895b133a17340b88b511aaa37cc5828e93013e0b444a68e78971b203c3bf85830b0a2f1c17285931c6e13dc20087050b9a33d457b85170a222d8454e8bc5088e0fdc2c3811d028a2e3459c8a2d15862faa5c6c8bd10da1fdc3d78d4f1ca61e2c7308ba11cba201c5bf883718f6328c72c85871a96346c5968e4d0ede1e1c3d38b3d1cbe200c5ce8ba3159a396c45a88c9190a325c6278b1b178e17342c2811d0db602cc2c782e512b626743d08b3f1cce1ffc6578ca9159e39946aa8ce5022e035406680d3140a2fa46038041008e2c246e08af5148226545c682c918c9355605e80b90b0e0474172895b133a173403f8081140a3a6457a89951aaa0b2402a8bc0940b25344a782cb04122812636c57f178e2f94172859308d229e427b85cd15e238dc16982cd18da0fb42c18b5716ee13742c784f707ee161c2c983e707d6161408e8c291782050c0a280571432339406680d3180e011c4fe8a27145634045c48bc50b22145423e85571c3d28661f38585023a164c2348b5100ca01840318b811bc63a4a5abccf50ab6145a563c09d1ca61dfc3c587a5167a397c4018d1b165a39343b787870f422cfc73387ff19362e8c5668e5b14ba2cac5988ca9159e399445888bd15c62e8472e8807193231ec6518e59116a23246428c8d15922c6c6848c0d194231bc5cd8ac71b422aaa5f2c6db0afe0fac4368e3715e2166c53c8bc717ca164c27b83f7106e0f9440783e70fee32145d38c4f0f5e0fb43bf85831a9e394c3c58e61174239744038b7f18f6328c72c85871a96346c2f684010e0a2cb4726876f0f0e1e9c59e8e5f10062e745d18acd1cb622d464880831afe33945ab8c3f139626ec630895d1bf228645bb84d509ba28b42c788bd0f42232459f8cb11cce1ffc6578ca9159e399445888c511c2292c6958a750a7a34cc70f847715062baa525ca2d0e0a353c2c38585023a203c3fb87af157a292c6038041008635d42be8b731611292e2c38e21019a0274698857d17de371470d8d0a9a5715fc1f5886d106e0f9440783e70fee1ebc1f6877f0b06353c729878b1cc22e8472e880716fe31ec6518e590b0e352c68d8b2d1c9a1dbc3c387a7167a397c4018b9d17462b3472d88b5117a23246428ba7189e32445e3808319ca16147358e19129a253c107820d1a56292c0238a211702035c5db4a199a9e161c2c2811d101e1fdc6a5883709ee1ebc67a8a190a2e2d844a78145019a301c02180470afa350473b8ac318d22dac5f5858f117a2ce45844e77990a2e9c62787af1ca61e2c7308ba11cba201c5bf8c7b1946396468d8b2d1c9a1dbc3c387a7167a397c4018b9d17462b3472d88b5192228b46ca87a11b422cfc6098e6716561ffc58f8caf1ced2fde5f78e3497ab38d45544d179796387a5f2ce370b3629e44e589bb187e318436d8d810afe0fac4368e3715e229e423484f707ee20dc636880f07ce1fdc6428ba7189e1ebc20087050b0e352c68d8b2d1c9a2b841f6877f0f1639845d08e5d100e2dfc63d8ca31cb2160c6a7876f0f0e1e9c59e8e5f10062e745d18acd1cb622d46488bc716ae2f9426e88bd119232c426a8a2d0f422cfc73387ff195e32a45678e65116223144708b491caa345c2c78585023a3a0c6bf8bd5088633b44ad8bf7010612846728e1f14d204446218aab1c1a2f0436186c51cd6015c55e8d4c99db20dc2c38d4b1a362cb47268ae10f1639845d08e5d100e2dfc63d8ca31cb21dbc3c387a7167a397c4018b9d17462b3472d88b5119232145d38c4f192238645848abd1cd52f566c0857f07d621b471b8af114f211a427b83f7106e31b440783e70fee32145d38c4f0f5e100438285871a96346c5968e4d15c20fb43bf878b1cc22e8472e880716fe31ec6518e590b06353c3b787870f4e2cf472f8803173a2e8c5668e5b116a32445e38b5717ca137445e88c91962135451687a1167e399c3ff8caf19522b3c73288b1118a23845a48e551a2e163c2c28e831afe14545ea8ced0106084467281111c1a1b14735834f08f612c42aa8e1e9c1b1c146a58d1b165a3934570878b1cc22e8472e880716fe31ec6518e590ede1e1c3d38b3d1cbe200c5ce8ba3159a396c45a88c90f422cfc73387ff195e32a45678e65116223144708b491caa29745958b1f18962f9c6558ca11596230446e8e0d1cae31747318c81190e329445288a31b42065c0c7804316d939ae36186c51cd60cec5534a4b8b0e161408e8be901ae03345258d0099db20dc2c38d4b1a362cb47268ae10f1639845d08e5d100e2dfc63d8ca31cb21dbc3c387a7167a397c4018b9d17462b3472d88b5119232145d38c4f1922256c6768e19069e1b125f2cd4f07ee161c2c2811d10da1fdc20087051afe31b44078d8119ea2f942888e3d16c2111c70f8143028a22f45c284a101660cec36286db106e32145d38c4f0f5e161c6a58d1b165a3934570878b1cc22e8472e880716fe31ec6518e590ede1e1c3d38b3d1cbe200c5ce8ba3159a396c45a8c91119232c44ad8d771c322b0c5164e3d9c7a33d25b1cb6315fd2bc62bf8af10b3635641f28535178e)))) (q (q (q (ReplayFast.packedGroup 6 0x346c5968e4d15c2383c2c28ac704de35c43b7878d1cc22e8472e8807191a28b43d28b3d1cbe200c64c8c7b159215fc1fd886d194639646e8877f0f0e1e8459f8e670ffe326c5d18acd1cb622d46488dcd1892307c6c08c3f137a272c630895b1aaa36846098b2b166232a45678e651162342465086db17352b1e5638bc718da166417485931c1e13dc71b84010e0a0fdc2c388371bca36d42c78d6b158a391e2c285870b3205747234ac7978e31b42cc82e707f621b417485931c1e38dc200870505c6166c1fb8587106e37946da8d81187e26f44e58c6112b615fc3d78a2d158d36d63fb8c851a96346c5968e4d15c215fc60f8bc718da1664174859305c6166c6c08e37187e26f417389cb18c2256c27b87af1ba231243bf8a8d1b6a36841fd878b145a1dbc609886d1cc21e943c38b2b17422cf43d08b1f1cba397c59f8c4b100e200c7338be7191a32643ff8cad189e31ec64d8c951952328c5668acf1cb2396c73288b51b9a22c46488d0919421b6c5cd4db7978e31b42cc83f70bee37e42bf84f705c6166c71b82e90b2635ac6fd8db7152e2a54547851715ee35142c78511178a1124703c5910a1a37942be85870b0a16640ae8c3d023a38bc7038041008e28bc6328d8f050a30ac05f8e33146232d40cd8ccd15ce00b401483c718320edc078830b184a2acc65c4db78bee37ec1fb85871b6e2d8c7108be89b6f2f1c63685990bee37ec2a383f71c1e13dc71b82e90b2635ac171859b151a2a2c5628c491b6e163c0b28e078b0e16142cc8e47823a38bc7234b63978e31b42cc82e70bee37ec1fd886d08021c141fb8e0f1c6e0ba42c982e30b36360461f89bd139631844ad857f0f5e28b45b18447158f353c5634b63978e31b42cc82e707f621b41fb85f70f5e28b427b8dfb1bca15f45b184010e0a15342bf8e0f1c6e0ba42c982e30b36360461f89bd139631844ad8df90a2a14442808bb51c0e3a6c563c5871a9620dc3fb8585183e2fa436d83e3158d3a6e284857d0b26119c1888e9b16060dd465c8a6d067e0e5c574842f1559383e1ff8e0e9ba72fac6e98aa89c1f203c5e38c6d0b320b8c2cd83f7106e1ebc6a78e5305ce13dc71b82e90b26100438285871a96346c5968e4d0ede1e347308ba11cba31045d38d7f1ad6360461f89bd139631844ad85850fee338408e8807052609c41378b7f160a050c63d8beb15922ce471a87a500ae2fbc59e8def1456397c36d88a3100629745ce8b2b17462cec58f8ad30f42396459f88b31cce32443ff8caf19522b4472d88af119632c41fd886d159e399468488ab1942231c65588e11c1e2f9c4608c4b117a37443bf4ccf808e333a670c5850b32161c08e8ce1050a2d4a636c57f18da0fb42c14c6d8afe0f945e38c6d1afe0fdc2bf829f05323a441ea83d119ca0f9c2c3858517d230f408e8097013e01845a98bd49d232f1c63684f71c6e35fc1fb857f05d2164c14f82a305320a842c383e70a6e16145f4851115ee0474223859102862d4c0a28e47019e3a42636c57f18da0f9c2c24c6d8afe31b41f6858298db31b41ea857f07da2f1c53e8ac315e20f9c1fb85871aaa15f471b84f7071a36c42c78e39023a17b41f28d7f1bba135459c8cf514ee2aa253eca7d151a15fc1f5886d07ce1fdc3d78d4f1ca60fb43bf878b1cc22e8472e8807190a0f944078b7f192e313c1fb883718f6328c72c8a791c6e2f1c5788c6d07aa35fc67280830b26100438285871a96346c5968e4d0ede1e1c3d38b3d1cbe200c5ce8ba3159a396c45a8c91023a256c040807f0bda272c4dd8c3f16a235f42688bad0b2223a42cd8c2d19ea28145908b61153a2a844ce8af5028a367c45280b9017a22f44578daf1192231458a88df1d1929f65168ddd978e15fc1f383f70b0e35542be811d18da0f5471b8af11afe0fac67280830b262da42f683e51bf237742c7844709ba3a6c1888b5d19ea335c53e8b611c062e126aac043013a301a6eeca79178e31b41ea8e370afe13dc6bf83eb19ca020c2f68b5110da0fdc41b83e5101e0f9c3fb87af07da1dfc6a784010e0a161c6a58d1b165a39343b787870f422cfc73387ff195e32a45678e651ca61e2c7308ba11cba201c6428b7f192e313c63d8ca31cb21e9c59e8e5f10062e745d18acd1cb622d4648811d0db62da44e589bb187e37746aa8b21185a0b346148a191781377653c8e3715e2164c200870512b615fc1f2880f07da1dfc1f5886d07ce1fdc2f689cb13761ebc61f859b1b023a0c6ee8c61117a33b26b7c8b5119232c46b78af5116239e44628aa911c235246e54c6d94f2272c4dd8e37187e31b46168b21178e2f94172859315e21004382857f08d226742e687af07ce0fac1f683e50b0a1fdc43685830efe203c6428d4f1ca61e2c7308ba11cba201c5bf8c97189e2e3426884d509ba28b42c788bd0f4a2cf472f8d5b1006328c5ce8e5916360fdc2c388371a9604745d18d1b159a2cb472d8e4d0ede1e1c3d08b3f1cce1ffc6578ca9159e39946aa8ce50222045c5028d5d15ea265c4ca82c9059e099c6398bc0940b161c08e85cd129a28141688b049abb394c3c587a5167a397c4018b9d106e2e8c5668e5b0e0a161c6a58d1b165a39343b787870f422cfc73387ff195e32a45678e65116239845d08e5d100e2dfc6ad8ca31cb222d44648c85192e313c58d895b0b26) (ReplayFast.packedGroup 6 0x9146708c1f07761e647364ce19afe33826d9cbc718da16646f2857d158e0f4443682e30b36384c1fb87af079e0b9c27b8e3705d2164c20087051d060f4c1e683d5139626f461f8d8118c2256c2bf8df908ce111c6d98d85160639ac36d8de50b0e352c41b877f146a22ec6184e13978e31b42cc8ac707a60b8c2cd82e90b2613dc2bf8e371bf237ec6f2857d1c26110c23e83231c1e2a545478c1919ce10ec5ec830b14ce32e41b78da49c1f38dc2bf8bc718da166417482e705c6166c5638dfb0b26100438287af187e26f44e58c6107a20f3c707858f16b2307c4ad886d07ee36042cc858f048a391c7368ac51459384e36d8e37178e31b42cc82e705d20b8c61f89bd1396318456383d1079e383c2c788bd0afe166c5ac8c1f0b26256c4368e1307ee09146fd8df91c522b0c54a8a8508021c12542cdeb1c9a352c52e88e90b2220dc6f2857d07aa164c6c0895b0f5e2cac54287990f2e2ce41de80f31552306405f8d569c53307c6f58e4d1a9629744748591106e16642c788bd0b0a37ec6f283d110da0f3c6c087af161e38a45428b2b08021c12714c57d07aa1e6470583bd013e38a460c4b0f9bf629ec5878d211625384e1fb8586950b1fdc5718ba11cba201c3bf8ae10f161e9459e8e5f1006326463d8ca31cb232146468c4f0b0a2ccc54287871c7e36346bd8e1296b316641228dfb16b205741fb8ce096b30fdc2c34c318fee16146a78be91862025c04f8b58946b166412285851c8e28d405f8c2b03422eaa707ce0f178e31b42cc82e90b26111c2bf8467158e0f441ea8e3702ba33945b4854d1991383e1fb8586958f0ffc5e38c6d0b320ba42c984f71c6e16145638d450b1e383c1c68a93198e38c2707ce0f0afe0f8c2c28e37178e31b42cc84f705d2164c5638d450b1e2a242218591198e23a421f8449117a2b0c54387f7190a15fc17382e30b36383c1fd886d1b6e100438283f70b0e352c68d8b2d1c9a2b8441b8e83183e35ac6c08c3f137a272c630895b0f5e1dfc3c58e61174239744038c8d189e37643cc879716720ea407983b71af22aa43b78d490f0e2c743d38b3d1cbe200c64c8c7b1946396445988c91962333c149829d15f21b6c52e8b2b163e323c59f8e670ffe326c5d18acd1cb6057408e8beb1a3222bc0a48e65118a0d1456788e1169232a47228cad1cae2f9c64e8c4711b631d458c88d305da0bd4588859f1a460dbc2048d0506be01641ae4ccf9c6e2f1c636859909ee0ba42c98ac71a8a0b9c1718e0f1b6e0fdc2c3858f151216146b5815d023a38bc6318c651796387c1ee83e1093a33ea544cdb7178e31b42cc82e30b360ba42c982e709ee15fc71b8db508fa16445e38c6d0b320ba42c982e71c6e15fc27b82e30b3636dc6da847d11d2361c70783fb10da0fdc41b87f7190a1ebc20087050b0e352c68d8b2d1c9a2b845638a8918ae1dfc3c58e61174239744038c8d189e14542868d45117a163c5618585183e35ac6c08c3f137a272c630895b199e1b6c52e8b2b16661e1c3d38b3d1cbe200c64c8c7b1946396458d8a91052630343cc8797167203cc6bc8aa9163e352464788b3167e23247338cb10ffe326c5d18acd1cb6057408e8d5517d634644578cb5029239944628a2b159e23845a48ca91c8a32b472b8be7193a311c46d8b191af627ea606c7f715c21dfc3c58e61174239744038b330f0e1e9c59e8e5f1006326463d8ca31cb232146468c4f117a163c2c28c0d150a38fc6d18d8d1af62aa455280411b752a4671b857f178e31b42cc82e705d2164c171859b1c1e0fec4368db707ee1ebc27b8587158e2a2462b8d45183e35ac2c2858f1b6a331c23e8511152214542868ac31b0230fc4de89cb18c2256c6fc8de51bb21e643cb8b3901e62aa45f58285185632d40ce83bf1c0e0c3460c4db58a2a36d42c94dd9906e1fdc20087050b0e352c68d8b2d1c9a2b843bf878b1cc22e8472e88070f4a2cf472f8803193231ec6518e59190a323462788bd0b1e16142cc8d6b1a9e057408e876f0f0e39b413886db14ba2cac5fb8a851bb2368c4748a1308fa345a736c58f0fee161c6a58d1b165a393441b8e470db639b46064ac7978e31b42cc82e30b360fdc2c38585158e09bc70587f71c6e15fc17382e90b26383c1fd886d09ee10043828d4b1a362cb47268837183e360461f89bd139631844ad87af16622a345458c491b2a369c45e8a9b114a39bc5424b318b0a2cc45e38c6d0b320ba42c98c130886164447482e30b360fdc41b87f7190a1ebc1738e3708021c142c38d4b1a362cb47268ae11c1e2b1c1378d710ede1e347308ba11cba201c6468a2d0f4a2cf472f8803193231ec56482710afe307c6c08c3f137a272c630895b02ba0fec36d8a5d16562cec3d08b3f1cce1ffc64d8ba307c621b45698e591bb316142c3811d117a163c3fb883717ee38fc5428dd91af6368c6294db59c3e33c66e785550bd633c2609cbc718da1664173857f09ee0b8c2cd83f70b0e161471b851507f621b45da8abb166228b4174859308021c146a58d1b165a39347078ac704de09c43fb8d81187e26f44e58c6112b61ebc0ae811d1aaa36846098b2b07c62fda52bc57d1a7a0c8c52b4bf7917a163c41b8587181a2a145548da317ed2cc65e38c6d0b320b8c2cd83f7106e1fdc64287af05ce13dc71b82e90b26100438285871a96)) (q (ReplayFast.packedGroup 6 0x2f1e56385850b06026c5f483f70b0d30de2c98599088e137461b8b5d0ab233d26f1c5910066378c6ed4d979b2e0ff45638dfb0b0a16246cb8bc700de01a41fc8cbb0b0e339408e8be901f6342a5e3cd971bf616145aa811d07f2161a6cbc57f1b2e0fa45e34d978afe2f1c1e78d971bf6308c7108be89847162471b8c230b3236e427b82e90b260dd41b78ac71bf637d42be8bc7061e0b8c2cd8df918ce30d42218d3d05d60bbc5bd4c678b1238dc61185990b0a36e45b484f705d2164c1b78bc718ce163c5638dfb1b2e2ca46fa82e30b3637e42c88a950066370c5ff81dd1ac2026c0898b4517f62fc40a58aa904b6041a6b0c5990afa0c3c6b08b771c5d36e66fd8d971b7238845f44db9958e37ec61185990b1237d42be8bc7061e0ba42c982e30b3638dc6fc8db909ea11f42218d3d1992315e2c9846518ae0bcc5054db98b122f1c6118599158e37ec6fa8c67152a15f46fc830f078a3062505ca0b1b71365e1fb85869ac315f428b8d610a02365c5748c1914b6298c65c4c679c6e13dc6334c238afe0fb45e34e55993e39525facca31cb12fee2cc823b17f535966b2857e9c4b111c7124bc7958e160c6fd858501362fa41fb8586958f0ffc56385830afe0f8c2c283f70b0e2b1c2c1811d178e0e145fa8c22978f2f1c636859905c6166c5dd83f70b0e161408e84f705ce38dc6bf87f70afe0ba45638583079e36d42c8859308021c147418dd10efa30fc4de89cb18c21ebc6208293053a0a6c138826f028a1b6c1fd886d19da33945c48e2b17de2b9c0178e351a160f1c2be8bcd07720ebc1878da719a92e260a1880f079e164c50e804b145637bc5c489f71b7a37aa676c143028a27b440785910b0e22f42c783cf0b2636044ad807f010236f46f58ced1cd61e5c59c8e0b1912283c55484d919d2108c0c68d929b6b164c221847d1b6936f60a285870b1e1d9c6de8adb0722032426c8ce91c6a35a461a8c5714062fbc2c88bc503162d32620cbc718da1664171859b17760fdc2c38585023a13dc1738e371afe203c3fb82e90b2610043828ac70b06374445e858f079e1df461f89bd139631842bf87af1bf22fa46318b550db60104021857d061e295c2c883fb10da31046728d95143a0a1c7178da31a62050c5bb823f140e27b466a8bcd01562ce40578def1a3e30726cac58516aa010c2be85870802160c1e78e2b1b8a28bc01683c71c6603cc1dc80f1075e369c08c8d9502362b0c57280aa988335fc2c3859308021c1474183cf00fe0204035806100da38d45e08c41179637ac70f847b1cd52eee56385831bf62b641ff8bbb0afe2b1c1f1858297772f1c2c287f71bf638dc6368599158e160c6e888bd0b1e0f3c3be8c3f137a0b8c17389cb18c2166c174859309ee15fc3d78df9101e0fdc20083fb0b0e1c144368be902ba047436d8b550082010c2be830f1776295c54a8d35063a0efc18f8dc50f320a1c7178d311b46050c11f8c1b140e27b405585090a1602bc68f8d29183b281c6428837174e313c2c38d4b1a362cb47268ae10f1639845d08e5d100e2dfc63d8ca31cb22c6c2c98d8112b629745958b3316761e9c59e8e5f100630745d18acd1cb622d44648cb11c32379c3b38d43188a35a45854a57879e295c61a4a95952a2c3a5ddc57f158e160c2c28bc718da16646fd82e707ee161c08e8b55008615f4187804118c61b6c0ae8be907f621b420087050a9a203c3fb8e371ba222f42c783cf0efa0ba42c982e30b36360461f89bd139631844ad84f70f5e2da403f808100da01840358e351a162eec7178aa5158231046f58e6b08ca29ec6648d3508860efc3cc8b0898831d9c3b28adb0722291451f8bd318ad2b1e1ff8ac69bd720dc2c38deb1c9a2b843c58e61174239746208ba7189e22f43b787870f4e2cf472f880916fe31ec6518e591636200c5ce8ba3159a396c45a88c91962352c52e858f0b2636044ad8b2b1c322c7c3cc8c0b0f2d2b1e56383c10db615fc71b87af178e31b42cc82e705d2256c61f89bd05c6272c63085930b36360456383d5079e0f441fb84010e0a16146d9827104de384c6c28c1f10da38e41dd87989c731fdc2c38d4b1a362cb4726858f0b0a29745958d7f023a38e45fb4d858b1e161c6a58d1b165a39342c287f710da35fc08e8e391ba61b6c59c8e3517ee015c5958def14b9384e63685991b660a6c5e382e30b36384c1fb858705ce0ba42c98e3709ee3a0c2008585158e0f441e783d50afe37e42338d851c7e135c6348ce90afa1054207809d00862ff42c88cf7160e33047168b6919ad38fe5e38e37158e0f441ea8e3f18be35fc6724e3f91d216445e38c6d0b322b1c1e8886d05c6166c1fb88370fee32143d783cf0efe0b9c71b82e90b26100438285871a96346c5968e4d15c21e2c7308ba11cba201c6468c4f0b0a36cc1378e0b0f4a2cf472f8803193231ec6518e591b0a35c43b787870afe307c233829b05260f546c08c3f137a272c630895b1bf21b6c52e8b2b1c7e36346bf8d55023a2fac672857d0292355c5b4834519ad36162bf8bc718da1664174859308ce16146d982710526384c1fb8587158e0f441ea8df91afe355408e8ce5028615f45b48d850622375a6d9cbc718da16641738e3705d2164c200870505c6166c1fb8ac707a221b41e78d81187e26f44e58c6112b615fc3d78db30b1e) (ReplayFast.packedGroup 6 0x16240ae8ab71b8e2da4036806b01062bcc2c1857f008615f41878dff023a018471a8bc11a1629245f4826f1bf62f2c4ad806f0e0a21b4020804707aa272c2a8847508fa11ec7358e6116b632dc6a382850b1e30bc11c8d1519ad398641b880f0fee1df42c38d4b1a363a5c58f858315b61dbc3c387a71cc2201c5bf8c7b17ea32145d38c4f0db629747438c8f1682200c5ce8ba31ce622d464889bd02ba15fc2be830f0b0a047455b8b4b0f5e0e1473887ff195e32a45588e95160a050c5e68c2f13e6335274ac8b51162232c474859105020a141438a290b362c8c5548aa5129a34b45908a1501e63a546bd8b190f322b5446f8ba9178d29262c28041008e161c08e8ab7026228245248a3d147e29145128cff154a2cd45188e3b179129265938aa915ae292466f4a438b06290c2bf83ed0b31290e2c18a4307d215fa521c4f70b0a161c60b811d16aa09c45838a430b12057456b8a17164e35cc55b8dc70102160c2bf83ed1bf62bec2c78e8501f6040450d8d671802342c7198a0317962a940328551180611f411c8c510b2206b45544afb87aa32dc2c14e85982e161c2c4815d0b0a04745838b5504e2290c59381431ae62b5c55b8dc716d2160c2bf85e507da37ec71083d51d0a2f2c2a88d8708fa11ec2c88c2f13e633546a18afb14a2295471a8ce900c637824f9c58716ee134c26c8c031a2a2fbc66b8d0b13e6386a742c5870b0a04741ea8bc11852344c031806516ee08e457b8e84982f15fc1f185829adb057c0b48d6d182e166a6f5cab716961fdc2cd8deb18c128be2c28057029a2fbc1388a2e980716641438c0317852d0e0668ad7964e0512603c5850b0e04746038b278b0e0a1c1428bef1c6a2c9c6854d138b0a161c55b811d1cfa319259acb351a2531f663e8ad699071614052826f173132ce6598c829cc339845a14ba19cc22e82570cae10f192c7e570878a9ca7394c3c54c7798ee2c7a568cad11cb52d0e5a18e5c97432e8472e4b419682397a59ecb3d1cbd2cbe5978e4c945f28bc2c24c07980e16126efc5751bbd365e60385849cfb39f42cc4e699cd21662725ce4b0b1137161908dc496e3058c5b84dc99b92162250dca1b0b0d37c66f88598978f395463e4ac78b0a026c023827117312ade1fd84010b122adc2cd82e3158e15fc5e3858302262b1c2c28d970b122adc2cd82e305ca164c2bf8bc70b06026c2cc84691c6e0b7c2e68df919ca2da403f808116a2164427b8c3b00860184036857d187e33d46c58e1519ae33045578311172e163c6f480b31bc634ba6c5cd970b0a38dc6c585510b0e310c08e8bda987f164401985830136137461f858f02fa097c5e88bc9020e07144fa8b869c2b15fc2c9847b08ea166c70a83f70b0d30ee17185990afe0f94563858505be365c1728593178e160c27b85910066026c2348e3718762e0469c85871b16361c6658a3b187e33d45408cc1172e33dc7408de9017e2fac5108de31602344468e827a95032d8456382e30b32361c61f85910b060b942c9857f08d20b7c2e68df919ae2a045868b8506762e7c5238d3f1d02378c0c28dd50b1d30fe2c8858316ee137467c858f1bd2378c5f54b0d9b0e16442c18b6115022e1419d8b9f148e34fc7408de316192f1e1f685989acf161c2c2811d1ace2e0a55bcab713962f1c43685891b2e2b1c71b8c3f0afe0fb42cc89bd05c60ba4630859309ee30641ea8113022a043c0b681710efa32f4221847d184233c42a84cbd8b2638dc1ea8cb7117a163c6c0895b0afe0f8c40783ed0b321c143fb8c85158e16142c888e9006632f46798d4b1ac604745ff8b831a362b8c50e82871a62368c5968b47028627b47268b2b009636bc5708b3316761e2c3d38b8b1686397c72e880910062dfc5ce8c971ab6313c6518b1d1cb22c5445988c911be327c7228e57193a236c46288af1cb62b345d183f7106d33ce1fb8586997b040c5634c19978e2adc71b85890afe0fb42cc84f705d2164c6cb8c19088611f46108551197a15546798ce498332f1c2bf83ed0b320f8c2c88c191ba1370e1d083a50a2137462c48ac70b0a38dc6fc8dd107ee35fc2c7858719ca370c5c1811d17d2010c0308a1b05260a7414d857d1a162c141c28b5b01ce293c74783c5038a382260cc591178e15fc1f6859909ee0f8c2f28c189d1f01fc040816f1d1e351a60cc585158e028c2be8e210066162417485930afe365c71b8df9079e374408280fd07ee35fc2c7858719ca04745b48d0b00c201941e28b5518323364149818102862f4c62b8ac70066164c2bf8e371bf2335c1a38049067601345c28d8f1766288c65f8bd2956f2f1c2c482e70b320fb42bf4bc79c6e16245e382e71b2e2b1c27b82e90b2615fc55b835718e2110c23e85510786373a638c589178e31c42c84ab79c6e16245e382e705d2164c5638583022613dc6cb8ab7088611f46648d8b16d2161c0ae8ce4956f16245e3859118e32b1c2c285830226026c6388ab7053609bc6928e011bb60fdc5bc4ab797d22ada5e3cac70b12160c0898bc716d235fc6724bc78afe2f1c56385890b06044c61b80831afe339261bcac70b0a16242c1811309ee16642f6809b1b2e38dc2c98c370b1e37cc71d80bf017a02e456385890226161404d8591006637a408383f71afe161c5a28b8101d62d6c03f808100da29042ce81c517a1))) (q (q (ReplayFast.packedGroup 6 0x366e5cc810316aa0f540fd8d9b1a1e2ee40a684f915ce388a6cecab71b3a33742bf4d9d8b0636742c28c1716e216641368de50afa2da455b83d50afe0ddc69b859106462fb427d8baf0b3635046af8dc70b0d2ebe5b48ab7175d34de2c18b690b0a305c2bf8377156e2dc42cc858919b62bf41b883d504da07ec27b8d3716be2bb45b08a251b920b641fb858714862ffc5178047154a0ad42a582c719f606e42498d0c9b93305c2bf837716d237242cd4e239abe161a6cecab71b3a388a66ecb6906ee33725e0c3850646357a687cb55156e0b1c0a783f70b0d2dc65b8858307da15fa5b8c57f07ca2dc2521ca431a1d2dc62c28c1716e216245e083f70b0e0b0c4fc4bc196e216242c28c17156e0fdc2c38dc718b204740ae8bc113fe018402b8b0716aa033413b8d311549357e2f883c69c0b09747024b7187d615fa635cc6b179d37be2c48ab702c6338a60bc3f7182d2d7e6f88cdf16be163a592cd1b164a1bac374805b1bdd322e2c48ab70106078457e8c8b16e2127c6af4c1787f6305c2c38d4b1a3616144e58ab70b1221b42bf84f716b616644dd846907ca0fb4407877f023a353c6e38c5902ba2da4041808100fe0f540898e3b0db638943d7859111d2163c45e8e17187a2fa4631806100de38d43828e931d2e37ac3b78e7f0f0e14745d34e17956e16142c3857f16b616641f28c5907aa305c2c484f71c4a22f42c78dc7010611a45b48e3b11d2164408987af0db601fc0408e170afa05746a7811d07da1dfc40789bb10da352c68d89cb1bf610043828e970ede1e1c5d38b8115e6011c0208061178238d45e5855108ea11ec7358deb05722a9455f8d31051a2e1406a8beb02860cec5208a2b144e2ad466b4ba7906e16641f2880f0fee044c3d78d4f07da1dfc72987a7167a200c5ce8ba31ce632145d38c4f1742201c5bf8c7b17ea2c6c041858702ba161408e89bb13962adc5a58097013e03345828b6117c6135470587a11ce21ffc6578ca9156234647498e35056e28646144d198b3634646304b5b8b0a161c60b858909ee15fc4368d4b1a3620dc4e58ab716961fdc6428b5b101e398408e8d4f1c2e371c62c815d174e011c020806100de020c0898c4f16861b6c5e08d0b1c6a1c144ad87af17e22f2c74b8dfb04de374c2a8876f17d603cc50a847508fa11ec5708d31160a1e6458c8e6b0b2223a45d08aa5052a0a0451487a518ee201c6bd89bd18c2253459e878916fe200c3d08c7b173a39c45fa8ba3166d2d6e5ad8587156e0f5462c4b5b8b0e2adc62c8b5b0b0e2fa443688370fee321460b858902261ebc2c3857f07c61dfc6a58d1b183e2adc2c28b2715fa1b6c52e8b2f163e2e844038c8d189e020c4ad807f16d2267408b811116b613dc6b583e5137a272c5a5826f04e210043828df70f0e1e9c59e8803193231ec5fa8c8f1ce21ffc64d8ba31ce622d473e8c9108ce111c6e68c5f179e35145f98a990b2223a47058d7108f63a1c6258be7195a32a455888b11892166c6168e271d162c8457a8d271a123a644698c2719422a8c5c88b9b155600646d04c4988ce020c5b4844716ba35145e78ab71696161461c8c490aba2d9c6638abb18c22ae445d8da89cfb305c2c3857f156e16145938afd04e22d6c1f2858f1cfa166c6cb8041025e01845e082b9154a09fc0ee8dac9b2f365c2c34e7d982e161c2bf8ab70b0a2c9c57e858f04e22d6c1f28e7d1b2e0104097806114922f046d682b91bd9323e3d08c8f167235e47434e7d8b0a161c60b84f71bf615fc55b8b2715fa163c138826f16d22d6c6b583e50bd20f8c08e83e107ba39f46898b8317de2f2c5798e3516ca2fac66b8cc117212c9e2c4815d0b0d2d6e60b858509ee35ac2bf83e5156e2d6c023812b0262337c2c28c17013e2c9c2c4815d0b0d2d6e2c38ab716b6316261cc467088e0c445ae8b4f1ac92d6e2c38c3d156e2d6c57e8589182e15fc61c8db50b1d30e62c2812d04e2020c5b4809d0afa027c04b858709ee2adc2338447179e0c445f98b5d1aca11d423d8b4f065a30e42cd8b75157e31ac5f78d071c6a09f46374db58b0a04b41388dfb10da20dc3fb8c1701361ebc2c3857f07c61dfc6a58d1b0b1213dc20087051d2e2c7c5d08807019a1d943b787870f4e2cf44018c9918f62fd46428c8d189e307c55b8b5b15fa1b6c52e8e87191e39c43ff8c9b174639cc45a8c910106256c5b4899d013e025c04e8d6b07ca26f44e58b4b117a36d42cd8c2d164239a471d8d6f156232a46568be71cfa344c6038c47057205244fd8b189adf22d446485871ade37047458aef08f6345a6dac58504e237ec2c48ab716b62bf4041895b00fe305c06681170222161c27b809b08021ebc04f8d6b0afe0f944de83e3183e21b44e58b4b1b0236d42c88c6518c237643cc879716720f841ee8d13180e03dc6378bcb184a30246084c658b0a04b41388dfb0b0e2adc5248dad03ba2fbc6328e3517960b5c6378551196a361c0c9818d1b06332a5adc58902ba161a6e9c26f1ba52d0e2c3811d013e2d0a730c5870b12057455b858518b2047461e8d9704de09c45a14a4984fe0b546324dff9c761642734cab7166a39a2603c58702ba301a521c14d1b35305e60b857e99172ddc26f8cfe982f305c2c18587156e0fa462c4c178afe305c6458598982f160c2bf83e909ee16142c38c171486) (ReplayFast.packedGroup 6 0x2c6427c80470db62c941878cd5008226f455b8b4b1abe2f0418f8321063a164447487051d2e267465b85170a221dbc2c788bd14e629c43c38df1163634a43d08b6119b20a047388aa51c22166c59187ff1af62e6c5d48d811a5a32bc58a8ca7192a2b4455888b511622b2c46488c51182237c46d88d71caa3a2473a89f1189a258c6598af518f2322c5be895b18f92bde6b58585173215fc67f8b771b56010c2be83e90b12305c5b8859904da2b641878cd518aa011c57b8ab7058e0fdc2c3811d17d205741598a3d1a862b5a5cccaf719fe35ac2c28c1716e216641368ab717322e4c51e8e311b320fdc2c34e3196ee13e471882391b2138c67188aa89b330b1c1598aa91b3213dc65b4e3184ae38c257bcc1719fe2ddc0fd8af70b2133fe2c28c1716e216641368ab719fe2cd45128cdf1ad60f3c27b8ce3008e01045528285190636740f08cb70b1d36762c28c1716e216641368bf11ad636742bf83e90b122adc5df8a3f02ba371c02b82b502b601ac71d82c71412294c5228aa8947f0fdc2c34a458b22291451f8e0514622f22641c11d07ee161a671c585182e2dc42cc826d156e33fc6718c8317262d545cc84f71ad60f3c56c8d9d166a2efc5128cdf02420a1408e813b0b0e2bf46af821514aa2a94573857d014e37fc5544ae795ce2f041908591199638745198e05155129560ef8cb70b1d338e6b583e90afd320e2c28c1716e216641368b9919062e4c5aa8d9d156e33fc59a8bbf144a337c6b5857f07d20484142813b15522bf46718259042a03fc16382b114aa38ec5528a1f179136ae6b58b710b3236ac72184f71b8536ae27b8b710b32161460b826d156e337c6b58dab0afe0fa46078285008228940238aa503e20e846f2857d15e6338c62c813b0b0e2fc45e08c6f1c3a1642579cb710b32161460b826d156e337c6b58dab0afe0fa460782810b360a140208a25008e2a940f883a1073e0e8c5798de501b62fc465b8a57023e163c5ca8590981f2adc607813b1c9536ae2c28c1716e216641368d6b1732036c5aa8ab719be36ac09d8ce29b5715fc1f48d6b9b3a161460b8b710b3209b455b85831bca15f42bf8d6b07aa36ac5798dfd16ee0914721858f08ce0c446b28cd71986331453f841708320f445ec858919c62f8462c8def153e05946648b5d0b0e166c5b78a6b16ce2ed42aa8d029bfb16146d58041008e35ac1ea8c1716e2166413685831b3a2adc6fe8cdf144a33fc67c8aa517e207c41428c6f1c3a164472082151c7536ae6b583d50afe161460b8b710b3209b42c18d9d156e36ac5f08b17158e390c2a78cc8958f36ac6b583d5156e2dc42cc8585182e09b46718b550276337a6ffce1d1bfd36ae1e88d6b8afe161460b8b710b3209b42c18de50afa367455b87f709ee35ac6fe8cdf144a33fc5df8dab158e08546a98047008201bc7088aa50e0a346c74b83fb10da2c7c5f88e21056a38ec163859104ae0a146374e218b06388413685871abe0c8c2c88e1d050a31ba58fcaf3025604744ce895b0f5e160c2cc826d1ad637f471d86db0b3209b45128cdf0b0637f42be877f169616444748d7b163e359466083111722163c5088a4d172b2e5470e8aa8963f20d458f8ba1100e161c6c487a5167a200c64c8c7b17ea32146468c4f137a16644078d4f050204fc5ce876f0b362c8c3618ba30f0e360469689ef1ce6354474388b51562312c6488d2711622f9c57a88cb195631e446f8ca116fa395463e4e1d84ae387267cc12b19f1354e2c28c1716e216641368ab70b0613dc6b58cff158e08542bf8dab1b3a37f45df8a2519be37945cc8b551726354c5008e6100ae0ad42008e3b058e332c2c88257037231bc686854f04fa33bc249859a9cc30fdc2c34a018b12161404f8d9d182e2adc5b8859904da13dc6b58dfd177e15f450085871cc2049c5528adf157a163c1888447187235945ae859b065a057c1578c6b19d5280671085991ad637f42be83f51abe2b9c18f831d1996280456f858f088e2d742c4857d0502166c5a78bcf0a16297a6a9c585182e2dc42cc826d07e2354a563cab707f60fdc6e385869b57367460b8ab70b0616145b8859904da13dc6b58dfd177e33fc5128cdf0afe36ac04d8ac700822fc45528b8f042a2ee42c1809b022633e609e8cf8971f2dc42cc8583158e2adc2c28c1704da13dc6b58a251b5601045528d9d1bfa2efc67f857f1bca15f45c78d9b1bbe0784530858e977316246efc58504da366c6ef85909b37098416382b507e6161a6cecab70b0a15fc1bb8d9d1b362ee42c880430afa33745b483d509f634ec5e08dc70b0d34ee5dc859116e22adc2c28c170b3209b42bf83771b3a2b646cd8d3b0b1e37c466e8b6915fa040c09d8ba4977336742c28ab7182e2dc42cc857f19ba09b41bb8bb917e2036c68781fb1b36010c0238af316d22bf456c83d509ee2d7c66d8cd9850e166266dc57d061e0ddc2c48cdb07aa0dbc1ba837116d233646e283f70b0d33665b085891abe0f1c66c8587180a29bc5328bb11ada0ea467e8da714b52ee62c2857f16d22adc1bb8b710b322bf460b826d19ba0f5427b813b16bd343e60b858516d22adc2bf837716e2166457e8cdd07aa09b408184f7174a04ec5af4d9b982e16145b8859904da2da42bf8371156e33741bb8d9d15b22bf46cd859116aa0f5427d813b16bd)) (q (ReplayFast.packedGroup 2 0x11c2be857f18aa0c3c66a83e90b122bdc51c8e31023e031c5f88bbd0b0e057456b4bbd9ad616145cc857f19fe2ddc6d580430afa0fa44368c1716e216641368ad918aa203c3fb8af7177a1ebc3be8a391c6228dc56d8e531742201c5bf811f17e228243cb87a5167a200c5ce8c9317ea321464b8c4f141a) (ReplayFast.packedGroup 1 0x10041ff858107f6162455b8d6b0b26020c57e8d7f0b1135ae2b98d6b079e161460b8b710b3209b46b58ad919fe2ddc6d58b990086)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2002000000000000220020000000000000010000000000001180000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2002000000000000220020000000000000010000000000001180000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2002000000000000220020000000000000010000000000001180000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 55, 56, 60, 112, 173, 185, 189, 241, 253] 0x2002000000000000220020000000000000010000000000001180000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
