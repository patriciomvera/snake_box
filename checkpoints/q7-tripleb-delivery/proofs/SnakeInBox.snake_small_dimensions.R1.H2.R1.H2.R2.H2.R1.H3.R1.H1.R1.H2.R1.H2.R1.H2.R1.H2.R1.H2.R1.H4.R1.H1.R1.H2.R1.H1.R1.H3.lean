import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63ac7186b)) (.fork (leaf 0xf61d439863) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd55a3246)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xba15426845)) (.fork (leaf 0x17627c4d893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x108e0a264)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13623445883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xb5d64234)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x139842)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x106a0b) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe0dba372)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c5b8a7)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11361f26a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14224446889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfcdf23e2)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xc658523e)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12f65727a)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xdc5b124a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10de14266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x4e01c)) (.fork (leaf 0x11218d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf5de4258)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x11d88a)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13b846)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021fc3785f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe6dc638a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac678cb)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11862926c)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x102dfe260)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xcdd94242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13f84e)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd8daa248)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10ae0e41a)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023f4768dd)) (.fork (leaf 0x19a2744688b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf1ddc256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xb9d6c236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13a8c4)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023c4688b1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe3dc037e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba354668c5)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x115623444)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x109145) (leaf 0xc9d8c240)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13365f27c)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 4 (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 37 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21dc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdedb624c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bb))) (.fork (.fork (leaf 0x105163) (leaf 0x110619430)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x6d05a)) (.fork (leaf 0x15e27c4788b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12e8ac)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xc2d7e23c)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13c8c8)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x18628c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea5cd252)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb1d5c2b6)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11c63126e)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xde19c17827)) (.fork (leaf 0x1b22e44c889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xd1d9c244)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x10616f) (leaf 0x13866927e)) (leaf 0x1f63b4758ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 38 7 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61ec39863) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb613425843) (leaf 0x124818)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xde19c27847)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x109e0c416)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12b8a6)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb7d68236)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12263d272)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021e434859) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe2dbe24e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1722dc5a8b3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x114621440)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x14620c11803)) (.fork (leaf 0x1a228448889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xfedf625e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xc7d8830e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13165b27a)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 36 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3ac5686d)) (.fork (leaf 0x108175) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b3))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x5b036)) (.fork (leaf 0x19e2444788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf7de825a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xc0d7a2f2)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12964b276)) (leaf 0x1da39452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x129822)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac738e3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x11a62d26e)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1422741081d)) (.fork (leaf 0x1b22644b889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x122814)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13766727e)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21d439855) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12589a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x20238440861)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ce12266)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf3de0258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xbcd722e2)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x125e44274)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e634c59873)) (.fork (leaf 0x1021f43a86d) (leaf 0x14585a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe5dc4250)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c678c7)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11762726c)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xda1341680d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1308b0)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xcbd9031e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13466127c)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdfdb836e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x17e2ec4f89b)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11161b434)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0x19e27c4780f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xfbdf025c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xc4581300)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12d653278)) (leaf 0x1de3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15226444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12a8a4)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11a804)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11e635270)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e2744d81b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x107607262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x123816)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x139e6c280)) (leaf 0x1da3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 3 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63ac5586b)) (.fork (leaf 0xf61dc39863) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd5da4346)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xea1942a845)) (.fork (leaf 0x1422744d895) (leaf 0x154878))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10960b414)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15623c45883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xeedd63aa)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb6d66234)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12163b272)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021e43a859) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x12789e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de3ac578ab)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x113e2043e)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x11620c05803)) (.fork (leaf 0x1a224446889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12f8ae)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xc758723e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13065927a)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 36 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdcdb224a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e440879)) (.fork (leaf 0x1be27c4d897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10e615266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x5702e)) (.fork (leaf 0x13e2444788b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12d8aa)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xbfd782ee)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x128649276)) (leaf 0x1da394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x20220430841) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe7dc8250)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728e3)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13783e)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xba16c0e81b)) (.fork (leaf 0x16e27c4b817) (leaf 0x150870))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1035ff260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xced96242)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x136e6627e)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd9dac248)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x185703604))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1338b6)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15a2744888d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12c828)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbbd702de)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x125643274)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63d479873)) (.fork (leaf 0x1f61ec3985b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x128820)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3946a8c5)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1368bc)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2744c895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1005f93f0)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xcad8e240)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x133e6027c)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1161ed)) (.fork (leaf 0xee1cc33857) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdf5b736c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x14227c4e891) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219431845) (leaf 0x110e1a432)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x73066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xfb5ef25c)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xc357f2fc)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12c651278)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeb5cf252)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb2d5e2ba)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x1388c0)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x620bc1682b)) (.fork (leaf 0x13e2744d88b) (leaf 0x152874))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106605262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xd259d338)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x10a16f) (leaf 0x140850)) (leaf 0x1da3ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 35 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 16 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd7da8248)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xa213c2684b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10a60d418)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023f47d8dd)) (.fork (leaf 0x19a2444688b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf0dda256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb8d6a236)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12363f272)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023c4768e9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe35bf24e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x17e2ec5b8b3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x114e22442)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12222408809)) (.fork (leaf 0x16625449883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x120810)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13e8cc)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc39857) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12681c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2b7))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10fe18268)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x6604c)) (.fork (leaf 0x19e27c4888f) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf8dea25a)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12a64d276)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3945a875)) (.fork (leaf 0x14624c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe95cb252)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb0d5a2b2)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x11b62f26e)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x15a29416825)) (.fork (leaf 0x1722844c889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x131832)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xd0d9a244)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x137e6827e)) (leaf 0x1de3b4758ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 34 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1d439855) (leaf 0x1428d4))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xdbdb024a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2844f89b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf4de2258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbdd742e6)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x126645274)) (leaf 0x1da3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe65c5388)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233c668cb)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x117e2826c)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x420740c815)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1025fd260)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x121892)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x134e6227c)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 15 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe05b9370)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ea3945a8a5)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x111e1c436)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2402803004003004)) (.fork (leaf 0x14224447889) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfc5f13e0)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x13d84a)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1922a444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb4d62234)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11f637270)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762744d88b) (leaf 0x153876))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x132834)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xd45a1246)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13a66d4d8)) (leaf 0x1f63bc7586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 4 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f63ac6586b)) (.fork (leaf 0xf61d439833) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd5da4246)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xda19426845)) (.fork (leaf 0x17627c4d88b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x10960b264)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x19623445883) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee5d53a8)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb6565234)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1398c2)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e43a869) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12781e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3ac568ab)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x113e2026a)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16224446889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12f82e)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xc6d8623e)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12fe5827a)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 36 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdc5b1360)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023c440871)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x4f01e)) (.fork (leaf 0x11518d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12d82a)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xbf57723a)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13b8c6)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe75c738c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a8d3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x118e2a26c)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xee15c1b817)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x102dfe3fa)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xce595242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13666527e)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd95ab248)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x133836)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xf25dd256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xba56d236)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x124e42274)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf61cc3585b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xe45c124e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394668c5)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x13683c)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19222424809)) (.fork (leaf 0x16a2744c895) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xffdf83ee)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xca58d240)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13365f4bc)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 37 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1dc39857) (leaf 0x144681286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4e899) (leaf 0x2bd))) (.fork (.fork (leaf 0x107163) (leaf 0x110e1a268)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x72064)) (.fork (leaf 0x19e27c4788b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xfadee25c)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc357f23c)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12be50278)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xeadce252)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xb255d2b8)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x138840)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xee19c1b827)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04406)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1386694d0)) (leaf 0x1f63b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 35 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 38 7 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141852))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x124898)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xee19c2b847)) (.fork (leaf 0x1422744681d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10a60d264)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x110a1f)) (.fork (leaf 0x13a2444688b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf05d9256)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb8569236)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x122e3e272)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021e42c839) (leaf 0x148689510))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe2dbe37a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17a2ec5a8b3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x114e2226a)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x18620c21803)) (.fork (leaf 0x1a22c448889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x109159) (leaf 0xfedf63ea)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc8589310)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x13e84c)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10a175) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdd5b3364)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b5))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1348b8)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x5d03a)) (.fork (leaf 0x15e27c4888f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf85e925a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xc157b2f4)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x129e4c276)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1298a2)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63cc758e3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11ae2e26e)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xda19416825)) (.fork (leaf 0x1b22644a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x103e003fe)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x122894)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1376674cc)) (leaf 0x1f63bc768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 34 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 38 5 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1d439865) (leaf 0x142854))) (.fork (.fork (leaf 0xa213425845) (leaf 0xdb5af24a)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xd219c32863)) (.fork (leaf 0x14227c4d897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ce12422)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x85)) (.fork (leaf 0x19a2744680d) (leaf 0x14a864))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf45e1258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0xbd5732e4)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x125e44486)) (leaf 0x1ca38c52865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021f43a83d) (leaf 0x1458da))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe65c5250)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11762744c)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2744a815) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x101dfc260)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x121812)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1346614c0)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 33 5 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xee19c2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe05b924c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da394568a5)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x111e1c268)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x610a212422843084)) (.fork (leaf 0x12223c46889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfbdf03de)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12de54278)) (leaf 0x1ee3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x112a23)) (.fork (leaf 0x19226444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xea15422815) (leaf 0xecdd2254)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb4561234)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11ee36270)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762744d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10760740c)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x123896)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13a66d280)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61cc31833) (leaf 0x13be70280))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd65a5348)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe15c27847)) (.fork (leaf 0x1422744a88d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x10aa13) (leaf 0x109e0c264)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x19626c45883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12b826)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11b806)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x121e3c272)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e43a839) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f63ac5d8ab)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11462126a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12620c09803)) (.fork (leaf 0x16228448889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfe5f525e)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xc758730c)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x130e5a27a)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 36 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x103175) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x5a034)) (.fork (leaf 0x15e2444788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf75e725a)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xc05792f0)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x128e4a276)) (leaf 0x1da39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12622c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe7dc838e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac728e3)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1378be)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1422644b889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0xcf597242)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x136e664ca)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21d439865) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12581a)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c2c857)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10c611266)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2744888d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12c8a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbc5712e0)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x125643484)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x104a07) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1288a0)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c678c7)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x116e2626c)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x130830)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xcb58f240)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x133e604be)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc33837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdfdb824c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822844f89d) (leaf 0x63e))) (.fork (.fork (leaf 0xd219431825) (leaf 0x11161b268)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x79072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xfb5ef3dc)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xc3d802fe)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12ce52278)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12a824)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb355f2bc)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x11de34270)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1622b41882d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x10c16f) (leaf 0x1408d0)) (leaf 0x1da3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 35 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd85a9248)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xba16c2684b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10ae0e264)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15a2744688b) (leaf 0x149862))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf15db256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xb956b236)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13a844)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023c4768b1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe3dc024e)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63cc5d8b3)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xea19422825) (leaf 0x11562326a)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1322240c809)) (.fork (leaf 0x16a2744a893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xff5f73ec)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x120890)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x132e5e27c)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 37 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da3946686d)) (.fork (leaf 0xf21dc39837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12689c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2b9))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x110619268)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x6a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf95eb25a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x11e88c)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13c848)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3545a875)) (.fork (leaf 0x18624c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe9dcc252)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb155b2b4)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x11be3026e)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b22844c889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xd159b244)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x137e684ce)) (leaf 0x1f63b4758cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 38 6 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xea1cc32855) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2844f88f) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10d613424)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x87)) (.fork (leaf 0x10f18d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf55e3258)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11d80a)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x126e46274)) (leaf 0x1da3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe6dc6250)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac668cb)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x117e2844e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xba1540e815)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1025fd3f8)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x134e624c2)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145e84506))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1de39c578a7)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13583a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x640a813024043084)) (.fork (leaf 0x1a224447889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfcdf225c)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11f88e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13d8ca)) (leaf 0x1ce38c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023e46c8b9)) (.fork (leaf 0x11e23445883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeddd4254)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb5563234)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11fe38270)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x20230440841)) (.fork (leaf 0x1762744d81b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1328b4)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd4da2246)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x13ae6e280)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e32784cebb17153c1e75d8b889e0b3aec5c34f039d762e12750cea115413c067508a9e9dff3a8454e4efd9d422a6a77dcea115313a6e74d8a929df33a6c5484ef79d362a3a77ace9b15193bce74d8a8a9d3f3a7c53a4ef19d3e29ca777ce9f14e13bb674f8a6e9dd73a7c5364ee99d662992773ce9d14253b9674e8a109dc73a745074ee19d3a283276fcea913e13a8e75189e09dbb3a8c4ef4ea59d4a274a74ccea513a13abe4e18eaf1d3226d276dceaf13613b6644d86749daf226c24e4ed5913a0792769c89903993b4644c80e29d9f22740234ecd85da22c2765c1c90ce622ca764c6890f813b1e17282d69d8b159c2de4ec38a8615144614ec1916619a43e787b09d7f36247354ebd97421a2c5d14ebb970239e45c14eb98296229275bc06f00d13ad63ca87971cd93586456822d1ac208d274ac9e913d63a3e26d88a69d23139404188a89d3f29a473b8a6a9d372a1c5448e979d2e15c42b988a901f622d274bc8a501ee03e4454857511693a4e53b88ed14f13a8654a8e7f152d3a9e27f88aa9d5b295c52a8a2d11d228ba759ceb31486294a759ceb31d5a3a7450a8eab140e3a9c4fb8ea313ce3a847498e971d363a7c7488e8f1a6a34cc4bb4e8f9d1e2612748ce9113253a7e74f899c9d373a6c4d54e979d2e26ea749ce9313953a8675089d89d5b3a747558ea91d463a945148a2b1432284c5018a0513f627cc4f089d31d5a3a6474a89b3136a26bc4d18df313413ab64e18ead137d3ace74e8eab1d5228fc5208a2d145e3ac45128a13140a27c44f488e113d53ac65178a2d142e239c50c4eaf9d5e267c73989a09d5f3a544d14ead8a46228a74eca091cfa282a755cea91d4e27d2754cea91d563a7474c8e95138a271c4df89b3136a26bc4d18df113413aae75289d49d533a8c4f14ea79d4e3a9475089d69d4f3a8c4f24ea5939a39ec4e74ea393b639d44ee4ea19d263a744e44e939d2e3a4c4dc4e979d363a5c4d44e9b9d3e3a6c4cd4e9f9d3e3a846998d3112e93a8674789829d3f3a444c84e9d9d263a644db4e939d2e3a4c4d34e979d363a5c4cc4e9b9d363a746988d2f12e53a7674789809d373a444c74e999d263a544d24e939d2e3a4c4cb4e979d2e3a646978d2d12e13a66747897e9d2f3a444c64e959d26265474a8e971a5634a44b64e979d1e25ea74ace9113113a4e7498e951a5a34ac4b74e959d1e25f2749c98b1d2322744c34e8f913225e2746c0091252002a745c009124e002a744c009124a002a743c0091246002a742c0091232002a741c00911fe002a740c00511a6001a73fc00511a2001a73ec005119e001a73dc005119a001a73cc0011196000a73bc0011192000a73ac001118e000a739c001118a000a738c89f113622fa737c89d113222f2736c89b113e22ea735c899113a22e2734c8950015399e448800a9ccb223c0054e63911a002a730c87f0015397e43e800a9cbb21440054e5b909e002a72cc84d0015395e3bd800a9cab1de40054e538d3e001a728c69d000d393e34d80069c9b1a640034e4b8d2e001a724c695000d391e34980069c8b1a440034e438d1e001a720c68d000d38fe32d80029c7b19640014e3b8cae000a71cc655000538de32980029c6b19440014e338c9e002a718c64d001538be2c480069c5b161c0034e2b8b0a001a714c583000d389e2c080069c4b15fc0034e238afa001a710c57b000d387e2ac80029c3b155c0014e1b8aaa000a70cc4f1000d385e27780069c2b13b40034e1389d6001a708c4e9000d383e27380069c1b13340014e0b8996001a704c4c9000d381e26380069c0b13140034e038986001a700c4c1000d37fe25f80069bfb12f40034dfb8976001a6fcc487000537de24280029beb120c0014df38902000a6f8c47f000537be003847d000937b6003847b000937ae0038479000937a600384770009379e00384750009379600384730009378e001847100013786001846f0001377e001846d00013776001846b0001376e00184690001376600184670001375e00484650015375623080089ba7117c0044dd188b600226e7c4590011373622580089b9711240044dc9888e00226e3c4450011371622180089b870fec0044dc187f200226dfc30d001136f618580089b770c240044db983fa00126dbc1fb000936d60fc80049b6707dc0024db183ea00126d7c1f3000936b60f880049b5707bc0024da983da00126d3c1eb000936960d880009b4706bc0004da1835a00026cfc1ab000136760d480089b37069c0044d99821200126cbc1070009365608280049b27040c0024d91820200126c7c0ff0009363607e80049b17035c0004d8981aa00026c3c0d30001361606880009b07033c0004d81812600126bfc091000935f604780049af702340024d79811600126bbc089000935d604380049ae702140024d7180ce00026b7c065000135b603180009ad701840004d6980be00026b3c05b0009359602c80049ac7015c0024d6180aa00126afc0530009357602880049ab7013c0024d59809a00126abc02b0001355601480009aa7009c0004d51804a00026a7c023000135360028021000d352e002801f000d3526002801d000d351e002801b000d35160028019000d350e0028017000d35060008015000534fe0008013000534f60008011000534ee000800f000534e6000800d0005) (ReplayFast.packedGroup 6 0x3fb4403506b8e7a1ce446150698e1a3c9e79388b6a0cf136426e88a10176235c05b50658876412a831c8b105be0bf416e506187c604441df4eaf8b1e16547364ee9915619244514eb1914a15bc7e44e9d915a380470486cc9d570b0c3a088ae9d53168c2d28e6c9d670e0445a4ee587d23ff2773ce7309113a7e2cf85991cd93a6e45686a3103a1b5a6c5cd8b1b4a39aa750c2a9054a2302749cbf504ca2fda82ed05d1d263a8474d8ef1150a3a7c7738ee51d663aa47558e9d14ca299c7588ee91432285c52b8a5513d227ac04d850511413ba64f88a051dd2286452b89fb0a36228a774ca13140228445138a3b1486293a772cee514423ba47568a369dcf3ba47568ee7147629447598a669d274134557505d95822afc82e8e93156141767788a811df23c04752d04d15593bc67788ea51d46294482e8ee714793a965318ea314862932751d05d147228dc758905f9dc6287282ecee31dca288a771cee320ba417c7518ea520b63aba82fce9513dd417682489fea0b7228c4de84b9137d41665b98e8316e9415e5d78e81176141565de9055177a2efc10788b0a0ab22b43538bbea0a3228c63b877518f1414e82990511166335c4178cd4a0a722b466a83d519ad414666a8fcb19ad3dd67ba8cf71fee33d27bac8b31eea33dc8028cf49eeb3dd445b4edf9a2e3a2c68c504f9a3e3a346904ee79dca289c77390491d56280a772cee5209e3a5476f504fa092280274ac9e9114e27ac74a8f3f1141413655188ab0b4e2a9275ecba31d7a22d40f18ba0a09705d4454504993f23a444fd504794aa295c2a9854d1ce141165f78c03180a2fd45fb8be9122a2f82821c48f0a1d4106738903f9cfa39ba81bce79041240da81ec6e50dde12b481c8e710dfe230a81dc6ef0dd2391c2568e70a0731bf48185037837606ca81ac80f12c220227dbc8a105da0b947db8f2aa06732f41d28cbea0631c0c738502f903e203270cc8af114e135c80d88591c321c82816c4f5091e1222815c8b30cd61ed47238e510dcd40a63519027903a2032812c26f0df622b2811ccbd073232fa705c8a50b76388c7058e70a04322cc3d889550f65407e80c86011ebd407638e88aea03717cc4534e23914a3f2471185baa03318143048f30a02f09c41348e6ea02b2294325856b1f91404e454817d02ea01fc737818503022302808c8ad007209c4117500f80fe39ba806cb2916561834453500b988a311c7d28755115d40260bf88a8a00f20244a28810a00b10847fb88b2a007104445b50018c86149a7ffc2991b560a727fec1e106f93fee3c387891cd93fe635188b105d622b2714c8a51c4238a42dc4ff790da229a7fac8a30a56383c7f9c5351ce13fc645682351ac222cc1af83591b6e364c7374fef8a2a22827f6c6ad0d5e39b27f5c38f072239ba7f4c32d065639aa7f3c77511453f96457872312aa1c92707c8a30a56383c2934fe39e1a08ba7f0c71f115d3f7e20f831708293f763d688b29fb7209440f8829116607141164fd98a9e15444614fd78fa21f343e587cf1ce215242a588c29fab32f43e98cbe9fa71d443ab8e709fa31d443a687571ce23f3e2e688c29f9b207435488089f970f4441388ac9f9316dc4524fc791660e4406f835c9f8b22d40ec838f1f870e1c47883809f832ca40c68b2a9f7f33f421f8cfe9eeb33d467b8f7510be22ba7dec7470e8a39c27ddc8ef02a13ee63c8878f1cd93ede26a88ae9f6b2b745784fb3925e14c270dc727115d38367068e1b1cd93ec634488471ea53ebe1898f8a9f5b10644604fab875223027d4c8a51ec623c479b4fa78f8625643e34fa18e123e827abcce51d0e339a708ce111ead3e9662282ad188d3e8e65e8cbf0fb21f6c7384fa18a721df27cfc58d10193a4674888a29f3b305c6164f798b1a21143518f789f37320c7428c849f1f34047c74f9985aa22c27cbc32108153e5618b840c9f2722d43418e371f113e461f981e69ee73dcc6854f8f9ee634227becf7d115d3e363e687cb11853e2e20f84129f131f1445a4f87914a0ddc1b981509f0b072c33888b29f07107c2074f818abe39c27bfc2d711613df6141890505093dee422880a9ef320344b5880a9eef32f41c98cbe9eeb33d42118cf69ee734147448d069ed73dac4514f71904a1a8c2c9880a9edf228c25b8f689edb253c30f4f6b8a4e24dc2944f699146190c27b85269ebb3d744504f678b1a22ac315864309ee222430f4f6588aa202c2c988aa9ec705544524f6185aa22c27afc6f50dee230a7aec50f126e14327adc68b11693d6634086e49eaf394c7384f559652060c5954f538dce25743724f239e4622ba7a8c38312160e127a7c6430c3d3d36412858d108a3d2e351880a9e933a242264f47881e22da7a2c6630d9d3d0e10382011cd53d067388f310cfa1bb279fc07309ba22ba79ec0f506f93cee452856d0b6d3ce615582a71cdd3cde0a788a49e6b17fc7984f338dd225643764f318df21bcc7384f2f8d6220f43724f2d86261052795c51311413ca61908f27886e102a790c73b1e413c9645882eb05ad3c8e72587231e431cfc7384f1f8a2e228278ec8a50b7e24fc2dd4f1b915210e404081749e3310e42054f178cd63c563e787ae9e271c2c3878e6c9e230bac4504e4b915e1c7c72587229e1f22c41058ec69e1b096412f8e6e9e17349c69b4ebb9d76)) (q (ReplayFast.packedGroup 6 0x115c0c84ef19de23b8a824cef1149241248298a5c9df73bc477d8edf14953d5e7ab8f74a3133d5c8c45187a30e46228dfccbb199146f665c8cc8a37732ec66351b99972331a8dbcc99195546d664c8ca8a367319c74c51b19886315a8d7cc4118ad46b66218c54a357310462a51a9982e30ba8d3cc19185946965f88c06a3472fcc60351a197e230228cfcbf3181146767768bdc9d772d3c75d519b96a23aea8cccb271675465e5928b3aa32b2c9c59e519395f22c3a8c8cafb1621417682e8aeaa31f41745744ee394923bea778cef11dc6287a778ca1b14693c2e6878f0a9ddf34347854ef99a1e344a780cd0d1a2546368c68ad29d4b4634568505da31a417456a4efd9dfa2ae28c6d18d1d4a3c0477c8eef1de22a0a8c6cefd1579462e77e8aba9e1734447854f739a063dca7baccf31ee946266788f74a14333bc8504f5799a63d5a8c3ccd11ead3b6e6678edaa0a3333476d4e9998ea3a6276ecc731db93e6e6388f9b20a231f27cdcf9b191146166199183983e4606606917f97f245f65f1917ba0aa2f3a776cb9f1dd93bd65ce8ef49def2e6c77b4ebd97323bda82bcb951dfd4156781905520ae2e4c75e8ba4a0af415c5d95055a0aa2f0275dcb631d753c265b08f089e0f2d7c783508b96ba3c1a82ccb591e093c0e8bc8f0320b22d5c8458b68a0b341645bb5179968245de5969175962e45ce580917195de416e56d8eeb958e3bce8268ab29df7296c824504da0a6413477d8ef314f62964775504da09a2a9a829ca471dbf286c5184ee1935e3b82827c9ad1dc13c2e785904f1dbe3472827d04f1a493c2e78590531dbe346a829d04f1a453d5e7ab8ce320a6336a7abcf5719d53b6e76d8ce120a6336276dcf5719d13a6674c905119013a667cd8c8c9dbb3b748288c7e9dbb3e6c6454e959d2a414463d4e959f36321a776ceed1d2a3af45d64e95a0ae2eea776d05517913bd677a8eed1d7a2eaa776d05717713bd682a8bc69def3bdc77a8ebd17513bd682b8bb69def41545e24eff9dfe3bdc75e8ba69def415c5da4effa0aa2f0a75dcebb1dfe422c5b84effa0b22dfa784cf091dfe422c5b74effa0b22df2783cf071dfe422c5b64effa0b22dea782cf051dfe422c5b54effa0b22de277ecefd1dfe3bbc53f8ef69dfb41345555049a0923bf477a8eed14f941268268aa89dc33b848248e951dba3a6476d905aa2df1594453516d98da3b34635516b8eea228a8b4c8ad114200ec05a80b30456237480b502d9d5e3fb473684b320593f3e39e87391f9e3c827e8c7551fa1459e45b84350815459673b811901de0362842cc45188e402c8424f4b904a3d2a7f3cfe705b13e0e7c188b6a2c739cc8164fd79cea02040344fd98f961f347ec8fd6a2c339d40378068a2bf1dbc4514f998eea3e627b2c4531ec9457677481a09e533ca445b515b8b9605a452b8a550a8214ec84780c31141456614e890b053d455e450851112663c7a8aace7f072203ac0ac80df0215454e20788b69edb3db445551518b7622928a7c40b116d453620988b6a2970df445a51498b7a22928a3c27f115d451673c865c9d0f3a1c42951438f5e22ca8a0c7c9116944fe3e188b49d133a24440513d8f8222d289dc7c7116944e6745845ca26f0b74458513585b622c2899c2d9116144c628788a0a25f1434450512d8a222282895ce7d09e544a639288aea24f1c8445751259d2e227c2bb51239cf206ca890c723115d447e36b88aca23b1b54456511b86b222ca88cce7701b1445e14088aea22b0a0c4575113850e22ba888ce85061d443e14288aea21b39d4034510b81622282884c0bb1141441e05988a0a20b02d4450510381722282880c22d115943fe739802ca1fb054445250fb845622b287cce8103fd43de1af88b2a1eb0d5c45950f386ba22ca878c35b116543be1bf88b4a1db0e1c45a50eb870a22d2874c3831169439e74383fca1cb053445250e39cf60172870c1791151437e0bd88a8a1bb05dc45450db82fa22a286cc2351159435e11988aca1ab08bc45650d38f6222ca868c7b31165433e3da88b2a19b1b3c45650cb9d16224a864c6d311593a367468896a18f1eac45950c5881a22da861c52d1145430629888a2a17f149c45150bd8a5e228a85dc529114542e629588a2a16f187c455505f9d1a118a85ac39507362302751c8b3105a3fdc7ee4eef9dde3a8c52f8a611d5a42d47518a5f1d5a295452b8a610a7629145248a3320be285c7538a18a16b22845218a491466417c859ca17143242c604c88b09d47290c7514fbd988a3ef462350af916a10ec45a80f51dc942b6450862509b23caa855cad70b8a2b62854cf390511429e18d8e6aa14b20fc851c80f12be201a82dd05b13813a8e7518a4c9eeb3dd467d50a19eea33e274ace9513d9412682489fca13f082c1078845100d4276403880b1f721af4244509b8da222b284cc3e507b2230284bccdd1082337a84acbf504c22fda849cb290bf22caa848cc450e82311a6d7c8ad045a36bc117508f8ba605b4738908d9d0239ba845cb671dd22d92844cb3716722ca45958b1d11fa2c52843cbf50df62fda842c74d1185420e1ff8298a10322c416a88e505b941fe11888aca0fb03d41c2507b915a08d446b8230a0f322a421d807f209541de25c88a2a0eb207c81a507382a62292838c2d9121e0b52837c84520db) (q (ReplayFast.packedGroup 6 0x3f2c459530f908a12dc372530d83ba448a985d30b0ed20bd4456530b8eca22ba94fc07d253d391e723913ca61314fc29e88c2a60f22c4109930586024202981cc13251f30ac61e928ea60322b47988e710cd2447a97fc2631cdd4bf621b8414a5f701ec94f52f98b8239c297bc28d05163f0a97accb7237e4a14979ccc3198a3ddc6568cb0a5e3197c8a252ef84e243ea7a8c8b501d60e447a852ed965217ec5955049a1562b148c04ead984a30e46264ef19de23ab482452eb869243aa974c07123e54b9e827803d1dc14b965ea8be8a5c72b5c2eb8ad8a5c332f43f48cbe9efb22bc03882ab1ef94b7e56b816115b14b7662282b9188d4b6e73791f3006a490293ed2950df249f296cc43b03c20a6448b82a2a29339cc7354e2d914a159c89d8e2d22914b5e45a8eb3121243aa96acca119614b4e7808eeea5a32b5c2e98ad8a59f2bfc58352cd8f2a4b1a965cb290bfa2caa7e9cc451fa6311a709ce1b1c263f82964c1df22954b1e3319144a58b0fac45252c3916a10c41c68eb2a58308541088e6aa57f1ba44ab86eaa57b12b43744f79904a3de295dcad70b962b6295cc8b5195e3ddc8dc8cb519864a1295bcb8f1f0a2e428f4cc6b23d231b295acb8f1d962e42941c38d25054ace594860716554ac68b58f33095a228a947d1b120b246cc63191b51dba4a3a957d16b0dd24ab625b88a2a55722b43368e9aa553295c52a80c3254f032473752a582ce439a951cffb20514a8661e8c50a53f01ac886529d98a2318a94dcb8f24aa2e4294cc7f10fd6454294bc04524114a567988e710cfa1bba949c2e71efd4a4640c882311854a3e8dc8c97250a4a36652928b996a330a944c689107a1bba755ceab1cdd4a1e66e83eb19bd4a168c390511ee642847808f8f1ddd4a0e1c588c0a4f349e445a5281916244cc4888f7ea4ff2c1c58e527da4fa255c25788450dd549f625788450dd13ec625b8fb0a4f719f4738527987160f6c87552779fba38ac8675275891a3b9a939d0c1126a42e2938cf27116949be456881d24db19b4935d0cd1c0a447a934c4970a6a3fba933c8b3103a1dfc7db5265914614cc26f90c2a4c70f148305261915e19b44358fe0a4bf22843af8499114213643189130a4bb22cc33685631d453fde4378ff7115d496e450853309a63caa7dbc8b324224862788cf1105d614cc7db5259a29e10e44545257812a025c73552559d96071c4575031a062181c3059254a063180c305860d0c0e40c446152558e0a39c2929c839102a2042928c33d06a24532927c8ad079200ec88050dfa1c223bc86f524d812a025c8fb524b82e205bc8f35249a41a41ca923c5610fd2431a922c8171021490e0ac90409cbf397c4615241825223ac097523f915e070c1539112a47b36bc8f98128a477033406588c0a473124477352378b36165c7365235822a39aa919ce91217d48c63308679228948be31d86471f1948b670790b91c1248427d3cfa71169382e37286e91c86382a915c4931dcd48a63cc88b7244f0ca43c988b4a44b16744228806a447435448190d6a44301fc870521f916621ac3369142a43b228426a85331e55486e7388f310cfe1bba90cc8b3219e434433492178ac239c290ad0d11c9a3f72909c7810f0639b2908c7cf0fa239c2747ce8f1141402645490db11c640227ddc8a51f763cda907c593103e204a853c319214d48360ce819f1181482e0dc9122a41300c404b810f21fd481e0ef91229f5f3ebc45b4d8381be04b26c2cd851b06453a902c8b70872453c901c17102de39aa900c8ad006647c28ffc1bd224547f60ac815d1e7147ee0dd8e6b01ba0c7c0b791f981de44628fbc327064a39aa8fac12511ea049a8f9c15902ba39ba8f8c8ad038a0f3c88051ef8b26209481a4fc39f8622d27fbcff7084622ca8f6c8a901d2061c87051eb8072057409550758b2641d26b2cdaf21aa049c6b280db1cdd47a617c8761115d479e10b82191cd547963c591e38d024512765cecb0cde22b282ccc5118a63e9461c8c1b18494426450910911be4412783cf05232e2cd47d08ebb168e3c1c82b919d164241645eb91d5234a2cdc77b8c0123b23e745a58c13184e3c2477a8bd917da300c60a8c29235a30fc8d98c51236a318c8dc8edd230e325c7b98ca51df232d47858cc31f1e414485051e1993e32ca74acc9318de3a528efcc4918b947766108c3aa3b7308461a51d997f6303a8ebd05517c947565e88be49def2f445f55059a0b23bda82bd05920ad3e865978b42a2e32cbc5a45179a0b62c62782cb0316313c0e5818b1e9dd73bac578504da09a2b3a77fcab5159d45de8268ac8a3032ad45645185a30646146255183a2fe460c61b517fa2fe4604611517fa2fa45fc608517da2f645f45fe517ba0aa45ec5f35055a0aa45dc77f8f03172d415682a8bd2a2ef45dc782917916b545de8ba9177168945d68b99175166145ce82d91731635416e82d91711609416e775905b15e53bae7798eeb15bd3bce8268ef315953ade73a8eb6a09b3bec8268ab69d0b1d6c7428fa0a08309c4380870704d24102847c5cb02d2423a745c6331d161d7441888691125474e3bb84a2a3a321ec33b51cf911615e28e6c1a50345472e18382caa3930c1c0f451c7860e07428e2c3070095470e1f98332a3830fcc0e74f7587e6012276fc4410661414e22080769dc7) (ReplayFast.packedGroup 6 0x432aa0cc31d063e39aa9f2d3e5114d4f9e9f388b29d4f122c77350b1a1623a9c45054179ff6401aa0ad1b32369504e7ea88b4a8234fec9ff88c0a81f3bcc7758fb525be2b0aa06cc4d28174e2c62f8f9aa8131f7c65f50dfa1be22a297cc5c325f1501e6a58d49255222849af88a2a6b322cc64d8ca1196e46fc8c38f73267a3e3c850935920a1501643290caa53b4a7476e54039eee3e8c45a540184a22f829ffcbf5204a2fda9fecffb0cce45129fdcbf717ea09b49fcd08711594d365fa891517ed477e8ef8e94a3c3328c65b9351237e326c8c391e11ee63314828934ca7ef12dc37453f588aa22c29f9c5a30f22201a9f8c6a31f9620429f7c6891e5d4fb609788d902593fde7fb88a6a7d722d41c880ed25ad3b2641e8ec8a7d320fc74f8806a7cf158c40f8fdca7cb252480d53e3841e1a9c45653e1a50603040638feaa7bf36d473753dd91522c4c84993db963a2cca9eccc6321423b749ebd051251b4e2494653d5998641429e9c1c123e54f467e08f55118143ae8a58dad21d54f3e0dc82012619422659c908916262c727efc4391fbd4f361919206a597123c77352eda5da4b2c7384fab873e2302819ccbd197e40cc7d553cb96524de459553c9915a41fc48090d4a7570e4c1d588b51cde1f649d553c798a2330c6318cb51dba4f169c48ca4a787189c41590caa783135473853bf916a0f848a553bd916a0f8487553bb87421f4c45a53b9916645bc8634ecb853a241c14d5255a4aa3b2c4565117915e444c46f9116a7674ecc459513f916a450449f913e9d1f189426c91309e7f3cfc74753b7a6664ed673d8e6ea767450c49d90cea76339ec15a8e6ea75f00ec09353ad81e2452a9d5ce7b1ce14ea63429144a74f1a14343914aa74b209440953a3903a4c9a9d0d39b02554e7e311862902514e7606f839106c14e6e070916f11653c3e45884531e1d4e665f08bff1802421c5e691d49c9f22b401d83cb220149ae88f926b1c9e39c29cbd1071af644129cad30b226d4c0e56b8ad902d205b47374ff38a663fca6c7c1271b1e04a2770c4b721713bee0ef920aa5cf36e47375161810245827cac8b7083e3e5277eca431de14bd62818591096648aa751c8b30cca3a8a84bce7f1ce14c7e457931f224d4a16942909725e94a164599097196e46fc9ac9284a1674a1c45090b315863bf456688a525ce28bc5708ae315ae2b648c0915b1df545b684b916d1dc2301460a8bff26054e4e9438ac5114a2ac496f8efd159a2b82947d09722da3b8494752b9a12e4ae29c8d097250946ce8b691b29d2b3b848b68e949f3745b47cd518ba50e462a82bd2b520ad415694392b5253641545f54ebda56a3af28bad287253645d45a44ef5a56a3bd28ced2b523393a969438ea4a71f4a1c77e504da5364a1c826518da50e46328bfd29b256a4a1c8bf8c34a2f74a1c95a929b22f5475e94d9287256a475a8bcd287253645e28b9d287253645ca8c1d29b256a4a1c8c1517da5364a1c95a917d181d45de94d928722ed4e3694d928722ea2d0a775d28725363baa779d28725363bca778d28725363bc2783cee1256a425c8b68f06a0b74a1c94d905b163d464e8c79192a323463c8c85187a12e461a7abd0971ead462684b91889db7425c76d5051a12e41428dbcee1236d46d677091b49dbb45b476e4e99a2da31a474c538b9dc232529c4cee1192d3e1627d84fd1cd93b2e7658f85115d4e1e0799118a70b03d486d536b915e39b49b593838cc63f829c0c4f50b3e48e29bfd08915fa2c1a9bec8151036230a9bdc8a31bd212ac7fa53798c16181c738537783c20a629bac5db114d4dce45a8e71242219fc7c453718ec6432a7adc1e31eb54dbe34192c6a6db449c4a89120a6d71c443898e6ca6d32fd48208bf6a6cf12dc42386e49e7f3cfc453536584120834735536391620b9c16c5361910e4892838d07111614d7e52b853b14a94d7650b8a19216613e44504ead915e30747d28eaca6b748448685359998633147ea8caf19614d5e65e9333197d4d5612d825d11814d4e45882e705b54d4684b8cb725e646fc8c49051269f3dcc9a6d0a11f1e4cf29a5d34726933aa440353478d421a94736534588aa22dc44388aaa6871a8c40653418fa60e8c45a51e99162082c17582d6a56f0c0414c504f903a204282ec6671fb9463e943918f20ba4b7c561505d9d4a4172770cc8f24523242943ca77250e29dc0708a78a50f22cc8b78a78a12f425c45a8cdf250e4c4294dd29b1dc24b9c450849b209d4a6e456904f007e3b8295ad2b5115e4a6c95b88aca2db31b4635933f22da47a4456533fa616228299ecd151e154cee8558ab0a67322d40f083df22954cde45784d70eae4072772cee511694cd645b84351f5d4cce3f487e71ce148fe1f583e11015360e0ac8d829efb3df491f8e6ea6631bac7118f30a48f491c459532f87d60f844084e479c8e44ea996c8b30ac219947ee532b83c20c041505329814e02948a35293a52622c26f9cdf31be242fa993c8b3115a39c490c86691ca2447a992c8a10a6a125c9349323926244b2990c5370a72230a934d26911414c7e4998e1aa63b393c7249126a637228c73884ad1fe94c664528845096e3a7c70550ff805e010487f5317860245ac79892b124354c561f083bea627051c0a290eaa55f0c0442292aea62321144524fcb905e)))) (q (q (ReplayFast.packedGroup 6 0x3914729913eaa0f22d48b58301108e19fc89f8e510dcd54164589135122644caa81d21111655406a0392a923e6037c09554ff9fda4afaa7ed30b226d53eea7b88a314864d7c77954f99dfa53de50b90b1143139365848b1d292539067208e4d227d51b6a3688aaa9eb12dc3b786f0a9e710e420854f1a7162fb2a77c8af0ebe53aaa76c8af226e42043b088a129d7136480e54e9883e0c5c7ca88fb22994f6662893d8a7af508c9eb54e788a622c2a72c6a90d5639b2a6cd4d9114d538e73594e181020a62a6fc8b3103a433aa6cd4d5116a10e44568ded1bd2499c45585e50bce1674a6c90a527ea4964a6ec91d2005536618b94d8a9b709cc15054d99156496422988b0a9af17842f18e6ca9ab22d4454856f107e391aa69c8b108a6516aa68c83f0efe20329d6c8b523ee07849d6513b9f12256c89d544b85c2512a84bc2b50ea2425aa67c5e5115553365fa901717ed532e601904517ea2fdca4a8bd50e024f2ca64d08b16662d1aa63cbf5298b50cc5fb4d959b2a39baa61d40b1941530645088ad05e600ec0e28d8f22d152fe124824320fd52f677b943ea8bb037488d4f09a28e35f4889508ba31a422a75dd18d23322c8c75d8b37233a2d2c8d28f091f3a4e2c8d58bed282a300c8dc8c1528ba4e4282bd18d20ad52ee8c68f08a33746348cd54b9a31a3aea8bdd18d22f5475e8c691d6a2fb46348be4f07a31a3c1aa5bc8b3083e0c4c87b54b58ac23fca84bd0971cdd3f2e7e583d5115952ce2f588a6a96352c49bc85f5201152c673893790bee4022a57c1d3224552b614e829b22d63d6c37754ab995a22d47768cb5250a46fc6509391193a3f5466152e9a22644540df92e8a953106420e9468a94f107489c5109914200d48844d6f9ade35c482554a581ea0e226bcc2a11af20a628d3cbd517de41148cf8c15234e30a48d58c3d282a31448dc9423251a4e426efcde31bbe229425b9452a67b309461f91b1282a46e48c38f73267a3e3c8509051198632d49e2942318a241648488c30a59f2cdc8449093259d528e3c49074a9434fd4443914ca93f4eec9a08e6ea93b4de4453549b95ae176456c5499a566229aa4bc8a5096e190c711549597ea1c1c5fb5493966a2bf47825491993632829dbd341276d4bfe656836b195d3a4e5fa8bf71d264bfa9e0d3c1115d4ede9dd93b6a91f4d748c04d939b2643da791c4e1217d4f069e08f22a89b22bc39d944ca77f22d407a93bea91b4b1441e9470a913522445a548ba58a0ebc407548987d251c2a21c8a1288624ac90e518d96aa4ff45a951b7a36e4634a438acca31b4634572548795ae2b6456288f91585521665e93ab197d4b169629483907a22d2a40c4fd247151fe2f288a6a8fb114c94950c79166158c33690c712ca3f72a3dc7d1115e484426a8f22a8f315042a38e70a8ef1e14459510f8d0212cc7364dab9b4e36ac88754759b7236cc88754738bb617942f388a9116e10dc2298f96a8e322d421b8f3ca8df22cc8a1895321a151b62f388a6a8d714042818e6ca8d3057c0ad88c0a8cf4f8c7bf54659a7a34e445a91f7086e03cc75954639022250c4034ee5916a3b941f481e128c3246c877545f915a0b940e28d609ab7356c6b190e4a8bb30a46618c3d196a3144a1193c4a8b722c41809446a8b32ac477f8ae115c64b7c5619180a8af44849b694559d9a22b2a23c8b10406511aa29c8a51d3e3f22a28c8a5096e5112a27cc4d189e424461891da9cbf3b9c91c8e5ea89b19ac98f4eaf9bba3abaa25c2e9118151267f990c0a88f0b9489b5443a8862282a22c8a50c963ac2a21c4d50a663fba8b1ccc11db53abe7579162a88322bc7d28c1d1dee301460a8c29187a3144a1193c5196a330c8c48f7325a63e3c8508edb198232c4650940b1d5a304ca1fcbff212a4e6272fc03f1159489e45a8435244e3b928cac8611d1146668cc919516522cac5908b1511fa2c4a734ce691cbd3db67b690b71d7b4fd445b522d8a02140c75a535d9146290c9ae8ef0a48712cc95f516f8ac645bc2b09243025548be451922f24594e2645282a9054a47f492451b3a3664e2274cce99271146d674c91b4a117422c75e4ea59d4a2b928dbd18d15cd4e269c491b69ddb4e246534f9b9f3631246304ef59dea4ad47768bdea87b3bd45ed538b9dea2f627cdcf9b27153b766328edca8773e944578fd30ba2173484252c590964b129fec8a70c6e065c450541d9bce5072986cd3f261937866f093fc9c5b38b445a54278ebe509aa0dcde128353b2676488b4a6f7379c9bd536f8d424dbaa1cc8b10602080c89a52cd8d524b32958c301256150de27b863b0a6e42e292cc5e5116e179c2ed9258a3cb1c548f24f8b8f1a22dc3bf87931f1622ca83ec8b5086e41f278bcf17116550d67fb8424a7031aac9c053cf864a4f3aa19c701202e1c1c84b4fab997a32fc8118faaa7570eb49d5536da6da22baa18c31503be40da6d4c8b51b5236dc1bf5223a44622b2802d3f5200a21548014ed3a4aa3b4aa17cf3f113201d276cd2551db13bfe8c58efea19b19b440e90cca85b3704460542789b2509aa15c497223950a67f49122a84f19b44358728a84b0c8445a542398c63b72a10c4b71f915076a0e88b2a61b47dc986541fa3fe39aaa0ed2110ac2450a9c0c4b12701506e6ee870b0d0a4ff298cc8a5261e1a0498c50cb90d2) (ReplayFast.packedGroup 6 0x180c46155a39fe6455aad0c66d2039483e3bf920eab3f53b4459559d8872437a7d3c9411f4d50b6456803f2859561e56195871149566e7008f2aab334c3c7218ff4aadf55bc45a51e39fda478aac3d1772b0d565e27b88a2ab2b229c1da83b724b222aa8f1c6670f0e478aac9c66723c5498626c9260ab2350548dc558fa23a39baac2c0a32b09563696e8e6f2b17311415a8c46ab1320743518812ab0f3ed499d940e9d1b1dc47464fa79bd237b47d3531b9bd24c6aac2c0a1024d458e6618cb122c64d3a9d8cc45188e4b749d88fd2aa3b22cc335951cab07199c3419144aa9f553c9e0d44d278156063338fe09d4f129c753557f8b96174c738557d9146190caa45569aad244fc456557b8e0e4ac29bdcff326f612acabcc935218155de7f68e091bfa3a9c34186eaaaeb12a4753cea91d4e39b27d3c8b5242245047d3867f0ad239c2ab3cfed2acd55ce5948b32aae3199ca6b556f90ee3b22703cdfd1c0e4542ab6c7f90fe642daab5c5691f4d55a68ab803f1c55559e45284b70ede383c98c4e2ba27e38ac7955557aaae39c29b5c5e90bd64daa8c2d1d723b14a1e158936ca53731141588c46a56b12448984e958dd624bc3775239896648e2a48c7011ce14ae68ef918d234f3e9460d4e5f896a397a77ed0a11f1d50b6880907f1b7a50b2a87c41708362302a6ad4d52a1d53dea7b8efc9f7f302c7df91a6a67b3efc99e54ab9f7e52aa942cfbf1dda4a1495c9490a81f5354a7b940ea3c33efc8f054419f7e302ca20518d981653dca6a918d1d2a4ad494d9287230a317275dcc0b1f7e3aea9accfbf26b155967df9284a6a33efc9a8516d98163efc8b6528f9f7e4a3a9c8cfbf2721476660591d8a0ab5354a7b918d20a945d6a7b94d522e946a660591a89f3b302c7ce504da9ee41328bfcc0b29ee53548c6917ea2f753dca6a917aa3af53dca6a91d6a2f353dca6a9178a2e753dca6a9172a307302ca6a94f7231a460a8bed4f7181653548be5177a9ee45da9c6d4f729aa4e32775d4f729aa3baa779d4f71de53bc6a7b8ef09e0f3efc6058f069f6b53547da505ba9aa53dc82d5193a9aa464a8c7d4d5231e2be45884f739f7e3dca7c7cfbf1f1d558e6058c12aac3535457b555fa9aa2bd2aaecc0b18295456aad88ad2a2a4362aadc75f093644c2930c75f24c1555e33f95572435556626c86251c4238048985557925e1baa710c8ad0c4a42b47109156aaab147c29086e49f673ecc8614f358ede12cc372501fa03e3cd47af5553916e453447d90c4aaa313dc7f98518a8a7229432184b128a554569859514aa9f22d42b387d12275553626c8625115a13dc7f98f1f215a388601f8e2ba616440288cc0dd2231389645a8e25203638ac710913aaa971dbc9875549914613dc3b79265263538967128e2f1f11493e45682eb249d551ea6a8c0b29ee45ec8ec950922f94d3e7df9189269d5516a4f8e7d2665550e74188c0a7734e6c8a189672771550640f8593101154fe7e58128a75f20744568fcb103e4ebaa9ec43b277d54ee25b8e0f1c1554e645284b7108a454293ac4a524e954de8b8908a9c1b00ec70655359f962022a99cfeb071154b607583889c77243487d4e1d915a39bc78681b521ad383606e83cf024d3c5640e8785101140266c890089c8f36e4722cd991cdd3d3e7869222a0bf0c1482f4e4181ce036c88c5503915a0f3c87d5509a69a2f827dfcfbf2a1222d467e887919fd3efe7df88a8aa1333f421e8cfea323535457b9190aa0f2c8c844513f9e5624b478f552b89ee228a88ec5f9031622a274ec8ad1d3a38244af911c9bf3168408988a49d3f12446fa8df1115a397c1e7907ea7d303748fc54d5a8da2bb29bfc8a9162a2c849bf5525916e107c86254ed916e10e4a6e4f95916e114c7ca54eba9d653b4456552fa172142477354ff9bb612d4a7f54eb915e420489b88a11d9a53aaa6cd4d91bba54bc45b9525116222d4a6a845327ea22ac9f48e9f1bf254ac4a588a6a9ab54bc45b94d5087251b445a94dd11661f3c33f913eaa5722aca9590b6a9b354bc45b94d911625354a3688b51bda37a421c9507121e5424169867f29ba540c89f5507916254bc45b94d50872541c4558e4129b23d3ca928e4528da22d46f68de91c8e22c4a9788b729aa10e4a838e4129b23d3c722946d116a114c8a79137062e3b344598f15203a1f3c706867b227d391e41f859d1c8e3874736867b227e484445994dd268a201c71d8e1b1d9a44d445190b10c8654b485b54dd916e53748a74d639ac639baa98cc4d298554be45585e5114d54b64a588a69e9f22c47a7950905ca536445b88a70bca22aaa84c8b12a0e22d48999505226a4f8c41f9345100e16744555507aa0e228a7a7d4d528da22d445590b11e9e183c4a786150c3622dc7b6950929e53d3e45590b1114e252c2ce8f4eaa57190c4514f4f9e9e228aa94c03904be4f22a83c4b72a0d5496a9288a6aa4f0714a0c8d4f220154962f188aaaa13107c459867f2a114f5e62893d6aa474f1465a5521916e10e47c14f9f904a3e7aa8fc59d2149547645987cf219d48d608b9234aa374754a8ccfa120ad545e45981c5083e43daa8ac03f2261544e14f88e30541544679c8288a44310e49104f159e2a22caa87d4f72606501ca07550d9652061c595550b83162bf45958b0727b554263e7913e9c8b)) (q (ReplayFast.packedGroup 6 0x228426c83cf2d162f845f48c5b195a22d4b138c9d17c22fa445683cf1142136421c8cad116a370410f9691197a32fc3ec87d50fb60eb44198ff3208220d478f8e9523a63d6c76b8e7b25624b9ab13cbf52a062ffc01f95632c4e455a6dbcc9d114e228426c88ad079e5a2c5f08be9195a22d47959131007e3804a818ed71b82474cb488835197a32fc7d18db70faa39f470a883323e639949d0901aaab332745e68bd51152228431284d9115a0f3cb458be117d22fbc8cf90452aba46a462d8cad116a556476690d71b825a4465e8cbf0fb21f6caa688a2aab3228426c86252ad2327445488ad2262556401f8ed720fe440424f84a123a60b8417482e5239e474441a8c1b298a37ac6f68e17224a515c89488691db220cc72c8f929b1722dca76920502e2362ab48cc5b115a5a0cafb8dd3089e558c5ff943f27f6415c9e88fa0a98b37045e68bd517d22fbc8cf90452aba46a44568cad116a3e8ca6295f71ba6558c9e89519287d5a3e45385e31fd95a3645388b50efe178c8c1568b915a080c12194bf21ae00fc4518ecd1eb95a2645388b5115622cc3bf85e323055a1e0c393b4a6e737bc6f48ded26e55a162b09020ad0722b46188c5b251e558ca5e90571f422ca459592b3030e4da4b0d916d18362fa4a2d8be0a5a32c54599949325a24f2ab40cb2916564f2c0c58187211957ce65a9351237e328464e8fd52be559fe5948b2b0316061c786567d914e176c4554d6d9ada441ab3dd423278a4d42b1dc80f2c76593aaeac15b2ba959e67768cb4acef32f465f87d71cb2230a823c4f711455356a0c9524aa634cf46129059197a32fc61c9423075a1f6c9e293b12a624d429f2d3fd27c943d6879891d21e94aee5168ab125763ed474094d4aceb2ac4a5e967520ae37ac6f68fa1208e503c7825675915a2ac4a5e8bff20ae2fd45fb8fa128663c14a03940ea9232fd45fb9495292159ce3419366a5a34b447da54bd979a52f445655bd97c256f2acdd59b226159c67ad8298a7571f6c9d5566f9142136429b862f2ad158ce55888a5158a4b7cb195399aac64d349cc566d97d25912b35d1f328d20bec6bc5669a3e64902b33cffb2c5159966228c472cc70ac415b88c0ac072f848439602acc33a84150565f958a0524561565d818a4f82b2dcfb5281e456c56b565991620bac92695daacaf2d2ca5d5655997a527c65f5653915a00ecada4d679af2359c9ef565195c2557ab20d6412201593e4058967100d51de7e583cf28ee203ab26d365240d592e1d19368a57728b44508ab11f6a503c95d9046ac93326c6188c3d236250544598c2520b230e4a118c9b267a4f1465e8cbf25c24d641d19647a7625032986d30d1cd558e69f19638ac8b2ffcab156439cfe51e2b20c23921f558fe3e687cb1146190c25b90b91c1e58f67619210ac774f8c7e59639ab6a22c2b1bc243049241eab15cb332c5558d69c791b72ac22c34a838b0929ee58ce8c08fb4ac634824458562f812a4a7a7dfd38b21163efa982d305116158165178a552c094f8e9f188b0ac5b3694197562b97d22d1c8458bd4ac5320344a38810abd720743bf95eb128e2032af0c6a32bc1589e29985351f4657dab12d5e5197d588eab194cd17fd58865fa9369043a087c0ac812aac3f2fb48cf8f9d179a30c45ea8fbf17d23114623916d0eae53145fa561da3623144a0a94232bcd53165f6919f1f3a2f344568c3117aa3efc5f492dd298a45b2b0dcc3126d24ec4b00cc0323565574a0a8c29237230f4b0056199f6a2c2276acfff05323d6c76a51838b46460c75456178f4e1e8c7f056158c865082b09cfb51e09584679c900e9b1b36348705097988a311c96e9096aa37546c8ec560f9f42415c8ea94c723b158365eb8be8a12f1d5c84b560b97fe558c61256098cda537ab03cad715b24c0c73e957eac0b2ac49c791b72ac253e4a2c955f161a541c5a594bb27162fb48c89199297246748d28f9d18623aec8b692dd2b162fa49818bd520b65322b01cbe922d958069e39390abeb4f1467695f4abef30c461595f6abff32c46128ca118725032807c2a1053a075480755fd968e422a973c2a11af24b9aafdc1db053157e651688a11146290c9af9178abef30f48d89059282a508c8dc93c52beb32d4af9ccc32be341449a750d7a1ae22b2af7c1db224557b62168dcb054157ae3bf904ea1af436446c90d6abd33f2c40855e7a3724f14945d28b272157961d583ad1cdd578e24b909aabc31dfcaf0883d128e413aaf0c83d2051577e91495dda05222caaedc2d71161576665e9545197d45462579150a34f309c61c944f234e3132aebc4172a1e51a4aeac1930251574ea358e6d09663b9a9d2c78d110e4e9280fc78f26dd4e962c993a4ab7f19b440e95beaba3574445953e982de4fa280cd019203d57464359266ab9f3fdc86255cd90d2218c46155cba8d6571aae4c5e31cd9571e321894b216d571645995c38cda20744358fdcaacf228c4529567096e1dbc79155c1a8d6383aadfc5610f6d56f6a0895bba3aa4762adcc663275156de3808e94ab6b22b41759100ab67179445b55b19fda3cd2ad7d4e9116d4476594911d1655460e7f69582a31b46348c18c312122477aad6d16b255e390c98755ab892a56a629a9156a5e319ec978502da05a39b29d2c6a3274940b6739902cab4f19fc38086e6ab4b) (q (ReplayFast.packedGroup 6 0xf3c1759365046d55d60868e6b02e23c6ab45d345114a1674ae588a29c6722ac45385db11514dbe4589345115659f445a88a7258a428c2d2936f29ad4fa604b93e8ac3f01c4737568d8d6a1ae47094e55acfa22d445388a10ebe136445586251caa1e3c3c88f8522621244a6b4e559156395445084f71145395645388b52cfa2284455875f0c4a1364898849126de535ab1fc5a31d5253949634dd59f72428a6c3d321227d4ebe8498b14acb72ac4b2d503f997a32fc7d183ad075640faac2c2492bdd534640e94d09dbf4904730886b1165393e74094789cc34904097939b1fb959f6453967d0bca22aa9f4d25728324fa2adbc67f2b6d47265949031165558d65948b2b2b1f061cac75689945a228455888a314864d7ca07567dacfa22a445688b5114e4b1445b8439115622c4b44803b05d658d41e795032ca659046e093e3041a08246c58dd327ea0b3c1f793f307ea472476a808111464d94a0c85e31cc21e3c754946b2b8e59bc4525635915a22c4b4482eb007622dc455967d115210e46768b15179a32b445a8ab1271e46dc8c8956115fa2c2c8cc88a7258a332c4598c9b0efe3f54b1a8883110a4fd4521935d28b2557c9bf8b0723362c748ce8e4f27c6080c10682092c522f849028fcb21f6370476f913324ae561459f8d891b0a28bc5a593af297602749c58a5517da503c6c34e4f979a2ac49c791b72322558458591992336467445682eb26ba5164aaf8b07163a228c62d88b511663f54435877f193632b46188ccb2ca6393c89b93052bb63f2c1e9916b1baa0bec5f08b3f216254749e88b4b166652ec5a3938b21162fb45ea919f29962fa4b41955d1e0a46a4b19916d096e190cb1f94951c1e485ab1ac8b511663f543bf8c9b115a22c4b4482eb007622ac67688b72cfa2c544548bcd195a2ac49c791b72322558457e8b0b2332229c9628ccb2c7616744528ac527264b7caaf9635167e2c1c8cd8b4b163a4674a5d938b1caa4f8c101962917c23f2c5f690fb233e532c9ae8dc12aba58cc8d49690acdf04349f44e61900e48946fc93e9114945763bf91832c75361e8cf91cd9e0a524cb414edfa58a22d4459877f27c658a47e588b7115210e46ea82fb07de0fc41fb8edf239a58b46c4816f1b0a361c80193af0256064c0ca88c11b92436c09b915cab0b495c6c48d852b09485e90b90209cab4e4caaf8b07163a2cfc45682eb179a435c727824317c22fb48cf94cb2aba46a4b48935d2c655a465e68f0529262d1cb485689916e59f4454968927ea3954a3694ec9cab22b445088b1116e5a249fa8bcd15624e3c8db91912ac22bf458591992cfa28b4a7c94592abe4dfc8cd919d162a2c1c58e88a7115233b465688b5199622cc64d8fd51caa080c5f088a314864d7ca078f0529262d34a5d938b17da467c59f96829cab22d44598fd5114e21ac3bf8c9b115a22ac45088b1116e5a249fa904718b622145e68ab1271e46dc8c8956115fa2c2c8cc967d145a53e4a2c955f26fe466c8ce8b15160e2c7426c862519da32b461892c5199639543ac8ecd21ae090c4518a4317c24d7ca078f0529262d34a5d938b17da467c73095692cde14ccb46961f26f95a0e5e68b472996422caae8bd523525a0ab0fd00d22e2422c5ea961f208a2fa460d955d0e2e46a4a0e8e329cc3229c7e596290d5e1ab4a6b4e33a92245b272ac8a7116621ac45084d90c4a22b47959131007e5a347e5910105ca515c7f08e550f4a406c7198e6126f95a3645388b30efe58a435786ad29ad5a2645088ab208e2f34558938f236e4644ab08afd16164664b3e94f928b2557c9bf919b233a22a445b843911624b1445a88ad11565a2458a8b07163a5a344598b3f169652ec9c588a71142189426c83cf2d162f845f6919f299655748d48c5b193a33b4665946d216e53742f185e11ba6113c7f68807101648a43c78fb92a423d1caba8ff7082e3a7c4878e4b0eb21d8c4518b3f28b2557c5838b1d179a22b465688b52b8e18ec32395d32c6659dc01f8f052926540c5a38dc12d21392e45b88b12cfa22a421c92c5116a22b4455968915624e3c8db956115fa2c2c51694f928b2557c9bf8b15160e2c745e691912332466c8ce968d1166229c450862528da332c6768c9d09b2316c2f185e11fda201c3c78fb924525484aba8f471fee2cfc5a594bb27160f3cb458be117da532caae8c1b1852467c8d48cad1e5644847258e1727963e8c599933d168e558c8458bd517d2290cb3a5691a1162f545f496909d3f228431285e10bc622a45e68ab1271e46dcab08b0b29f25164aaf937f167e2d2ca5d938b09b222b41e7968b17c246448cc919b233a2c54ab48e9f0a12574c4514e9f9142136445683cf0c4a55a45e68b3f145a53e4a2c955f160e2c745f694cb2aba306c614919f235232b445a91312242392c74f942d1c2e4f2c6eb8fa316664cf45a3956321162f54a628be91e0a59d4b1995c714895a36453964f0d5e1ab4a6b5689914222ac82388ab114e22d42d296890f1e535ab44d2c52cfa22ac45888a9179a2ac49c791b72322558457e8b0b233253e4a2c955f26fe466c8ce8b150b3a58cc7828b07163a524c5a694bb27165a24456968d116e229c4508625167e2d1c8458bd517de467c822955d235222942d285a31bf233b4665968f2c5255644878db70ec6228c456890f193a) (ReplayFast.packedGroup 6 0x541c8cd919d116222ac8fc8887116e33b49a28e55114e332c1b18373062632f46578c9b2d123c0c2ed8b3f11522c545a58f051c9a52ec5a3938b21162f545f7919f2d0547e645588a72b6622b445888ab1caa229c96291f9116647441e796972ca64f8c89488ad23f222cc1e788b12d2e0bac01d90fb1b825904b2993e31caa229c45591d11f8e50c421a92c50b3a37e445288f1114645c4b37925726ca02040b8929f202e3a54a568f5b1b7e176c6e65171979a2ac49c791b72322558457e8b0b233222ac2ce93932abe2c1ca83919b233a229c9ee8b4d29764e2c45691f911660f3cb4b803b11620bacb208be117da467c45490931626395487d94f72c663c148b8908b17aa4114aae91a917d222941f38df91b8247447e38f771996316c59f8fa1287e415cab191d52bee177c6765129900e228c45385db115222b445983cf2ca608349f182eb007643ecb208fc7286210d4962946d0bc2496416982cf21e659bc9b294e3253e3d6c732d0171d2943ce4529497096e572c8208e390dd55a5e45691f91166229c72a88ab23a222c4a188f77193a10d45e68ab1271e46dc8c8956115fa2c2c8cc92c51996228431294f928b2557c583950723364674b4b90f31cca2c5458e946d0bca178c2f08f8319da306c59f912916962f84a5d8fed2716201c5f6919f29963e74aae94b107b623c4b3788a309ee5a2485b96911dd232bc78d91491f7152c645088a51db2228a879c8a71156176c4544ed989ee571ab4bcbcd15624e3c8db91912ac22bf4585919929f25164aaf8b072a0e466c8ce88a71156228431284d9115a47e445983cf1caa47447bb8c9d116210d49628ccb0b3a168c2d288a52c660f6c1f488f107ce3c0c5f096972cde399458a88a31c9a2d34a5d938b17da467c76c8ced167e532caae91a92d2232bc97f837b21ee43cc7fb841b082e51b42f194d724b24e6c7f68fb90d064bc480d8e9529620b3ca709364a963228427b88ad1c4214d4a58819d241a512c13690d6ad2f22ac45385db11513b662f288a69ccb176c45351f99156229c96291f91cca3b644538e55115622c4b4b88ad007610d4962859d1bf2169445283db11e20f9c8c196991ace083470c82fb059e3e4c7548ffb1bc220447ad8fcb1b9a47dc92c4e19915a0824106859d114a16946fc803b05d610d4838844f1c321e1c6f0958310223d6c7e582a11af2538ca3290fb1b6a372c8f98dbf27d204a270cc5a529ad359e45588b12d2e460c45385a5258a594c7e596290bc63fea8fcd64f0d5e1ab4a6b4dcd810205c414d8f1b21c204dc6e68129032a48329f4c19311815a662ce88a511e216946fc88a7115a00ec175886b086a4b149268097012a5a64104936505a64fa40b791f91c82481497e939b0f0a20447e590fb1f26457475486671bc24ee47ad8eb305a2229c43582a11af2359c13b93b7273e3862b4cc8a72ca63f2cb14878729ad3e4e2f188a6a30722ac45385a50d5a535a732c8a70bb622aa76cc8a71156176c45456979146229c45592c52d2e2f34558938f236e4644ab08afd16164664a7c94592abe2c1ca83919b233a395445588a1114e44a421a8ed9167e2d2ca5d938b17c22fb48cf8b15163a532caae91a918b630c42ce85a5114a58cc47892df1c9a2d1c8458bd51cca229c35694d69ccb290c2ce8ac50b4a2cfc450935f145a2f3457e88a719964e3482b94bd23aa558c7328c2b234e30f4a0591b120b2508c74c8eed28da17942f194d719da3fec8c18de126b23d6c8e88f931d655a5eb2796958d5e5a4e35694d69f270d1c8a94e598f521e6cb144ed98bb6229a894c3e9114a228c2ce84f72b8d50fe5ff943f26d2415c9598fa0abef32746188c2b187a4164a1193c52362505445995f726a24bfc65090f72816106c8d395d727f64762b3ed2832cf9474618995b29ccb2bf445391d92a8e2fd45fb94950e024f2a70ad3af1665474e1758236ac4f371c4604db787ca07841ec9660a6d74dac4535559914a2b1496f95469acf359c150568f9162531617291349baf508ca058e992509426656b8ad9260605ac15782b3213150b645983cf05d600ec1018fc71e1a08dab46c8a5096e3a54b4693309c2f099cb3bc26b1cdd59f6a8790f6aa173ed4740950b2605596e7da965b15b1590e52b8a552c864aa28bed17d23b2295c52a940717ea2fdc2a69432a51f30c4afb93f5251d4dbe4598c9d1eee57da878c2fb118143de87b88b2a7cb04a49d093e4a1ef43dc47590f09cab39549b792c5116a59f445586a32bd622ccb3b888728da53b2b3bd2c5116a59f4455936f114e1a8cb3b922924b159de9f9901f0bc64d2ab18d6331e0956167fb841f1fc13c1e9609304ad173d6c74a5139879a106c1778195227138ce18f8e329cab22a445385db115538cea0c92c12411514e3c788a50ade178ca298fb8a6df228c9b79229116a1e3445b877f116638cc453967d11623954455878f0f225a2cb37843915624e3c8db91912ac22bf45858b3f193a33b49a28cad258a332c351946b210e316c78388ab114e22d49b7878f0bc63aa2783d5cb10164e4c41088172abe2c1c783830111b6092412795852c62538a783cbe10bb62c5458e946d0bc6252ca6b95211e8e574c7b68c1b1fee1b1c24686cb0d7a1b0c323863b29ee2f2c74a8e13210a58cc33f8fa327963c1a725c03b1d3f))))) (q (q (q (ReplayFast.packedGroup 6 0x22ac45a9689258a377ca2cc8ad22e242cc45893f504064c12859d171115622d485994590f221e3ca3588a2a8b322d4452859d115a00ecb4182eb116142ce45a88ab2d124b146ef88b5115622942ce88ad216645c401d964105d622c28b8c8ab22e22ac49c791b72ac253e4a2c955f161a22945e688ad115622d4b4492c522522cfc6e6877f0f1a1e443c788b3193a33b44538afd160e514ca838b4b29764e2c95d88ad116a373445588a711421e443c78f850efe22c410188a10c4a136445688b3079e553a95dcbe126ba22c45f694cb2aba4aec9fa94ff041a08246c554ff914a1e44450878f1f0a22b445387ff27ea221444184d90efe22cc1e7878d24521674a3685e30c2a535ca9294ff096a397cae78f1d1c464404a2b8e5d1f9d4aee5e68ab1271e46dc8c89561145a53e4a2c955f161a466459f94b9233a2c1ca838b4b29764e2c5f08bed233e46a44528ac32302291495d88a118b622d49628f850c4a22b41e7859d195a424466590b729ae25342f186af162a53fc7538e5f1c9a3c145a3908b17aa2fa4b3a9563185646b4a0a907f121e43ec138870104d240fcb0393cb23723e848c390571ee6475477c917d27b141fe4568cad116a332c880907f05ca09c460d903f267945c645b85e5114d5456a8a907ea7b33c2c6138f8f187e4f62aa7c8a104865454a5f4dcd914222ac6e684f711454a7661f929ca98b53144584e159c2a39326e6cdcd116644a4455954f110e4fd48b8554f915622942ce88a70bc617848375171a8da53b26e6c8ab116a5a249628dcd1bbf229445195670c86377a6e6d2c52d1222ac4588dcd27ea229c8b888ad04062294aa78ecd21ae08fc89b554f91423a3c8568e012a9d373645688b1040622d445588a50b3a5a2496290b3100e40d46e686851c6a229c40a881b1142167445a84d90c4a388443590b70c8a18e47ec906b22821ca443895f69b9b4b144558dcd114d57de3ac937c9b9b22942ce88070d5e535aa56ceed23c14d762f1935caacf229445186432acd514ea7c94592abe2c1c5618ab12302229458e8f03162a4aeca298a44aa9f21acaa7537b914637a49bd5171a8b622b26efc56d1bbd45d68ba908a9d1f3a3c4505129915622a42ed88a6ad2f22cc40e866d1fb950fe20f9552ab631a24ad85675945a228445696752a1a50fab41c8ad258a201c85993e3220151de456909f28ee594a7fac4df225555e64518ff32af23fd2ad2cb2916564034ad25099a35630f4a0a8c512cd7508caf3ccad116a22cc64d8fd52bcd4a2e8dc928aa85b5394adc8e6c9eab1d7c4108f549d3f5064aa954279e42509a7dacfb51e054a3e57e938c9eab18d4865535d9fda3952859cfcb079e522c8e8c77f11653956344954aad13229c45596892b6547e63518ea92ba61af491f5689ad1247e445888ab1caa2ac49c791b72322558457e8b0b2332229c9628ccb086a4744a3685db0bca178c2f0925922a622a458a8ced29ca4fd47fb8b3f297242cc1f48be111464d74843945918b6557c583937f163a2d2ca5d8ef5234a5a344598c9d1eee3e0cb378c1b1f3a3d547ad81df06f63a5492b8caf0df21bcc37d93cb16662d1c845943d17da300caae928f2ac62ffc5f48bd5179600ec35d86b71d3e50b47f04f559caa22ac8fc96891162474445385db115242cc96285e30bc2539492c93f52d1a22ccb3784350bca51b48a984171f0623c445183e91fee113c6e98f551bf23aa480f8fc51f8659ac8e64f55a47e36dc7e58fc51f863f1cb358345239a043c09e90791e3639bc73580351cf2481c09295d3059e064c36386c305424a0c1588e1aa85b3cfc7eb568dacce593a859ce55086a22c445591f92d1247444539259089e4fd457e88a3258a17842f194e5114a1674b27880b1f963f1c2f2946d11663e0c8518ac315624e3c8db91912ac22c2c8cc8b3f2972454c7fb92591ba633b42ed8b151152332cae58ed90c8638e43c78c5b145e53dc859968d195e4604aaf81e106024dfc6bc8a43169650b4b2d94bb1796393477a8f5527162d1c2f7908b16564262aa1d29b2a8642128e6c341068a4dbe09688d502553a4e9c9955ea5b30c0496c5287a8b2557a6dbc80b2146407c9f987bf2ba61af474a4f5595624e3c8db91912ac22c2c8cc94b91dea07841ec8301265635e4521942d2cb62f2c726938b168e422c84c8f5527a236dc943509983c20c049958d79285a42647498bcb1f6a468c5ea8f05208a3e84aae905723524dbc77b9644a56b3004ab15667903a168c2d294e52ccd47469629229062622cc40e86a32c515a2645588a72b66229c72a88ab23f25a2445991d111421d7c31284d9086a51b42f285e11f06454c7fb8fe10cc6535c7c292b4ad1322843af88a70c4a1364962881d0d4658a43c487871f0a44c424894d6a3f322c445591f9268a5a2492c88a6acbf080c9825689979a2ac49c791b72322558457e8b0b233222c445591f9110e22dc9a288ad2d120bac9ae94592abe2c1ca83919b233a00ec72a843519da251c45392c5199648a41b7837106c60dcc1898327249a596465e8caf193650e4a33936517c220347e590fb28da176c59f929f11522c5478d8b4b01022c74b2f94bb053646049c58db517da4c0c8cf8fb523995a2645388b1115647e49a29259179a2ac49c791b72322558457e8b0b233253e4a2c955f160e) (ReplayFast.packedGroup 6 0x55748d4529faaba30aaab0d55d18513a967529560a36f46dcab054bb969a52eaaafcae32abd53de21e88b510f210fc45455d78836575aa93d527115955a6ab488a0a9ab535445b543fa87e22da845c5db1155572eae588aa9e0f3c1c45854bfa97e22c29c9c5db11553b1e76388b0acbf597c4584ed99db222aab1cc6a32c7146462ed88aaac5b48a4b1655abab562282ae3d5c711554e9641e93a4ab271c2cac95529aa5222b2a9ed53d1169556eaad88a0a443488445454e9a9d222daa79d4f3116d51f6a3e88b09d5f3764757541d9bd6507280fc2ab08760c0403f81e1054537866ee8de0aa9f0c4408883c526294ff69fe81989d3b176c455566f863e59ba89cc44f2271498693088aea7734ee4459513fa27e228289dd13b116938067008e9ca9173f2ca4552f58d4a4bd2966c711259950dea1b88a29d9f41dc7674ed1a7363b428d3d1a71d59391e6c08e46a0af4f149ac528fa51e415ab41c8b1260a0854b4156379f7258dc851542d9f7250b28b8c8a72d1222d48b888ab258a553c80f88a2a8375064a1f50f5a1ea22ca80fd01f0d121a8c79a94d6a2bb3cd4ae4554f9162553c124915d268a4c128aed689115622d48b892c50d4645749f9901f0d12178c7548fb92836228c3b795d309661af4378515d8d464fcc80f85e32695506e75494e51015516673d96249f7f2d2c5a394bb1f7d3a2643886051d11393e52b8a551c9e4aa2b41c2111b1552fe1739280ac6f168c2d2942caa9f22ac450954f09ee228aaa7c8ab22e222d480f88a728f722843af8e8f0922535a8b8d689115645c4a3d954f116222b445a877f11660f3c01d95b52c6e1e3445b88a70f2248a496294bf2cde4d9473a8fb92b62228aa5fc5db115145a6a8188ad04d20f3c9cb916923e6037c092554f915a22d4a3d877f11660f3c45388ab114218943c787911f0a1364aa792c52d12178ca6b95b11145553e124954ea8f751ec45595b3114d51ee455947b0c3a22b4a5f803b116a22aca3d88b105d61864b4154bf91562284a3d84f7114551ee45688ab2d124b14a3d803b297e22c445385e30bc23fb4b148fcb2b6a0834104945927ea228c2ed88a90bc617847f688b50bca1a2479a94d72836362c4595459a8b245c4a3d9689115622c445385db115252fc58a88ad00760bac96285e30bc23fb4b148fcb21f656d4a3688b5100e457475488b3193a4bc445192c5100e37e45e68ab1271e46dc8c895612726557c586919915fa2c1ca83919b233a22c459f8b4b29764e2c5f08bed233e229c58e94cb2aba46a4b148fcb116a1a2474a870727962ccc5a3908b17aa53dc456826d041a370410488a70bca00ec6c58dd3089e0b4caeb803b0872454ca0c929f1fae405c0578d8ea9ef53dcb188fa0a97b05bc0b893649f43201c6fc88b1115a082410696291f9622d445385e519da2f843448bcd21223a542f195b70e0e09c475493cb207e4ea47d09057297a4754ab18c2b235a362c45a8689115a32b48488ccb05a6316ca0a91b9230e3dcc9698f8f214241446618cb5278a508c6288c3f184a309c60d91d90e361c64a60957727fa3892abbd36901be5882a3dc8ab28f622cca3688a70bca176c454957727ea3fe2abbd577179a2ac49c791b723225584a2c93932abe2c348cc94f92c662c24a83919b233a22ac45385db162a39345a694bb27163b345f08bed233e2bf47829689116a17946768f030bc65a14a3d8c9d116622c4562917125be32b496288071d522cfc9788b472996422caae8bd52352228c456890f079e2f8462d8689179a4244665876f1d2a4fbc25693cb1f42415ca5e91d52ac630ac8d694151bbe28b44508c27148645f26efcc3f18a2508c9e28cb5237e461c7b992d31f1e42848288cc3207e4bbe01c92eeaaef2f34558938f236e4644ab094592726557c586919929f258cc58495072336467445588a70bb622a458a8e4d169a52ec9c58ecd17c22fb48cf8afd1e0a3c0c2f085e311425a2445a85e528da4b14b4288ad28f622cc1e78c9d158a45c496f8e212aee377c5f688a70bb62c5445a85e519da178c4508c5b11622f34656909119963aa459f92f127522d1ca6593cb211655747d08bd52352415ca5e91d52ac630ac8d694151caa2284453862509b22bf451688b50d122f344568c25184e306c8be8719148a3894aa64e55987e3144a1193c5196a46fc8c38f7325a63e3c850905119863e8c29988a29bbf201c9fa94ec9ff310e4a6e568591561abc35694d7114d51eea3d88a6a80b1d8ca02547b9d9a22acb4488b5258a51eca0d85e30bc2535cad888a2a8f722ac35786ad29ad4f06087810d1cd54e369c690569d9b22acb4488b5114e22b445088b10492090c86b82e51d9a3a3c26c8625215a553c7008fcb079e22cc43593c128f65a12a8ad515114146368c691e0a6bb18b43108f8cac4b589465e5459914e516445594bf2d1222d42f0935d114552fe456803b258a52fc12482431f96435c7fc9628a8b35a24a2c88ab11624b142ce880d1bbe22d472a88a29bbf3f2c4568203297e090c01f90d71d9a229c45095971d1d516635686af1156535c45352d3a5a634549a28f0aa8ef412c6bb90daa2e322ac45a92c5114a16748b89477114a22d4b4494591bbe4f8c72a88a2a8ef22dc443878d28ee22c26efcddf216222b48b890b311620bac9fa95da9bbf)) (q (ReplayFast.packedGroup 6 0x2c5435188a7062622acb449091258a332c9fa948b0806107c60d8f9d2cb64b7c45185e30ede36dc62d8caf29f23bfcb28937f160e595c58e938b17da300c77a964517d22f54afe8b3329262ca459592b32c66182c93e565b8d464b1485196891f92228aa45d171211222cc1899393115210dca368f469f932294321954b096e1a047e48e1f2b95374e7ad8fc2a72722ac2ed88a6ac77229c8b8959111564b149fa83e9114a1674851963b0f2a1e5cae588a2ac77575c5e588b1167e2ac49c791b722e20fa45618acd2d1222acac89089114e58ec51794f92302557c586939326fe595c9c588a9162a463c8cc8ef911424fd496288a50b3a428c1ec844f11660c4c8488ccb1ba62bf45838b1d1146178cae385032162316c7dc8caf2916100c521965b29263c14afe8bd517de41148cf955d1dea51fca8c93d105fa0b8c1249134a91722cc21b831328da3d1a9c9d393114d51fe77b90872c8958ee9fa83e9114a167476c88a2a113564445592c52112599c2f188a6a1134fd496286a32c9d575eac888ab2d124244962917119964fd4558938f236e463c4588b3f2bae22acac892c527ea229c84485e32ccd422640e86a31015575e4598313079e229c57e8b0b2332575c2d185a50b3a229456283e925be2b345f096510d46421c5838b232112595c8cd91a52c76169445388b306261d7ca3f84d92916176c453548b915210dca45563b914200ec17594f92c663c0c70a95fd287a2fb4601955d2c76176c453563b91522c5478288a30bc6316c754942d0d0232bc9668e950df61be43798237279652f4a8c963b1de9575e45388b1258a4fd4aeb88b30626229c96293f50ebe51fc26c86a310161b14b2088a9086e5614a369152abaf1a8c40586bf2bae4afc45185e31d2a1784887563b97ae59b2a45d46d29ae3d1c3319584abaf2284175803b114e22cc1e793f507d2080c4528237047e228cae390b122693f1e45190b12b8d59062ed88a6ab2322ac96291712d12374c4569591114200ec45396410b4637e42ce88a507d20f6c458844f05d6228c2f18ea923c63fb434088b31d2a0c4c1e7950304d209c41368fc72ca639bcaeb82d3272e522c87b5641914e22b4ac888a1007622ac96291712d12374c9fa88b1089e0bacb2088a30bc658ec4598313079e540c7e396532c72370416988070bb622a421b94bd115a228401d83cf2c72540c18985e50bc23d1c879915d0d023a548b4826d1c7945762f088ad114200ec1e796392a06178ca6b915d2b6212cc7ad92bf1f8645a4136948a9c7b064ca87548b83264a0ab1dd64f2c761abc7fd5641915a0bac01d92c527ea0fa4b2088a51f960f3ca45880b116638f43c495cb11455646a368bcd2b222cfc558938f236e22acb449171114e22c4ab4859d158a2b3445292df2ca22c3445683e91d3a4dfcb2b938b231e466477c8be117da467c58a85a305a60b3486b8c5b09b2189484892c51996228c521876f26be178c7788ea923c63fb4b19868111662c247268e950dca0f3c57e8b1d2bfa1c046ff826d28fe594ca658bd5279628b4aae8be923ae4ad497f556985a60b3486b84d90c4a42c445692c527ea3db42f085e304863fb440583d52ca64404ab4803f1146574c3409554ab232f3445688ab2d124244962917119964fd4558938f236e463c4588b3f2b2222a458a8437114e189426c8afd1616466477c8c5b2ac616744528ac507d24b7c5668be12ca24dfc5839657163a4e2c5f6919f299655747d093e3121e52f4a8588b3193a0c4c1e7966f28fe4d9467691531cea3fdc20f8ea91146290c60d86810ede4d7c77895611d2a1b94b1991ad263a37fc7828e4d282a4f2ca8c95fd23aa2f545f492b525fe30949fd826d187e476487d8c5123ba00eca118c4d145a4f14a05918c9f432f344588b3f15624e3c8db968922e222acac888a715fa2c2cab1859d158a2b3445292df2ca24dfcb2b938b231e466477c83e917c22fb48cf8b15160e2c74a65955d07b6316c26c86251152113c45690911996374c7d093d1166657f45ea8be925a622cc1e7947f29f258cc782951923aa4ad4a3692feaa17178c8f152d38bc6478e2d191e31d51558e4559689179a22c459f8ab1271e46dc8b89591114e2bf458584d90c4a22a458a88ad21224b14665956311664b4c45393f51db2228a969c8a5158a23c41f492df2cde2b345f0965126fe2c1cb2b8b1d27162fb4a6592d3297a4d9445184f71eda3ba478d52d3916622b41e7947f179a2cfc558938f236e2bf45858ac5159a229496f965126fe595c9c5918f23323be41f48be117da467caae8b15160e2c741ed8c5b1152113c6e98fa127a251b459992ff29f257f4b198bd51e0a2fa4a8c91d525694bfe1ed88f111660c4c4548437089e374c9fa8ef522a64bfc7fb84172a1e43d4906939b25a6436a968cb1511524b44a859492a5a7060c80d5563a7ea593c35786ad29ad3e8645682e1226a36ec86b55919d3a229a77ac8b31eee327494f8ef5235a5642b18ccc3235332f49db8cbeaaff2b5cabf8ad89deb3ddc67691871ee63c2c77e9051198632d49e2942318a230fc61284351f06306aaf8ceed26b232d47bb8cc3237e57c2974c8af05e64ba29d6cd3d1a724eb291cc6a509ea48e28cdd19b1de952e6a5c8ef4a33b466c8ce4ef9a97246727b9cf731df13c067b98f00aabb) (q (ReplayFast.packedGroup 6 0x5bbea6b88aaaddb3d6c87756eba0e6357475c56e9929642dab63d6c710155b9e47a90e4adcb48a418b831329064d0ab71c81d007622b2a14d4291cd53d9641e8f64adc33c7445556df916a47dc0eb9488adbb30fc8d894152372461c7b98efd20a25b6e6618cb5278a508cb6ccfa518a15b5e7fb885b2aa544b68ab8f1f225a3cfc99f9146adab207480356d39eb61a2414d56d185163112b67c45311615b3682d95fcad973cfc8a35515a0f654529c4c8a527123ce2a2ed45d1165385645a815902ba47cc0ec8e149fe33c247f8538981d24e22b64c8a502220f8cb51569fad3e22dab63c96910115b160dc8f432bdd35f66be8d7305395b0e8c588a5158a2b34afb52cf960e4dfc59192ce9ec342c47b056c1a2d644cab5fc1c5051151563b094549cab3fb4ae94d7b860235e60f08d78a20f441c6bd8e54ac1358244594e15a5ce3f0a82dd4f923162b34b288b0920b6385445356bd98062fa4ab096452c9154f645a81df064654f2b5dccc32d7341449a756b7893220b42d656b5914a41cc87591f2ad673cfc037936cad63057401a8e609c271d841738e12ac7b228c908963d095a42e2741c74d2cc61d547415543aa863112859cbe1287a42caa15c6f928555abe6f484972aa14ebe8b993aead5b2c549c656ab979653029a7d189269e3bf478e8f009ac748a41899696a67f0bc499f4d8fa482363c6b156a99162495c1738f7ead4f1a8c41e96a0a8cb519445856a5853a45ac37256a382ba010c7dd56a18d121dbc37255f1995e57c445a50c7a18e22cab4fc4371e8d446e450875f093244ba832c8a901ea4192a16cf132859364e6c9911aad3b020475355839166207c3bf9582ad373e748d553e981d239baa32d2571efd560e459855f0fa2408282fc19f20bd3bbe3c08eeea0d718ec835526da4da22b2863c86b218d3e4e33393e69c333c448b591369f0322cc90890d12a3a3e02863c8b3105a431a907cfed241d460e2f288b6a94b10eca5250bba17a24e485d54a583c252929dec8b501ea4ef26d9cdb32305359e098813b21c55a661cf83991181460e6d390eea897058c4605149a4ae44d27dfd19d1f7d5a460c09354a96339bc786804304ad3c6e4548171027204ec78d55f7a5be5942a04d40919794f66459855f0fa2434a72ec8b108a636841968e5ca0ff031c8715675984e326c8d38c392816314ca119057a36a415a99cc8b5086a4ce2b1ec7cb0f9a58f282fc43320bd3a9e454843701ea412a9c2c8a9086e4e129edd3db2bf941861e49060a0933bfcb2890492abd3f3e21c8f46a75b22d421a93ac9cbb495c792515d95fa2c1c8ae88a69e3b4fd444388b6a5db2f848d291a117ea2fdca4a8bed0e024e2c97695cf966652ea72fcea91ba953fe7e583cf23a258a2b26d64d1cd54aee9148806a8a745044a08f88a4874e2c92150b397da42ca6e6c81d0d4658a27d3c8b50efe3e9a894c8a1092e14d489650b398623892b20c8a109fa590272ac03b05d64412b35cc9b186230f48d8966aa2fb35148be54ef92c653ba8becd431a8e4b6a6efcc032ab945c617d9132a573546484988a6a2ff45fc95c5595ab2a45c2b42c8b7062610d47a354ada8463a64a564ecda10e2f327fcc6cb102138964568bcb210e2f54601955d2c055536aa688a0aaef0844af754c197c2421cadd50a1862659f27c7c66b29d5577691495dcaa87311c15b9542a5a70b8c94155dfa9ba577c8a755dd86265772a61d1a7298546361759438aa173f4c6264f0b8d02552a813d4e5204d3dce7b98f0aa53b4f14612929c9f4313644505563a8da17948a755559fee2174aa952ff8bb622a28ebd1e724ae3f5a7d8c76f1f614d9e344876f26cd4ebea9b93af22e93c8e3218597246e51ac79151d38076474aa65c4b5290149ae79895569c27384c9358e1aa6f7379c9bd521b9e62486c2568f329c9b1884795519590e24652ab4d43d17d938f60ca94a69d633ac44524e839d06230a8b4ce6d2426156c7ee515d9e063852b13cdbf2c4d3ac691b8eb11cd943ce0b78f28a6e705c47944eb1896a18fc7584eef8cce4ea2927c8ad0416493a780cf011ddd3e9e45a8fa726e559aea0a90592cd555ce2ed88aaa9c310e4a70563b987a30e4a0a8c51189a508cb1d52d1a5a255ca6e0ce071ce151e652b947914a9443e2e385c911855906450875f09223a3a822c37906e6453a93ec91f2189524e2f088a69deb1e1cac94db79de24602921cbed2c6f300cab0510780760bac883548b94ae48ec52a55d78bc2229a844c435229d4e4eb2292b5292a47549e59518ac77502c9425689876e5a22ac8cbcb28fd59f6b3e88b2ad134fd4b44917111565644453963b2726228c2f191f9259a3aa29c9d17127262c54ac8963b210e1a8c5f088a7167e42244598f77193a575c5e588ab2d1242449628ccb27ea2ac49c791b7231e33b457e8b0b23323be48d2948b0b4a16744528ac525be2b34b28937f160e595c58e938b17da300caae88a30bc63aa4b1b8c5b0d0232bc74a86f90de64f2c59995fd17aa2fa4b22929f235a50548dc918714863dcc7788f0b2c663bf478290512a32330c8ea8cb523b24f14613929ca59b1a0496651f98d464b1485187950f2e3ad47e491f92485596e61f8c50a9175644b1d908717c2575c5e58b3f15624e3c8db918f22e24224459939315fa2c2c8cc8ef9234a) (ReplayFast.packedGroup 6 0x4a2cb22929caf7735dc6c0829caf732b5c56c85cf0baa230abdbc84528415ed617f82a52a255dde1099776af1f221c754978ea637379498d57b389b2146298dcde726355e967f997a4a72b084c9ca50f9837e43e2bd8d37d29695ebe45190b9217a3a448a54f979f2e22dabd6c0e902b25d72bd5c6a32435365678c88b6a23312b488c4e3badc63f2c71d88acadd722a407a96eb270a3a9c6bb8d94af5341dc7b557a7a2d653f29dcd3b92766433c7e591f4af4b1894bc24e519ca25bcabcfd79f11495e8e44388b69bff37fc37757a18a12141c7f2579f87d23ae271dce3b2f315e764438f14a80b22dc21b914e9cc71dbc9445535a4520ecca9a4ff589aa3fd29aed35d1f1a48747319404af375e2489b5777a7c6080cbbb57999f965b8c88050c3914614e43b590c2a1a7433c49e90d2af2f158c2d6537b8c864deabcacafd275d49ce93988a2a25b00fc8965793837e435a746c8750c8e20ec74654b5916621aca8e94b52041549e45788ad038a2474a9397919ad6451abc7cfed2e855e3629a849722595e2e1809610af1336946aa8e6aaf0f54347274d83879e360a846d50d211a4f2a8fec59d107e201a6c1cd8323fa3ce401c92409e8b1d7c7a25421a8422292bc2c4d3227d5e0e2698e709e5b107c7964dbd9b7a51a2bc0c16511815dfe2d29238a01303a48045175915a0bcc01d91f0aa6f107c21c84149c575cc47155577837a55da9cac30127293fd6299873f1fe94126a078afd1e0a53e4824915d114e54dc8ba911d27963a04981577d8bc2229abbdc301226d5de624890cca95f06dca575777abd622b2bbad423281657c674c95f0aee71bec13488ac9b83525c6e0508f95b22b5c5948b2b223a182c84753a3a74622ca7bec8af083e3df284dc95321355dc6bb786e89ba71bb47998dd2aedf383c85c8e091ce15a76b4e88a8a5934b2445a576daa125912bb5d6872a315da65ea976797d25cfeb22973f17ed5d9657e8f032ec753e4b195687a23a5a1ab5dccb523765aea8b1ccb522c53e867f5949f29bd54168b59504abdf506473581bb2bdd3cb621a8f2ca0f741ec7d09514aec3535c45553dd907a211445a88a503be3cf27cbc4351f2d446e450925f0c62136449b911aad0f424c9e588a91cf654347374fbf960e464c8cc8ebb259e3efc5948b2b27965a1c9ee575f91661dfc9f355b98f1e56e2baec8a520e6236c7b1575b8bb622aa86ec8b708a245326bacd751afe4372bacc8a507ce03d46ad57578b2622aaa29d45311695d5641e8fed10195d4ea3685e51e4d3ef67de8e7b1d5537466cd8dc91ba223026cacd9501d639baa13cf13284d446637c8f32a14f39ac8539118aea34584735574f8c2a187485f52bd8df24af2ba6cdf9258a2514b51574b88a65b5a90ac8b30ac6207c90a5749916e107c189969ea1c33a4427190e0a7d722d421b831327d547467e596c710260f0c8e8574789523b9a963d347258d4e46b8e9368adb7309461f91b1282a46e4b6d9390ae8b35d486f57438f1a20f440353ef84064fbab2ec8ad0dca1bc477382612cb95d063c6883d26915cfeb2293930e022fd2b9ed645184a5b72b9dd40b27af3e94626522b8b2248aaa4ad1b1282a46e460d88af267a461cb228f73292a3bf47e993d69deb1ab477a527d916e49f4801573991660c4c87bc8b31cde3fac87b57378876538a79dc8a5096e211c79d5735899e44fab79c8ad2de6447ab99c4f711455cc678f913f2e5f00fc45654e9916e114ca74572d81be05649b7531582224c52a2bd45724aa4402b95cded1bd651e4451521f9166229c4358561203638bc90f51f9a3f222aa752cea515ae46dc9c78ab111ee2b6276bc8ad007e3b5a7e4cfc91155384e1758e12a0b722cc9d08fdd10d6229a710ce2111414ebe9d788a6a2d345a445951759dd645d2715ce2b114139567548e549dd73bac82d56cd9dd65b32b57cde72d5d3f3e7e788b69e473c8c45155bf90d656fa726ce4d114156c66ec95b0a9033764a4056a3ad462292a15d42b115952961f494a4ae53179445555dd86425772a65c59b299541861029060a9ff0f24a7f4e3d85ee38f29b9d373116d43ce87988b6a113422445b57278bca22aab92c5db11555c8e2ed88aaab731c2cadc5387864e05bc9c356e9add222aa85dd0bb11454a5e10a92969fcf4cfc7f34eab9d563112824d049250d5c8645682e5240143c68789660ae3f351c6a19302ae3b35346a49302ae3717944555719916a358c83e57178c3a383ab8acbcd0d7e2f2ab89c58d205d3b3e76790fca2973ba4320904a9c9b14dc7265245906e49126d1cda31b4a452ab88c81d20695306a8c94c09e7b4b1441e88b508763cf2ac4c83d2b113afe79c9512adab1e14b6a4d579b4a355c75f570faa3e22d2b82c8ad00725c12ac8d59111595c3692c88aaae1751b4a7b8857229d5c26a6b88aaae0f535c455570584be488ab81ce7f1f79365683996eb1b293a163a1876b1d095c062f288aaa1db22d487688f321d15bfe18b9262a2c722cc64d9162adfb37b4b7c50f7838643dab7dd255228d3aae62392dd1d55458e6509162adf3228c7f98e7109be42f2800c8a30962140c800565d807e43528b1c8b5195a3f548b153e1a7c2597405f8feaadef41dc37656f5915e0b9c0379146ade724b486454818d563aa4a4055b1907a56c2b78c3c92791)))) (q (q (ReplayFast.packedGroup 6 0x2c328c7cea5231d46de8db8b0aad8b46dc5864f03a36e463aa07d40f1e053c16a078f049dff503c58454f9a9f23bfa8c5d4f923153bc67788efeaf2b22c445682032f9644d26d6cdad11515baeb7588a49dd73bacbca512fa25e22826aecd5d116d34fe69f96c4a347468c4584de39bc64b1aaf7cf432bdd609ea6b88aaa75f3bac9d74f2f8cfe3cba9d4c78f27515686ad088ae9ffb3ff445a50bda17a228aa15d42b11593c6678c88b6a0bf0fb482f5799903a5e627a2cf4511594f0e43393c2ab131dfcac44fb39f66228ac1acee91d224302991d32311415846b0888b69d1b221474655b98d5256e2ad8cddb2b6152066ee94809ddf1c2c77754cb8d4a532abfccde72ff160f6c1e98352e5260ac5e6982730525b0c943946d0bc617849a38f1d108a3e7c9148d949f3f47a47cf5827a9f22cfc8c591b7304e52e4b2b97bf15fa2c2ac14ca431de160f6c1e88b114863bc48c588a3012a025cc1a8f1d2e5222dcc158bcd30524a1c97a97e929ae51b473c92572cde22ccc1f88b730765782c1fc8b5249a4222c14ca431de2462c8db8b3f30522c34a5c965715fa4b3ac1ec5db115160ee7f48f18b07339d47dc58379c1e3702c1ac8a329f25ca445b982b179a60d4b6192870c86188c2c590b721623d34458845323d160d6a7c918b236e2c3459f98292972595c57e92cea82f5394a0b58338bc61784a7256338b3a3b62846ce93158a3a9484694f92c655d8e5628ea51d2660a459f94b92cae5d8c84657e7a3325f9ac18d65729715f9ebf394b8b05f2114814582bb05646dca7c918a9d5f1abc75757b7af6e2292c16cef1231542365868b092a0d526e443878520e93abe2598eaeb0572cfcc158ef8a62b0c8498a4ee581ea3b92bdfc8a91626424cbdf571fa23a5c7ca4d908cb057463c8cc8afd161560a68c78b0d2331609e58988a9231e465c8cc909315fe2c2ac12d5b11fda20f47dc8806ad6b22d473b80f1021a0c9c7f697f52d693cee4528597114a190c79d5823ac8a4ad49b4971d251d60868f5958d23bd4ae68b992b8ad575aac4564d7597c22fa49cc5759a7c22294454819f01ea5d646ba8feab03f0db48ff53a98d5a4ea2b56c8b1040653127f8c8b3115a22bc0e28ff0a5734ae4b56581da2ea22bac0dc5e11cd946368c688b0b0335b3c98358178a4a148c372547d916251f492591e6b02b547c456581381ba4dba853d1dd289d3ac645288471d6148d691a90a6b02339e49014d8d9166351406f90f51c8e3632988d2290f1a3652a28d45111495236a469310a2bb2b14752918f1d262c348cc94f92c662c24a83965723364694aae8c0317da50f48ae95fcab4321acad0580f98623ab282ec8b310d64172bf8d7f1116d3ff621a8ffcb01b54649c69787a9325e1a9ebcc1d115e47749eb5273914612c432192729bff37fc372512f915a125c700912eb017176c454580995ae2b64b8f95d90ba63b0e96f88a49c6332f465f87e52812228c85d90bf1c623b0c461853f26ad4e669cc96449fbf5b3c7ef5807910a220c80c514d916e114c8a65805864a0c74af34d3d9a8234e469e88b71fd25f128eac78729ae229a95ad645256a54248ea53e9a1c64fa2c01c8b503ba5222c00c77f205d479e10b91e724ae01bc7eb542b8ebe50aa743c7cb1d0d5ffe42d927caffb326c65093591e3a55927f7c2c1057651a299cc20b08a60efaba3c48b2e8d5096a129338a6474c8c7f757fba9ee21cc8a757f99bde5272bfbcc450e9a311abfad2c507c2593abf9d5e111695b9eb738eb8afe30c84a0257ef9d2e5852b5dd3c52d75458e65691b922c55fb64599521115d3c2e72a8fed1e15433686688acafd7050c0998ac515ae5f4abf4c8a5158642acbe957e7a59e595a85ec5390eda42f2bf2c34d06a256d2b0ad61511495f8e458933f2501584680189211e8d35769018f269ab335646ae8128ab0f561c78257adaf5a5842804d0091151584621c9610afc35eb445257df8b3a20fc4095129914222cc3af866d243a44a493b8e70a2cf22dc1929166ae075c0c7554dad914a22d483e94711b5a5baa8d1c2e728c9467e8cf91a32a122fb2770cee11145539ea7397deabf757ec7355451908e5142befd16b2fa94606a7c9180af3f03d4bcf57dd9c721b92bedc44f08a223027acc5e31fda3d6280ac59720294c0698088aca52b1a8c94a5545aa8a434a980cf312bc64c02b00d38b234a2fb47ce9600afb322cc33487cf21a54b4696895fca13750ac37c849721355f5e784914723e602bc09457d59162479c8404da79b4e36c415057d3959a5942be8c8b126ca0baca3250d3a1a622cabe7d2291efe0eec4229628af9b32f47ea833511653c662298f18a44f2024b639226a9070764a4157399a9635346a388b3083e5ce2be5c24121a9417e228905eaf930a8414d916b24654176459878120b94b4e17792d2a84312dc3b988491ea544267508f39032603148844d8fa20a4e5c6c757c7914e5f1c45588a3012e1794a104f598ede3d64ae45421914a190c45a843b062222dcbe28453042e077c9e69553068616748768eb3258a3a5ca1057c7812e54f445588a7116a0c442f297c5916e114c9018f18a75b22d41f493acaf8722cc2b08e2f0c0a17fc9be90d0af830af488857bf96422cdabdec7dd0fc6230a71dc81d1c754e4e5f090872cd95db6bb69392a53b) (q (ReplayFast.packedGroup 6 0x433e7fb88b3116a229407a8ccb27c658a499790cf24ee3f749cd96211dbe05748f9949f29053b7e64d88b5114a03d4562803b195e416c8398edf0452373c1e5819d015e02945e68fab27a2581275dcc311a8e3534ac59655299a3aec959961aa907520c8775475a8ea36ac87753b5914a3ae47dd819f1c173fbc8f9508d9156229cc1e8afd2eae399445a843726ca52f410492570416332c1018be1211a229c2f288aaa11b33b4a6e914f116648a484f9035114a2b14749908d103a2c1c5e68b3f2eca595c9c594f11c16176c4534e0b967e22cc40e8bcd25be22d407a8afd114e2ac458a88a3148636dcb0995fd17aa2fa4aae973f253e020445988a7116a10dc6578eb7229622bc60d96e90a06316cb248ef529ad3e7eb43960e9c5f3b4c87d575791565d5c2f288a6aeaf229c175820924ae082c45582031cca22d421b94bd229e48a4a6e88b320ea44cc8b593e32eae40bc42288a5103e400c7fb936527ce48547fb88b30ac6434431192c51cea38bc45a80f5086e4bec6f38de5276e43bc7ad86150c3a228c256976f0dd938be2f088a31c5e12cc736866722c222ba717c61d0c2a5c5c85f8e711d2238bc7cf910ca05f53748a788b3245240ba732c8ab05d6082c9f18e65114a080cc2888b30efe48949a2820924ae44cc8b5859d107a228c25b86432e2e382a732c20b30a222cc3bf883d26ca52f4104925725f639d49f18e65268a114422782cf100e518c40888ab1d523f2cb718df9114e458421c80811fae22bc79f886b1dea0a747ff984127424e7c9f28f172036437c8f693b526f1399610494bd24ae4d947eb82eb27c652f4101820b04124d9492b9851116620f473288ab2f1e229ca7f877f2c5200ec97d8e751e7e01bc6b488af10d66134a5e8203114e0bac9f1820b04124d9492b9851116620f4455978f1ad239d403788af25625674435803b0efe4bec21c88a321be47b48998e9526f2405c8b58e810f9e19ac7978e6f23e64ee483b984ab09b252c80d939b0ac21e748fa8193032a61347ad867f0d061a2475494d729c2593c8b5861d0c2a228c2599770b09b229c2f288b31b9a4f8cc26956321be400c6e494350852109c8e091c31dc658b40c78ea71a9a228c0cf8ed31d2a40c487d50839fee216c8015453914e3bd4a6b503184da40946e8584b814a438aacec67f26f25672958c83d0efe58a440d8de925621a0cc258dfea5633aa4b279133110a10e4958903121bd612e8b59132af1f176c4534e65aeae6002c28c8ab30a24d94106984f0406082c41e8e750412495c9f182eb1cca4d941058e750412495ca5e82eb1bb63774bc7984b059e53b2c25c20b0b4a080c41e93e330961afca298f5b0d125382c25d84b2d8d39967dc96290d7e399441e93e322d60b3c37786831b16221c72f4e65abca56e4c258e5eabcb4f8ca708f5b1d2a228ac25d3452265614601d83cf040620f49b294bd0412495c97d93e305d66144c2590fb2bca10e404088a71cca48a43c6931122a60b3c841829d1eb6514c80b908b1b193996af283cf00760bacc2590fb0406082c41e9365297a082492b92fb1cea4f8c73283cf0406082c41e93e322d60b3ca7688872e824d8440394630d0622946fc86ef2e5a405a732d4e122663d6c78e880728c648946fc88a52e5a399445154539d2a228aaf2c3cf00760bacc2590fb30a244e49b28203107a52f4104925725f639d49f195e5040656c445155e59f72228c34483cf1d2a4d9c80b827104da409445280df01d243d4af28feb1b320e9cc269453241a436ac25c3cf26ca082c41e94bd0412495c73a93e30382086cc25878f1d524c4478e880b1cea1e3c754878d0f2248a40e0803b079e4bec21c80811fae3f3c453834f27d2572c45153e9914a47cc45195d3211651ac2d596e923ea04ac8a580a51e364fa2c25d2fb1cea4f8cc259853a4aa20f44039463244a3aa46fc88a50d0647cc8a2936f10b20d3c19d8fceb0a300ec1e79365309e080c105883d297a082492b92fb1cea4f8c175877f2c52207c3d3879f3096201c9128ea91bf22294341972d228a6134c2882cf1dea228c0408e951ffe405c73790fb06aa47aac28c85929b9613e45781c5083e5bd2c26d4f7086e4502c25d345110e53b27ded40b1f7a3132c24c8a314864d7c8bb5359a5be5942af9ceed2be64d62c23c3011a8e075475f58458602080cb474d879b0e2282c21d2df2c2545268a488b0af1705740ac978ab08347cc15782b328d14c0e5f09303298e4a3cadd583b915e21ac8935377886a4ddac1fd46d20c9410e7c2862b20855efea0a8d6ca9735b149bf53db989a4f6a7cfcf3f20354a1e455859b2b8d35b664d91dd18a6513c6b6519fab7659d26b6d42327b74f14a0597fc9dcb3b9445a571d979a22b4b1b956126d22fa4b8e950d17aa58649ed4d719ae235b2778cef12ca2557ca438db6a4c360b4566955f2fd22ac46db54efa9de22bac1ed83d24c2462cb625261b07a2cfc57e97e69d873bfcb0c8ab121563b0aa77c66d10d653bc93057e7a3265f9ac18cf032d8a46649bf9830a6bb4d7445057adaf5a22929d1d3a31159442688488a0a09b60b48265561980a558294fcc05253d5576602955ca3b3300c94f517ba2f64762a1ed43d233d5b0ea1e8beea7174e2c8cf5829a7162fbaa5dcb35297557f659a95fc9d4b3a9458552c79d4a) (ReplayFast.packedGroup 6 0x39d4b74922d0a06454c7fd8ff7116649e4b31c5db29ae5a740ce8e3f1c6e598c89351a1a7c652f410593650412495c73288ab2eae4d14228844f059e399c45a80f5114e10dc97d82eb1d6e468493c83cf2dee02048ac9627297a4d9410492572dee3f5c79f8e651d6e468445a84371cce3f14455820b2eae4d141e793e3244a229c16792fb0b2600ec6fc8e152e5a4b6c73780a51ace080c80b8d5f1bc657926b3d0e31ace04ac45a8ff7068a4f94989969c9acf1794b4f5627900e4b1483e8feb27c200dc2f285db22a65a741a28343033a589c6b390fb23de47aa6f1d2c51f755bde4559757268a46841e78eb71cca22d421b8e6701ea49e49b2984f27c652f4104925708a2113c45188a725f639d4175876f2dee22d477a8ea92fea41f41a385e52d3d5bdeb7b85930b4a168c7548f130d02451401d8df91bc64954aea972d2a065a24b3e90eb2ced5bde455820b2eae4d1410191a11d6e399445a84371cce03d493c93e3244a52f49b2820924ae114422788a725f60bac4039035258a5234875907d1eb63fac1c693e1006e17948a9834323e65bdc6af826b1b8d5bdea8190e30d7e5bda6e3d20d2dcd468675b94bd0406082c9b2820924ae39944559757268a114422782cf1cce228c45a80f5114e10dc73a82eb116600ec8d088af1b8e229c2f288aa9b8f454c6e38ef51d5202048a596e90a06535a6e3c8af27c622cc92988b525f6538404081d922b2371ca1a84290856109c8e091cb1dc63b4c74188b5010245646e388b320ea4bec21b8e15114e21ac73a93e31d5237e433393751bf23f2c3f6881d2baa579487d90252c4d4dd699790d31cc241f49db934103264dd4b5e90de9d075fd4b27903520fa210c7e5881b103a43ec6df8dc31d060b22b5ec60b031d4686a5e93650412495c8b04eb79156080c1059757268a52f49b2820d0412495c73282cf18b6399c45182eb081233b404088b5062622cc83a93e3244a2bf47498b072eca2cfc5628ea5259e595c96f8ab101ea229c21b92fb1cea332c5f08eb7229622bc8d088a7116a0c4c45988af10d6306c57e8ac51d4a3a4c967965725be00ec55880f5307a10dc6578be1148636dc75d943d2ad23e74b5e85db1d4e437c0a3813b026a4dbc9d08d911da25a5c07291c7238a3b3c6a38d5f1c5d46868d08313116639d41b797f529c23bd475451a1948636dc75d956927c6489445a8a43183660f46578ccb23423e74b5e88af116600ec45a80f52f7e3ffc6d48db31dea43ec7549710af7f306cc1e91a11f3a22cc83a92df1562326c5628b3f199647cc7dd8df9206a5ba440e84f7179a28bc5ea8be92ac25efc6a296551fa259149cc908d298d5efe60d88af19365334954964525723094add8c3f23625efa846d72b25713f4660d88af195e4cf2b5ecc1b115e22cc9f182292a6a08745e68ea917ea2f5477a96bc9ccf229cbab82cf04164d144558e65116a4d94a5e820924ae080c9f188a5108a48942ce964f101622ccc2788a3114a16744228e750c86571cb0a94971f9254e491685031c3e538472d96852e9239b40408fd71eb63fdc71f8e3722b23cfc98791272b0a1dcc7338fd0adcf5b9c4525757aeae2ac49c7803b1156399445a8437195e4d94a5e820924ae4bec1058ccb04062f849f182eb114e2bf4c1e91b7211a221c4428883128e401467694dd229e316c89988b3193648a48b590cf273e306c98c8c310102228c5218ef1259e2c1cb688209041622ac8469319148630c49cf8c1b219e0bac92b913322d6399445a8437297a221ca6e8c9b18b633b4453983d15fa5d5c5588ccb040637ac6f28ded1fa64f2cb8b963b0bb62c52b68d4c7235246947ce96d1305e5f3c95784b7261e2f347e5881528663d6c72190fb05362cfc6d896572c865a1c7df94f1210a45b4a1b8be9145e2f54a0794c8ada322cc8d48afd1de22c1c9c791b7259e326c45a8437195e332c4528ac501ea4b7c6db8b3f1f6a595c75d95692c6e45b461e8be923622f54a0a8bcd251640a4b0493c5258a4edca1190ef2da2314275dcafd1d76229ab8bc8a30c8612dcb8b563ba71e46dc77892cf160e2c74ae78be1114a2b1496f8db7167e584ca649519287a55a45eb8f9d17d235d48d59561184a58ea98cd0cf2122082c1018e65116a10dca5e88ab211a221ca6e88b31dea4e7c60d82eb0412495c899916b1936316c67690052eae2ac49c78afd236e229cc1e8caf26ca4bec73a8ccb17c24f8c4518a4326323bc407a92df259e2c1c59f965701023f5c8a58f3f2bae40ec27184df0e5a1cd43998b15298e46a4987936d163a46945628bcd1f3a36dca7896132c6e57f48d68bd5282a2fa494e503b9146229c85f84b329ad575eaeb946aa73f082492b94bd22c24d9275dd4c92bfa424c58a9612a19f082492b94bd26ca458445753199146229432184b72e2e4c62846c8ab211a1794453508d95fa5d5c558938f236e082c455908d0b3a3a4c96788a5167e595c5838df926ca39d475488a7307a3c0c01d8e65116a10dc65794bd0412495c97d8ccb04062f849f182eb19da5374801914f1166326c7fb92291146290c8b080811fae22bc60d8f3f18b644cc3338ef522d60bec18190cf1f961fb440e95d5179a4e2ca788f9d1d7647cc9cf93e527424dbc09490df2036450c6c881950c163744bfc903b2d3239bca1983db2549))) (q (ReplayFast.packedGroup 6 0x5b6aa81d6131bc54c4e77a95c8a3c73c4c8f153e5907a593a8fdd5e5195960e62f1942cb0a71aa4b634ee5916a10ec7725851acde22b4c2896532412614cc1c91fab0a706ec0e0966f24ae48248fd92031cea4bec7f698529c43594c71055e581ea0fa4b73566d97c259b2abbc31d2aed458ea11940b278a458a6f1cc1d1d76378a81ec77f107a37bc6f692150cfe218481e4de397aa405cbb396daa4a322b401d82eb29da49441e794bd2201483e41e920e9eab220c7aa5017ad86405a6b3cafd24fe359abd9c75f2f6554de489924b2a6d4f1e8dc93c69abf2bf4b094d679d765c7ca6456db915e3074b6d52db907220644054e69907a4fca6fdcdfd1bf65ecab5bc5632d6d44f636f8bf717c2490a922c8b5248a204489e8f89104239a2a2ec31f28b938563209476ac4f37ec78f4dd3915e071420f91129ff31acc7fc5147915e071420f9146ade35bc44564e17a4520ecc7e59034ac573c14a8c8bcd115a56ec9c89546ad9f5b3c89b56f78c863b82821cddb1bba410a99dd2611586229452188a1145a4d7c8bb933a9d6b2284516935f2099545e59585ed114d3c6eadd950d223a53327cfcc45188e4b746da87570ea23e7aa8dd6872a3556be22995ae9f7b3ef465053c7a78e5ae2bf5cb1d1d755d1665791d91fa230f47d29744ac4730f4ba2d1ad18a259eea0a94232d7557c60e282369f37476c6298c4d1f363b74af850a7993a22cc85391dd2816314c650967aaecb2cfc45292df1d265864bb28eba9f8b22d41898fc49aff35fcba257358c4a5cd287ac53b01922282833c15d0086438ac14cbd530515ece31297b29b3b107caa9510391661e048a1531f8bca22aa775c8a70bca22aa7f8c8ad116622bc20f82e51fe15e96bd288a0b0472f344568b1515624b7c94798231dd643a65eb8ef6a62f22c410582eb262d429e85393d6a1df22d4877891f21d14c5e458845328c95ffe7fb97fea3cb19948f25347a68e4c5ac1bc8a3096e60dc770533bac322b6456b88a31486456c99d56b3997a1f9465f533987924ce29fccc31234d35e621a8d78a99b53349fc4e37915a082c8ba531d9bbe5424aae57e9a9f25fa4558504bb08a22c2b31cdb72c2549865619260a54f32bcb6e8fd0a02f58dcab09509aa122fa2a43cf052a314dae45388af09b22174248936aa887228427b9442aabf10e414e4dd7a3ba314ca278dd6a677586499d8efea8c73fb4a31572f89365cbaa7cd4f92ca2557ca439180a2b322ac2ce95c6a3430b4c6ae4e6784060824a5e93e305d64d9492b8e7525f6399445a843711565d5c9a288a71cce03d445191a1245245643b79017254e4f8ca5e820304164d94104925725f6399445a843711565d5c73380f5268a114422782cf167e316c45191a122b21dbc80b922915fa229c66582eb309e49e4b3186232eb65ca458a8ced22a65d245218ff7082e412cc1691b718363fdc2f088b51eee1dbc914983d086e2f849fd91a51f3a4c747fb85e11fd60d049f08343006e09ac88890fb0e824bd4a6b8f131c6e5acc98f9102a63b3f0c83e8f5b258a5fd491f954b0dde37fc79a8c9d158a5c547898acd26b24b3c5839657163a53c4b1b8fd12c8a2fa45ea94c916564f2c2f7931ca097543c906904b270a35a46e88d9d030602f4833901b006e089c111939b0ac643d2b31d3e3297a080c10593650412495c97d8e65116a10dc45597571cce03d49a28451089e316c45191a122b21dbc80b88a7307a39d46658be105d600ecb3188f52c464fec8d297eb1fd64f8413590e30bb63c6abf5d3fb15fa2ac49c791b7079e00ec45a8f77245203d459f843717c23f0c83e8f5b258a5fac0a181412fea48fc79a8e95259e2c1c64e95171d6a5c5413696572eca306c67694f12dee3e74b1b907f1fa25434b155623acc62bf4558938f236e46849148e65116a10dc73380f524f24f8ca5e820304164d94104925725f622acbab934508a2113c59f8c5b114645643b79017114e60f473a8ccb17c24f44b1183cf0076113c2289283032647d42f2834522a5588e7e1907d1eb64b14bf581432fea48fc74a92cf160e5c54b2b9765271653c4a648c9d079e00ec45a8f7724522f847e195171eb6306c79a8e951f3a3ad4b8a8ced22a62f54a878be9032655848fa8fd101be588a953c8b30f121e1c7fd97f5211651acae984b321d641f4b74803f2f5e3ba48a5850b270a35a46cc92a7220543d67f590f4ac5758acb225663879e00ec8d092291cca22d421b8e6701ea49e48ac93e3297a080c9b2975708a2113c4518e752baa598c1e78e672e5a4d94a5e820924ae4bec70b83cf1cce5cb401d93e3297a080c9b2820924ae4bec73288b5086e22acbab80f5268a228c8d091590ede405c91488a705d65bdc8f9907f26de41dc2f29153239a0d3c83e8dd321f61afc91f5663a506543c7e1907d2d3e3d6c9628f351d695bde45a90eb071e0704962923f1f8643ec7ad86bf1d29405e9148e750b26169475487fb1d6a3fec71f8e391d2a1b9401d8df922a622cc83b984f24f2105c1e795d52e5a5f6c80b907f21d60704b44507fa3e641fc7375159a34248a4a5e93650412495c73288ab2eae114422782cf1cce228c45a80f5114e10dc73a916101023f5c8ac8f3f2dee169475a8ffb22a622cc7fb92792cc55bdea5e88b501ea10dc040914b2452229c2278451268a) (q (ReplayFast.packedGroup 6 0x57fa8a0c8b50d1220f48a08e271d91564e96f9618a28b22d480888af0dbe45143bf95931c5d45162f288a928da53b44594d61b05a3bc49ac8ab1159a207c2b18ac520ba12c4c134d8d94863bc4a7d8f2bb05a52e496f8d5eac0352e4c1896572c0140462f1919120214e466e39390a023404427b88a2a023404458a88a918b622c45e688ad195a22d479b862520ee20f47d2946d1e563c74229844f08a23db46658b3f1bee16bc2c985a31d5217947dc8ac52ec62ac47498fed0d0633b4b1492df29fe044c9c796c526fe595c9c58d8d1faa494c40d8d610c4a3cdc4588f6d022622b445a94ff08a658a43418e790b5e114422788a9087241dc72c87a70f461e7ca90966f067e45148a091eb0e62228ca948e95225a0b4c16793651fae020479f90df1ffe563a6b0cc9b1146290c4978db72eca2f54b61931d1ac2228c45a883d1d1a4994b1e914110e21cdc9c44d61986254a48d58be1282a2fa48dc96b9198632d49e2942318a230f494f976715fa584a6c6cf6d0b5e5d8c5e68b3f15624e3c74996c526fe595c9c5811319da22d43418e79158a37dca36883d18b632b483b88a3148624bc6db976517aa5b0c98e8d8d095a5d8c5e68b3f15624e3c74996c526fe595c9c58ac5148636dc4548b1525be5d945ea96c3263a228c459966f28da548464e8f6d022633b473c84531996113c62d88ad195a22d49328fa31ac222b417282032b2a412a6b0cbe117d2358475b93652bf25d9c94f96dd2c220b4c7eb806d298d358645988ad05ca35848ba91f109b25e04b9787171eb936365e68bd5115222ccb3788ad038a327459f8ab1271e3a4cb62937f2cae114c6658451089e10e4172952917c23a545f4912d05a60b3c9b28fd70102437caaf8279054a36346c191c11b3640ca8e0cc1d2382405ca66973c9e5722a4a368439116a22c458a88ad05ca316c5e6907728b63e2c5f088a3148612dcc168ac5159a4d6479588a3095a24bc45a88a908723e2c41e8f370d1251b42f285e129ba3fb44598e8d24ca48448a0913b0e6221c439b923121863eccaa485370ac24df469f4f2b9e065b149bf9199233a3cac20f88a90bca53ca795cf2b167e595c2f29259271653c4676900315fa10745838b1d25be59ac10583bd076a44dc7dd82fb06065982808c5e5116d563eac7901aa25b22b40e2841f05ca4804896901121ae39ac29994331a9201b4a885529915a080c1809528acd722cc45a883d162a332cb14881f156236dc75d961317aa4c745f49767253e59aa795c5e11fd958466128c27183a56ec385951925e24f2ab30d4a928d210bc8015389a6423ecaacac8ad083e07141e792012e0a59bca9090d71cd6549c12e8d6b1e2656549c48288aa5310e4a9497ad2f1606747dd824f07ba59827eccfd9264536d636e86e31b69374e6e988aea46348c4ae7d4d70966228a849cd5f2126573a69fc8b329ee1eec84190d09a83350418e8d3e9abf58646af4f37a8da176c2f288a92f7e3cdc45888b70642114c7934f37af7e176c2f288b71152184430a946d116a3cdc458845329da562445956ff8426114cb7f4f37916a5efc2f288b70bb622a430985e128da16cc31288ad1e6e136421c96111fee22c42298f1929da34f4914832b1166228c323863b0a3e12b425994d70d06199ca0e93171e56455c3ac87631f1a4ecc76b849f107a473c8928f889c5f1784b3b88a29e6f176cbdf85e5116e22a4a3684392c2222c478c88ad08a6082c08890771dd222bc17285b3226e0bec18194a9076a3cda9c8d3912db5458e61888b511663f5457e8c9b183a3aecb098bd5202e5d9c61e980f20b2458a83ccb1d2e3d5efe2f288b70bb622a430986110c2a178c2f0946d0b663ba483b97bf01ea228c28f907929ca38bc45784d90ebe5ecc6f894d726ea5b9c33188b3258a5a144038e3f2b0941e630a85e5116e51b42ed97bf1146147c45480f51dd241e4b4e86130c22178c2f085b320ee22b489884b31166535cba48e79115e22c4b3783cf27824d947b193d31c414f967f693e4af7f22d430886150bc617847f6883d100e3ee425988a29c5f03d4ba488b322633fb4bfa96e6ad9722bc36482e5038a5b2c8985371812a57ba948d29126e1382e45782e51c15471645781c505ca451c8e082031ff21b2479f8f0d23a644c28e3c6cb1d1d375641e8dd4af3b1a8cbce4ed1ac8a4a7a6c8c7d121a55bee8698ff72df55af692b94be9d3f22dc20f8e9ea6eb20747fd8808a27b1b6489e4e8395fa4b3a9efc20924154f6eb228c51184a508c61c93da9ba722b417281c52382374ca2f93df21ad36d65fb966c9ac322b417288b31ba6451c8e081c5079e3fc4b9090d71ac2101c20294191b6a35a46c68e6e9da7164ca4d91ca9dc74da4a8d51cba7c652f481754bb993633b458a8bcd2c6e30f46289423278a5ff4a058afd1ace31345ea8c39272230926afcb15163a357ca5d512d915a0b940e2841f22ea44b48f851c1838a107c7845435915e0bcc0379146ae3f5324b8f8eba9acf2c546b388a8a7232f349c84dc797aa405a971c5e12b91518e41e9462a7234e44bb392e32c254e465e688ad17d25d9cb2293912c2559de25995c8af031c2c9d45703988a311cb8182c7057e5e02705c8af038a107c6e98f091c155faeb0c97eaac4f58647da5503963a540a6fecdfd2c4d59f680b8ef7256a) (ReplayFast.packedGroup 6 0x4f14bfe940b234e313461c8c251836516c20e84192b79418e84494dd1f2e49f4914935591663fdcaf587b92c11596619397572cb14046303855d20353cb645888af2b6651b42ed94731e5a22a445995e118b656cc21b85e5115e2bf48c98faf193622cca36927d08321074ba98327064a0da49149473199633b42ed8b15208a178c2f080f5183a41dc4568bcd25be228c521935f305a46dc8cc883d1fda12dca7f9629158a5b9c59f881f033e067477c8ab11d2650446db92cf1abe5facb09938b1b8e2f547ce9011033a067c101935520c65984873920ca0232f84bb38c25187e5b648d89423236a4f14bfe940b27ae56ec9478a2d24ae5d5c94955b3ab6613dc45155b3ab66176c45455b3ab6640448e288b0a02340442f288b6a02356cc80895510ebe37ec26c88b51e6e51b4458843926224dac45184b30bca535c92c94dd1a7a400c73c8663077622ccae88ff72346537cad08deb0a6638447d9536b8c4a51b43af8e8f11464874ae88fdf26d653b2ad9d011210e55443af8dfb195a22d479b86251996578441e86a311663274ad9946d2a523c749098e6915624b7cb8e938f11623db459f91911bee16bc2f285e329ae3ee4a168ac51d265d8c6768e790d0658a461896c526fe228c62d965726be44b4b348be11d2a469435e97152f6653c42998ddf1f46290c6db97eb17aa2fa4b228e2ea25b4e3cb62937f2cae2c546658a2d1d1e5e948c08ff92fd6290c5e5943d17aa4a3cb61931d2b223bdc7175529a02222d4a3695e111661794a764e2fa53e30f48d890592cf5471622995feacd310e418092972cde495ca718e6b03aa3f5c97d80af015659a2909c5931ed95546aa885e5116d3646b518ebeaf4b32f465f97a51f455546aa884f7114538ce2ed88a8aaa355448c888a8aaa322bc80888b50872554471988b31b2222c422988a3096624bca3685e50bc64964a6b90831a7a484c1958665283a20f4bd583bb2d524d32bc1cfb51d7536464588439115e554471988b30222228c1f19077096e3eec6c8978a9c675544457946d1fbd55468089087183a22bc65688b51e6e189466595e1107a1a8c64e955117c238cc78e8f6d167e46446fb85af0b2617942f194d7158a2ac4749976319da3ee434192df271e5b149bf91a52c52228c74a96571f3a12b437997150d7a1ae4a7897832c6e37ac7d18c5b2dba3094b228be917aa4604bf54e33915e22d480895e11166107ca3685e529e5554645a90112bc2327445986251e6e51b4351883d199610e44578c1d195a41dcaa88f1d11623db459f91911bee16bc2c985e50bc62c544518fb9158a2ac4749976319da3e0c9af84ad27e258a496f971d1c664e3cb62937f238a28b4b2b8bcb23024e2cbf58f9d17aa371c62d8a43251e51fc61296dd197a32fcbd29402aaa322bc45a90112bc222cc20f946d0bca53cabd2c7d90fb65e92719c31d063e495c8b08e32a72b4e5445857838c4a5e0caa84ec988725e2c7dd5495a8da53ca8e2c8af083e5b2cb9691c4b0a34ad46124e27959a4d628a2c79d0f425bca6c8c8b5202220743bf946d2bc217947ca97d91e6e228c25994d70cca3644aa456cb8d965b2a9a6cded2f495c7608996e8abff179445b5011a022178caff50118bca22daaffce9d2bfe13dc45155ff8c4a3cdcaff88b10bc23fb445a883d162a22a459f845319963c7480888af09b2306c62d8bcd115a32b483b8f6d0bca37dc2d785931d5233b47dc8ac515623a4cbb192df022653fc9c794b92cae4e2c7ce971d2022306c45886251e6e3db42d785932ec62f3459f8ab1271e3a4ca5c965727163e7408992df158a17946768df728da17842298ccb08a2113c4578c5b115a32b445a9077269a080c8a288a9087222b4789978124aa5a2483d8fbb04b609648f9946900fe389a8a2cc31114612b48a2935f2022306c45886251e6e3db42d78f1d0b265d8c5e68b3f15624e3c74994b92cae4e2c7ce811325be2b142f28ced1bee2c5445485e108a6332c4578c5b195a22d483b9851145a4604bf58bd51b8e30f48d88a43251e3bdc95a8c2520b230e4a118e992be6502c626944f188a311cac587512d0e2bf48bd51459166326c7ea886b0cce50747e991ab282a46e4b5c8cc3196a4f14a118c51187a45146e3571d97c253c4b8e8f1d2ec62f3459f8ab1271e3a4ca5c965727163e7496f8ac5162a22a42298ccb195a22d483b8f131dea5e044598c9d24aa6144b448dfd1f7646040ae97eb207e2f546e38be9267a57e4b9f571d98625c746188be115624e3ca5c965725be2c544548ccb183622bc5e688ad195a22d4c288a2d23025fac5ea8dc7187a46c44518a432bf24d7cbb38c2520b230e4a118e992be6502c6269303289d5c764598c9b1faa21ac333941d148636dcbf5971d17aa30f45f49494a607311462392dd2b161d5c9814e278312437a8a2d1812fd72c54bf555ffa3222c544549011183622bc62d88b1179a22b465688b528da57fc454946d202222bc45a85e5228a178445195b1262653b445955ff986210e498888a314864d7cc168f03096612dc2568ac5159a4d64b6294b9233246742f28ced29da400c4598c9b1fee3f5459f965729ae4e2c73c86671f3a4b7ca0e93e71fa62ac48d58db7282a58648dc8b1d1d76371c61e8c5128464f14af38cb51996330c69e934f262e3b6c5168cc13046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32b459f8c5b179a33b48bc8ced11424974457916122e222b48c9892f05e600ec41e91452ff6332c5f08a2f23164b7c25b8ac5159a5944b628cad167e316c3bf8fd5183a60f45e6956f1f4e15a4a3c94ed14862bf464d9177259e2c1c7da96571d764bb45ea8dc71f3a2fa4b6d8de32c8a45cc5fb8ab10db2164cc005179962a52e4b2b9179183a2284c1e938b1f3a33b466592df23162b34b28883d167e1dfc7ea93e3041a58a4a92881f19362ac48c09140a2f3290c8bc86ad29ad450657e96192a0545e645088ad115e0bcc01d91f119363074c1e8bcd27163e746658be125be28bc8c58acd2ca220f43bf8fd529fe4a24b1490d51b5e1c0440f9643156245e48bb8eff15fa3ed46f157fb91621dfc456803b05e6493c1058e372de249540dc8e5d2b9e5fecb6b916522824e6c06d8fdd20821fdc9445145916222b436f944704065f2ea7f97caa3270bcc9dd9752a2e3176c4545161915e22d4450925d115a0bcc8b084372ac64eee4588325064e573a8b0c5db115136d61f0906386424ce28f3c6df0dc6204292ed25d116a479caf054d59162535404a94be9c67564c58e5525915e549420f94d5067a5bd28f3d1e71c66497483b88b11142418c6da831724b136d645088b110d622d4863925924520cac1968fe924ae3f5cb4b83bb07664e6caed80ad015247d28f3c5db115138ce4588e33114222bc92c832b065a479cb54525da4ba22c2bcbc6230b265e5a92ed25d1b6a228c2f096769b6b176c45484371c4a41dc6da83211b9a16d42f288a1115210dc4578e251b9a4b148b04db5886e558a999d333243138969148785229d49b6268870f26d959de77a9676a4bb10d492e83132ac549762f2925c9abf5ef490c533982224ce2831c2192411497621a90830d4620748c58f03114241dc67690891f2e459c93e9229064e49346659629258a16d45628acd0bb622a458a8a4326b252e4b62919922c222bc92e906315624b7c8c08d5f167e5fac8cd943d24da0bacae7526d98363e7465788af2c1219b42da8ac519361a8c618881d145e22845e58bd51b8e5b0c61e91b118b649b47128cbd1b6a4eec9a08c252552375c94796aaa2c303d4844924d24fa459c8b082e72dce4f040cf8fbb22e252a2936d2772fc64cac936933727453d568c89354aa2f41dc96285b52dcd4d569aa84f711454d56ad988a911621894a3685e10bc64d54a72951709b23d548c9922906420c4c459886b103a37346b1960910721b7442191451146596489487e11b0d464e2f28d94aa2f4d5484385e30bc253942f28ced1e6e22a4a3695b3086e2c544588f2d195e22bc60e8faf28e6453c93e88b31936332c9148325064e2bf47fb881d1b9a4b7c59f88450dc21b743718ac517c2228c521931b096660b4a6b8acd265a1994b2893e71fba5bcca5c8b0730622ac4a8b82e52cae2c748d28db729923e74b0995692a3258dc5eb8d7518b6573cb6d934d26ad4d562f28ced0bc256cc4548b1511623cb465788ad179a4d548c98c1b18b6412491483210626332c4598c9b10d62cfc96f88a314864d7c25684b3096e60b4a6b9313158a199c6188acd27ce5964b288ab1145a60c46c6928f2d9a4e2c5eb8ef7256a371c7ce8c25187a30e48d89059282a542a824c5e5115251b46ca550ba8464f14942928b28164b84a8551938bc24d545e688ad0bca33b4454946d2b6610dc58a88b11e5a32bc7d79473229e0b9493e88b31936332c9148325064e2bf47fb82772326311459f92df1146290c9af84ad096612dcc1694d726262b148db866718b6573c618932b23324f9c5168be11df22ac46c69049271a4e2ca788bd51dee35d498e929f235630f4a0a8c5128464f14942928b281632f465f93f90fce4eecb439546a6ab2f3445685e30bc21794454946d2b6610dc4588f2d195e41dc4578c1d1f5e51cc8a782e524fa22cc64d8325064e2bf420e84191fda2cfc9aa95cf145a462c956819f033a50444518a4326be12b425b8eb5158a4d648bb92df29722c1c6af97eb17aa371cb3e8cbd2bb20d8c0ae8fbaacfb30745e68afd232622a445688af05ca573c516918b236e466477c938b1f3a45dc62d8ccb19da2c54b3e96db0b26608cb228ab125664152956d5b328da179483b92ad1d713b261f48ec89d7349f420e88a9086e453c07a94771d723ea41f3836306de59848f98267057643e29aad5b3115222c44579473086e17947d788b31e6e51b48a785e10bc63fb459f927d0832107457e8327064a326c45682e5183a2f3458a8f2d195e4d540cf819d027e04c44518a43158a2b5c9af84ad125e60b4566935929722c1cc18965727163e74ae78a2d22ee044cb3e8cbd20464d5c1b3926521e14d56ad988a9086e1794a36914f064a5a749e0567d98b62bf46658ced2a062f8462d8afd199622bc60e8ced0dc65af48178a2d156241249c68bd52cf9573ebab9464a85750ac3318f849e5b3cb4ad995cf0d46464421a88a928da4c442f28f2929ba4d5493e55cf916256cc21a8f2d20ee22b45e6946d0bb617942f0925929ba3e5c93e904511522c54676922906ee228c52188b31936332c7fb935f096612b425b9313305a573c5628c5b18624b7cb738667033e0674a0e975f167e35847e98ab130625b149bf8db71abe5fac9c58bd52d864c748d594152cb228b4c11928f1dee4a7c61e8c512846) (ReplayFast.packedGroup 6 0x57849c65501984a2b144508afd0076179445b908b2cde3994517883d079e4b7c5588be119da332ca8095b72bc2421c853918516522cacbfc96870c163cc46f49556ab6f0f3c450972d18624164a118c2515fa00ec17592df15622f845e69653244656dcb43960f234e476c853940b06aa3bb4c1091e0a71b502c64e8eed19424d42abac5e519da22dc6658113021e201cb27878f193a51aca9896e9195a3ba407a94312ae95f5e457803b05e65f5a727c5e5116e422c21c88b50626393ca368f829c9f228c7278ab1271e290c77896c5167e179484588b515fa5f9c58388b71d06595c18984391f8a4b7c6768ccb186222bc60d938d18362ac45218ef10bca422c45a88b115fa2c1c4518e4f23222c5458e938f2d8a2cfcbf388b71d06595ca188439062603d493c8f77079e59bc96f8be119da332c61882eb227200ec7338c5b2b9e45249fa845105f658cc9e88ac5299236dca1e956f2c263e7461e9519235e4e6461290591fa230e4bba8c9d189a3114b3292f7032639829c6ca2d29f65e0ca1e956f1f3a30f48d78c5b271a4fd4ba9538da3222c549af8b3f17c230c4b198ac5271a4e64612905918725dd4a278c4d188a311c96e90dd8eae1d44a6396872309393e45a88b12862179445b908b08720c4c07a92791f8a0f3cb3788a105d644e473392571c9e107c0e28f8321ba4e740b8920322124f0487f961f2d7d393e2f288b7211659bc45888b528622284733913905d62ac49c78a431de25b1459f8afd2fce2c1c7419657114610e418980f524f23ddc6578be119da332c61888af1836316cae7914908a20bec9e885db162a2c74a64943d2ade3e7461e91af1c9e508c74c91b92d72330c65a93c5193a38340c9950f28da5a7a9a8d35127ea5592984c8ad2bc2327445986a3167e332c61892ed26a22b1465091812816584c98491a6aa6330c461e91af282a306ca9888aea21f443ca1d52ed9cd21674912878f2b9535c610495b4a3eb21145624e4f945e22846188c5120b23114623958b0ea2393c9cc508ba11622a2706c8a100760bac45b88b5086a3f141e794311c1a47d49e083531ae25a12b15cbe12c56421c8c24fa78a8e59549e3d097278d55be5f095692ced3b2e03f82ab1d95364618083e903c23642ba8d2972aee59bc9019750ab6b00ec1e781bb2b6945e618081d5295e538a9a9d0b126a55ec645985330a6a14e429b92112f615fee29984d31c554bbe97788ac9fe352f47f856a5ada65a927d6d3e30d4645d2b38cf330dd645acb3852eb867e4baa99cc081229536ee73391349cc30d248fa5249a8d24922b5dccad2d7554fea9f8e60a7332f5c5f493989cbb3b348c255e981d20564b9695e921f944f695c96aa9fc72ac496f8a4330195a5eb378e64a01347d49cd90092d2e3f8a6a5cdef1a9a590a6c7d6452e894ba64578fbb276a4ba2706d43111420bac01d83cf1c1a495c6c757f996565fe45944d4d9a9a352ca664ed39bca379ca484def9bda37bca4857579a863514a6655e9a58a57a2a79c8b126c60254bea526d915e3c849365677ac6e3b346e3566ba2c2179445b4da18bca22da84ccc9b18623e9484c4fef9fde4ba29c8cbcd183a2bf49c854ab9796564477b929ea4bb22bca3494a923e601c41629114b01f33b4457980f28163bb492e94aaad1758e437d968a9c7b1064906525da66a5ff2727d5192c863c12a4cd50d2932393c8bb5309aa325aaaa04ccbd197e50249ab87e52611583e5628a2f23025564b0994072e56583a8b0d46d22c147568ea93e69df722c41758efaaee728bc45096452e7e2fd45fb96132ee61c04be8d64322ed3bee0b8816f297a4eec77d97d09e0f4eb4783514595fa55628b0c5e522c2228c8a285db115212cca76925d0ac6207c82e94d6a4bb49745e6918b114222b48b088a3148612dc5628acd26b2176ca5c88b111522cfcb2b965f17c253c42f294ed1936365467691451c7a32b4c1e938b162a12cc96f877f1faa316c55891812c325fac58e8bd5263a2fa46d08e771a7a4c4c6658c3122da2fdc36c8afd2cd5368664d88a9116232b441e877f1faa0bac62d8e652b9e0cac6d08ccb2f3258a436c8bf722da30c42f096769c7b22b42f296599162596484451459142176c45488b524ba22b4458965924b13a1e41b88151d0d464e97d91f2a2e3290c9475797903e5e5a9c8cb151ace2f549c8580d945e4604450961330195d4692b9750a2c3228492e88ad25be45844578c1d307a2f348c588b118b645c459f919318623e944518439210620f425b8ac5159a5944b6291451c7a332ca7997571da659bc5588c9b23022bf4b0c92cf1f6a595c75d938b1b8e3e7461e91ad18a25054a1195e70bca33b2a79c8a124ba22bc8b0919322e210e445890831c7a22b4451945b096e451496f8ac5107a0bcc5218be118622cfc62d877f007660f45e691f1226e0c0c2f28c9b199628bc8c58acd2ca25b144578fa5183a228467694f315fa107420c92cf2cae4e2ca788f9d23565054af3942318a230f489e96371b8e58a49ff881f29162ac4b664e3d916222b401d82f302220f24927820b1c6e5bc471e92551cba44dc6dd975f2672105418195d507ae3eb28a2c8af11420bcc9dd9752a327228c2f288a124ba22bc8b09171115a464c458892f05e600ec41e91452ff62f8496f918b096e2b1456696510966)) (q (ReplayFast.packedGroup 6 0x4dfcb2b94f12c6e30f48d79415158a2c5496f8b07163a53245ea8be92c8a309485396ab2a32290cb31526b96522cacbfc860b24d53a6e2f288b7211622d41898e9b27ea5d4a74dcc3118362f8472788ad210e2cfc5e58ab1271e3c0c2f2908b116a2bf48db91991df246947ce88b7114648ecb198e931d06595ca789637187a46bc5629191162a3ddc21c8fc5115e1d7c96f8ced1996290c6db8c5b2c265d945ea9767184a3f4482c8c39193a5dd43368e9b289e1bccbb596aaa477179445b908b087248ec9fa946d29b945560b99154a477393c456923b2bc2327460d8be1210e2cfc5e58ab1271e3c0ca7c96c523323be48d28f9d115e1a8c96f908b0bca33b445b8c3111464bb456291812c32541cb2b94f12c6e30f48d78afd2eca176c5ea8b1517d259146129059187246d462d88ad2bc232746659423278a4d449848ca12ff25434b23523b8bca22dc84588b5062648ec9fa9752a477179445b908b116222844518c3118362f8472788ad210e2cfc5e58ab1271e3c0c51794f92d8a466477c91a51f3a22d4741965729e258dc61e91af15fa10e418980f524f23f1445792df19da332c62d9725162a290c91d8bd517d25914612905918725dd4626944f188a311cb5587512c865a1ca4357e5ac864ae291dcab1145e53e458388b7114244e421c978328da3bcca76915314ae295422884172475393e84585e5116e10e472793f528da5372727ce4f0d5a1abca6b4e4f9c9e20f445897e51146071417283cf2d1639cc1068033240208dc37d8e950d06535ab45cb3f15624e3c8c8968b2116393c45897e5114658cc74994b92cae5d8c96f8ac52c7228b48c097eb287a2f84ab4935f0bca22dc7d28b152cde33b46658c312c9a32b48e985e5211622dcb37964d195a28b456284f726be07147d28625107a0f3c96f8ab117c233b46658c3109b25fec45b8439297a08249b28d8b05a65d240408fd72b6609e4b5257fbaff638ac29a8fa318b6290c9478bd727322fa498e929f235630f462894231d3257cc8dc940b2d72469c6618cb5278a3274af08bcd28be5a0457e9558a3a730747ce956f235630f46288a43251e4e647568edd1d3257cc62d940aac9b071445b83132e9205c4b265639ad16422c727883d11625f9445181c50bca22dc1e7966f1cca00ecb1c965323a65dfc37d8e950d06535abf2d7e50d5a1abca6b57e5ad1622bc60d9191162a18942f288b71162393c41e83cf15624e3c96f8b3f21162f846768ccb186239a4451935f09ee58cc5628e932ec652e4b2b8a431b6e5faca1e956f1f3a30f48d797e5145a4a3c9cc8c2520b230e462d957528463a6498188b7079e59bc21c94bd041208349b28d8b05a602047eb844f059e3ffc6be94e323e650bc03c90531eea3e440cd8ed501ea5a741bd819d21fa3b3c9fe8d58a6074c0c6568afd269200cc83d8c9d214e4f149a88ca1281631346228c4725ba562c86e534991621794676908b167e2ac47279191162a5a2c451935f2c662b14749976314864e3ca5c965718364b7c6db97eb2ade50f47ce97e5145a2f849479399116e316c9818cad286220f4b3793491862306c59f8ab1271e4644b4588a32c663a4ca5c96572ec64b7c5628e4f1162290c6db97eb287a3e74ab78c3d235e2f84845935f162a5f94516928f273241642f288b719da316ca118e99107a39a4aba8c2509ee22bc26c8625079e59bc21c8ccb01ea0c4ca188d5d1cd6480c228844f1cea0204b4e9685229606747fb84172dd250442d28fb92c525c54add91a723b6429ca058e5906a63bb48f0901b23d6477c8f6958ca69339ac74a8e750d061efc9a4507b916e0c4caf0946d24b25a14228844f082e0d4c1a8812b20f636f48805303986230f48d7905928463a6460d8c25187222bc66595312be63274a0595e1189a513c5e69302afcb393c45885e5116e20f4845966f05d63994bf28e731a7648248a4907722d61b9434194d6afcb179445b908b08720f3c72788b12d1659bc732803b2fca32748c888a318b62c5496f8ab12c662b1459f8e932ec6290c6db8afd2c26306c9c794b92cae5faca1e8f9d2ade20f45f08ced1996178cada86831d52535c40392390f7e2f346568bd52ece54c2adac5e5116e422cb378e4f11625a2c8c888a31cca51b421c83cf00765f9464e8c5b162a4b7c5589633158a2cfc7499763148636dc57e961305d6306c9c794b92cae5faca1e8f9d2ade20f45f08ced19963a54ada8e69107a2cfc8458be1022655d4b6397152ed156d6ada88b729da114401d913905d659bca18968524ae4524735841705f63f5ca3480af248156d665695b32a621b949cc916b2a3245245948b2b2ff256d43058f30afcb5784bf29653067a51b48a9568b8bca22dc4588e4f107a0f3c845966f11420bac732968b2a0207147d6917523a61bec4518e951eb61a0c81b8f3322d6452418e93dea06f20f483b84b32412397c73a9419206e39aab45c03b05d622dc1e7843927ea5374ae788a302e20c740dd95b51c965a2c81b5501aa021ab435794d6aa03176c58a88b10bca22dc727908b2cde22847328a431146316c60d8b3f15624e3ca7c96c515fa4b3cb2b803b307a0bac41e83cf25be2f846768ccb186239a49768ac523026034bb28bd7273255a4a1e956f263a309461e8c39235e4164a118e992aea5404ac58daf189a) (q (ReplayFast.packedGroup 6 0x5dfcad096af25da22cc43593cb1ca658243c39760a5db546457e9612a47730c461e91af195e22d464d94152c924f1cb224f9b94863e6c4578fa51862307445090a7116648ecaf088ad307a2f3459f8ab125be28bc2f288a31c9e595c9c58f9d2356326c9768ac523025d94ab78c3d18a246d46768ccb18b62ac45629181115e3e9460e8c9b167e2f846188afd2eca2f54ab78be9187a3144a1193c52ffa502c7569645273237bc6a697e49f37290c7cd5173907a044cb2786ad0d5e535a7cdd0a7116648ec45088a325da2b147cd8c1b1f4a30c4af088ad307a2f3459f8ab125be393cb2b938b17c253c48c085e521165d945ea931d23562fa457e8c5b19da332c8b994072e56531cb22929f187a59d4b0785db162945ce5f08be915fa2b1445995e1179a22b451792df1562422c2f28ced199630c48b99767253e30f4b3a960f0bb62c52976d2ed22b217842808fec9f37290c4508ccb0bca33b459f8ab125be429c51788b3247657844568bcd1146393cb2b8c5b15fa53e48c09619307a4e2c7ce8c9b17c230c4bc18bd52ade2fa461e91af282a3e6c52b8a55280e5cac0648547298e425c9ed4f9b993650545f08c3122e64ae4bb38c2520b259d461c94232b764f145fa97fd1f3e503299ecc9b17c230c45ea956f17d230f499e91af2c8a50549e35631864e390291dcab1271e3c0c51794f92d8a46648538c9b11664b7c59f8be10bca33b46658c31195e228c7279657233648ec7d29631115a2f2c84386a3271653c46ef91ab15fa530c56291812eca2f545f49645253e30f462891b51f36429c4599631115a1a8ca618ac50bca48ec57e908715624b7c4518e4f271e3c0ca7c96c523322cfcb2b919b17964e2c5f094f11bbe33b46658c5b1f4a30c48d58caf14863e9a7cdcc1d1d5a309476e8c39278a3e6c65a96ab237e5ae46618cbd197e4b843f3947914864ae27d3ca2f29f24604b0c8c9b282a22b48438bcb11422f84618978317aa2fa4b22929f187a59d47d3913cac6348ec7d28ab125be429c45985e51146393c9c78f0329f25b148cc8b3f2cae466c64d8ced19962bf45218c5b2c62179491d8a431146429c45992df17c233b493586a32e72530c562573997c22ac496f90a70bca422c4518e4f271e3c0ca7c96c523322cfcb2b919b19da48ec521926b210e469462d8afd160e332c8c097832ad2377cb9c8d8f17d22f5cc0685db16295ce691d8fa5186217946768be125be429c45188b5148649ac8438ab1116628bc727938f1e0653e4b629199167e595c8cd91a515fa2c1c8c097832ad2377c8d58c5b1936332c95c8bd727322fa494f9745187a32f465f92e12cea1f9c1d096872c56176c58a5631ac622b142ce884522b2593c28186ad29ad58c660e8a2f29f22c1c6578be118624604bc1943d2ade3e7461e91ab18a25054a119775278a3ab465a9399237e4ae4b5c94072e5658c2a61c59d108a593a935cc5b156228bca7c8afd1f4a22cc727938f1e065b148cc8b3f2cae466c6578ccb18622f349c594f124d6167442291592c9e14042f08feca4d72b148c0976517aa2fa498e91ab1b1e4ae48cf4d8f993622cc61894072e5646a4a638d8ea33f326ca0a8bd517d230c49cc929f187a4f1c8cf4f9baade30f47cd523ba14e22cc4518b3f247649ac562859d108a4564b2785030d5a535a935cab129f24b7c8c0961915fa5e0a91dca43214e22cc4578c1b15624b7c51785e51142228c727938f1e0653e4b629199167e595c8cd8caf116a326c5f08ced199630c4a1e956f1f3a30f48d78c5b2c9250549cc93c72c8a2fa45ea8bcd0d4620747d38afd24764ae2af9c113021e4f0440591f727b93e9e64d88b314ae2954a0380c91f4d4f1e64d88b32eae3b4caec93c6ac1f2b145f0980d2b7635345f095bb2c1e37bcb434d4b945e22849cc96451a964a3a727d38f29f25b14b92937e9d375fac5218db6a14f179445b908b0872429c9fa946d29b9429e8538e9b1f4a393c456908717962ac49c78b3f17c230c4af988a3232258cc74997632d8a4dfc8d2965729e2377c8d58bcb17c22ac49c78e932d8a4dfcb2b94f1158a2c5445695e1193a3e9496f85e519da22dc6658c3115fa290c6db97eb2c262f54bb38be9253e30f462891b524d63ab476e93c526a2328462d940aa4d722b4af08c9d107a189435185e519da22dc6658c3109b21d7c62d96af284649ac9e2951926a25aaca6155f38bca3a6c84588b528da5d22853c5e5116e422c21c90a727ea51b4a6e50a79c9e22b485395e1193a2ac49c78a2f29f25b1474d8fa50d46421c5e592df167e422c5f085e519da332c61888a325da2b148ae918123565864a83965729e22bf4bb28bd517d2591494f8c3d18a246d4af98fa518622f84456908722ba46acaf08c9d236a2b1445b8ced19965d24b9c8a4322aa5aac8d38edd278a4d446508c5b281557ce6568a4318b630c4a1193c52be632d4a0591bf234e5ae4b558cc3257232f465f94072e564eaa8aaca2f11424b7c55892b9301a4aa48aa8b14a14f3a6c2f2908b116a51b4ba4523b958a3dee2ce8f7a9d37179445b908b08723a6c9fa946d29b93a6e72788ad1d36578441e88af24761d7c26c86250bca306c3519087167e2f846768ccb11464644b5796332ec6316c8d28f9d24d62bf464e8c31115a421c60d8bcb17c22ac49c78e932d8a) (ReplayFast.packedGroup 6 0x4a2c9cc8cbd2ed632fa955c4f7116622b440e86a30c4a1364435875f2556487498098070ac2406ab23cc3928460e8cb239284aed70e843f3976aac7732bc45a85e5116e57e462d894727ea429c64d88b315624e3c59f908b08722f846768ccb1862464458a963b1f36179484595f9116e4fd445a9191162a3d5465788b118b6251c4418885214e326c4598ab1271e3c0c59f843917c233b46658c31223e22b45e590870d4620743af866d2de6426c37b86f32796465c77c91a514863bc4a5c96571ebe50dca3686db2bbd3d7e7af90852d6658048598c1b28da3a6c1738f27158a4934be7563b915e30747d28efb15fa290c4568bcb1de2421cb009831197a32fc1d087e72d0e58ec8fac84528da577a88fc8b5116e4fd4a3696589f3732bc45a95f918b6179445b93f5214e326c4598ab1271e4b7c59f908b17c233b46658c31114228bca7c96c511463e6c2f2908b2bf222dc9fa88a315624e3c51794f918b6251c8538c9b11664b7c59f84391996447c2f2908b116a228445b946d2cb1447e45685db162a52e4b2b8a43223e51b474d91f52bbd447e456908717c24e3c78194f92d8a46645e58ef9234a53c46ef8caf116a33b461890b317aa32f465f92e117d21f9c1d083a32c8a5a1ca3c93b1253e3bcc8d58c3d282a4164a1192852816469cb55951915fa584a7cdc8af183a3e9457e8a43259e2c1cbf396571df622b45e59087271653c47ce9637235630f4a0a8c5128464f14c07928b2c8a32f465f92e117d21f9c5ea94791de65e0a77dc8b71df65962ac5d40b2b163132afcd5f9115e3e946188c1d1f36228cb199763214e22cc88f95e1179a2cfc558938f23223a4ca5c965727163e748d58be129e22b1458a8c9b25be17946768ccb18b650545218db72fd6546c5ea9423278a5ff4a058ead2ece2bf4b0955f9a14e22cc88f95e1179a3e6c558938f25be2cfc2f28be119da332c451963323224d7c5628e932ec652e462d9657271653c4afc90a71166447caf08bcd17c22cfc558938f1f36228cb198e93232252e4b2b94f12ec64e2c62d8ac51faa326c96f85e519da332c618933d214e22cc88f95e1179a2f8459f8ab1271e3e6c45196331d264644a5c965729e25d8c9c58b15158a4b7c6188e9b14862f546db8be9263a2bf4aea9613235e5d9c94f8c3cabab447c7cd90a71166228c62d8c9b282a2f84af08bcd0bca2cfcb198ac523223a4c74d8bd517d22ac44588a431b6e4e3ca5c965729e22c5426c862525be33b46658c3115fa584cbb3929f187a4164b3a9423278a5ff4a05958b189a30e46128c1b2baa1ab435794d6abab22ccaf088ad00760bac5e6877f107a422c5f085e529fe593c2d281132baa37a473d8ed32b765464a869687037e076487d957b1d7d575601d95d5116621ac45b843927f622cc435975702ba56ec9d095191e2e4f2a9fdd6812a3256ec5fa8bf727f64ffc6f7916f203651b4a6b949d2cb2199c8818451089e5f6c3e98ea108323d2299eccad148636dcbf58bd5263a4cf460d8fa52a3646acb3d55f9a3025fac5ea931d17d228b458a8ac525be30c452195f9251e5d9c94f8c3d235e59d4add8def1da64f2c57e9558aa374b7c57e8f9f962a2f8461897eb2c262f54bb38be9253e30f482c558b979a22b45f08c45188e562c7cf875117ea546a88fd11f115e3e946188c1d167e3e6c4519633158a3a4c8c88e9b2ec62ac49c794b92cae50f47ce91ab148636dc58a90a7193622cc62d88af1f4a30c460e956f187a31448da8caf116a179496f8be119da332cbba94231d5a4f149cc8cb5237e5ae46618cbd197e1f9c1d096872a322bf4b09511f9562447c51694f9214e3e6c96f8b3f0bca2f846768ccb114658cc8c8935f1c9e2b14bb18b152cae3a6c521943d2ad24a3c5eb931d18b630c45eb8be927324a7c61e91af193641648da84f709b232bc31288b3233e4f1c5e697450ebe5abc92d9356a23f429c4598f9b09b21894558938f167e2f842f288a32c6646445628e932ec652e4b2b911f167e2ac49c78f9b0bca422c45196331d264644a5c9657162a5d8c56290a711664b7c5f08ced1996290c6db8c5b2fd650f4ab496491f4a2bf4b0992ed179a1a8cbbf8fc102265a3a7e0cbe1167e2ac49c78f9b0bca422c45888a32c663a4c8c894b92cae4b7c56288b5148636dcbf595692ec650f46658ced214e316c58a96491f4a2bf4b0992ed179a421c6ef875f09b21894b5788b30cda5dfc40e86a3007621ac64d8c311f821d7c26c86252d5e22cc336881d007621ac65e8cbf204657641cf815d20b60f4c11496b10f0e535a7e0d745273254647e0968102ba416c1e583d304525ac43c394d6a23f22b45e590870d4620743af866d2d5e4e2ca788ddf223e1bcc9e58c5b17c22f2c74d8bd517d22ac49c794b92cae53c44569087162a33b4665923b183630c47d291ab115a421c96f8ab119da332cb22929f187a59d4b558a432a3236dc57e9612a4774e3ca5c965729e24b7cb1b923b17d22f54a4797ea9d374b7c5588e9aad1f178c9ba56b182ba03d499796b120e6028c90682fb2d1d416e459905b0bc63fea976ccaf18622f5498e91ab233e326c4598c312a325d9c5948b2b2ff2543488e860b26d246a4ba2564997c2179445188b309b232bc45a862525be33b46658c1b2ade3e74b24923b27322fa45ea8bcd0ebe)))) (q (q (ReplayFast.packedGroup 6 0x179445b95f91f8a42f445184f71ec942f62f288b72bf24fd47e284d9214e164c3118b3f211610e445a80f51162316c228844f11465d6c757946d2c6613dc58a9761158a3db43568a431dd23cdc323914b0c764b6cc1693851d222b3485e93592b9a60c4a5c965727a2573480692912b494f469e8908b116a03d465790a70b26188c59f85e5116e10e46768ccb18623ddc18992792e925a1457e9011183658ec5839665193a2c749d853d191661e1c83a4f65a7ea164c3118f6d1e6e17842f18fed28c64b2c7dc53b1a992588ab32d66503024ec27e2c5e5116e57e49fa90a70b26188c8458fc51166207ca51907524521dfc3c388b50bb6228ca36946b2b96178c7b68fed1dd25fd4b4e95f31b593f162f288b72bf24fd48538fc51162228c2f085e328c63fb43c78f650b5639527e2ca2f23162284c1e85e5116e57e49fa90a70b262cfc845843919da332c61888b5195e3f1407a8f77062649e44588c5b08a2113c1758afd236e5d6c58a88a328da17842f195212d0a3fb460d84172c76290ca458c9d209a4d647418b072cae2c749e890b12b5a03d44508439253659949069013018a4e1401b8dd0ab5b588cb8f94c922ee5a1c56295ad2cde36ea9e8ca2f116a4fd4521904d26b2306c58a8afd114222c4175844f08a250c462d843901ea0c4c93c8f77167e2f848ac8ac522ee610c6b3943d2ade3e747e893992a324f44b3782fb1cce4522b11d43d2ade3e74b114dd19ba24412b1dc8b506265fd41a3907cabf3429cafc963b116621ac4518eaf0bc6535c7fd8f92ae1b5c349149074ac77179445b908b087251b4a6e55f9a14e164cafc88b30ac6207cb1d883d3002417435794d6ac7722842f288b7211622d4a369658abf3179445b908b087251b4a6e50a7967e2f842f288b7199630c455892df271e429c4598c9b2bf24fd462d963b2bc22f344518f9b23224d7c58a9099145a53e4c1894b92cae4e2ca7894fb2fd62f545f4931d1de6429c459963b2bc22f347cd9191167e2ac484c8a2d29f24b7cafc85e5116e4fd445694fb2fd62f549c798312972595c9c5908b1eaa3f5462d8ced19964f1c85388b32c76578459f8ab111463e6c8c89099145a4d7c2f288b72bf24fd4823908b1eaa316c45892df19da332c52194fb15fa3e7c60d946d01ea22dc21c8f2722ce400c822837504ee107414d97c92a260204774864306060bec9e0966120e53e7e64d8c31271e53e4c188bcd2972595c9c58be129e25fac5ea931d2ade30f48d7941517d22c547828f9f2e7e508c61293c5187235b4ac597fca78f32b49e38c1b148645b2779c8af1f4a290c57e91ab1e0a3e7ca0a973f2846603a84cd191162a429c459963b2bc22f344568fd50bca22dcafc8c5b27ea326c558938f167e422c5f08ced199630c4c1e8a431de252e4b2b938b2132429c459963b2bc222b4c1e8bcd167e2ac49c788a31f3646442f288b72bf24fd48458a431de252e4b2b938b162a411c7aa877f18b6221496f843919963bccb0d8c1b15fa2c1c58e916d17aa51b4bf594c9200636dc8068277158a5ec432190b91f6645ac748955eac37179484590a72bf222dc9fa963b11663bcc65695e1179a2f8459f8ab1271e46444568a431de252e4b2b94f1307a4e2c58a8fd518b6326c6768ccb1f3a4f1cb0d94c9163a2bf45835099915e30747d28efb1f3a2bf46569099160e5804ab78b1d2eae3534b1a94c8a2db22cca498afd195a2f8459f938f23223bc4a5c965729e22c5445b90471faa20f464d843919da30c45f4931d22da42646f7929f2eda584c6db8ac5292a178c13b8fed2d4a01fca638ded1bd63a444518ff30c864302b0dd7f92a1a586a779c8b32bc222b445b946d2cb13e6e45190a7116658ecaf08bcd115a179445b95f918b64fd4558938f25be2cfc5f08ced19962284517983d29f2290cb628f9b1de63e6c65685e5116e57e49fa90a7116658ecaf088ad211622845218ab1145e53e4c1e88a3179a3f5462d938f25be2cfc5f08ced1996176c58a94b92cae4e2ca78940718362bf45838b1d212e5e1c5ea5097995a326c5f08c3117d24c748b690991bde353494f96431e0a5db2779c8af183a2bf49678b072cae4e2ca788f9d213258dcab78def1a9a5e0cb218ef2af0f5faca6497871de5501e9c794f92972595c64d8be118624f1cbf58ef314ae2954a03972b0a8e0324a6390972c014f1e5f08bd517d230c49c594f12ade3e7461e93c69f37179445b95f927ea429c459963b2bc222b484588a128da59629e3cc9b186246bca0a93c722d958ee558963b145a53e47cd8caf116a179445b95f918b6251c9fa8883110a429c64d88b3271e4b7c59f908b17c233b46658c31208e228c52194fb23224d7c79597eb162a60c4a1e930117c228b4a7c97eb2ad24e3cc18943d162a4d7c3128caf193622cc45b843919da332c61884d92c8e2f34843875f227e377cacd94092c062f5c94791f51589591e5f094f92fd655a49c79831287a32bc45a8c9b116633b46188bd517d24c74b238be129f25fac5ea8be9162a32bc45a8c9b116633b46188fa523562bf4a0a8f051f3e5d9ca11929f250a4f1461e940b25164f1c8d38cbd197e5dacadd56479836371c61e91af282a4f1cb22916d184a416465e8cbf25c2591a980c8af183a3e94ab78f9d23562bf461e94151e0a3144a1193c5301e) (ReplayFast.packedGroup 6 0x4d449fa946d29d94d462f288b7211659bc59f8ab1145a53e49c788a311424644c1894b92cae4e2c58a935f09ee57e484a88b10602316c21c92df19da332cb198ac523025fac5ea96c3263a54b4a0a935128024ce6087971d28da4ce4af75401879e04ac01995ef29c250048535705915a0f3c45084d909ee18947869515038239bc01c970520ce515487a90aca27f44fc2f288b727ea57e4845921d2d065784459521da27e179445b93f51146422c450862509ee13643af921d24d25744a3694eca27f44fcafc85e5116e22c4180908b08724644a3697baa27f44fcaf088b2a27f44fc451955b0a02140c7dc9179022637528bcd5f90bca22dc458908b2cde45e421c951f107a1a8c734934b27e239e4b9691231cde093cb51555b8bca22dcafc908b116244fc8bc92972cde4dc45e58afd2ea2306c2ed8b15167e316c4518ab1271e33b46658c3122b22b14bb18e932972595c9c58f9d2ab6044cb8e8ee90c8e18ec2f085e329ca5b1c40e8821102e327484291ab282a47ec5ea8dc7187a3754628977f230258946a294cd1fc63bdaaadd5e12bf2179445b88b1227e422cba88c1b252e59bc9b88bcb167e2ac49c785db1146456474994b92cae2c5457e955b1b8e2f54bb1938b1f3a2b1489c905f0602316c21c92df19da332c64e946d0bc652bc92295bf1dd2290cb74980d1d52564473c95312cd2448a8fdcac515624604bb254cda99a39bcb22804323f654c28bcd66f252e10e40ea91790422448ab34c1e1195952be45b94af042259a2adfd7e1301e5d72922cab118362f2c6e38bd5162a4b7c07a8cad2a625644521980ca6e322c49b8918caab72b1455891812ec944feb20913f0226178c6ea513f9146228427b875f0c4a487426c92692ba244fcaad85e5116e422c21c92450efe21ac40e866d242256fc3db8ff31d0247cc9d0834d067251b48a95245967e2ac49c785db145a53e4a5c965711462284b19976325be2b148c097eb287a179445b908b09ee1d7c312921d09b249a4ae88fa31d1e4d7cb208b1518b610e4afc8ced199630c464e924511de290c2f1928f1f722f5cb61931d107a3fe45e59591295654b461e941520b2508c9e291bb2d72330c65a8cad07d2078418996a32a65491645188a109ee49143c7947aa48b1a8c41e88a3114258ccafc908b2fc213dc3af8625243a136493495d1227e14e47268e8f0bca22dc458905f060210e440886bd28da51eca768683089e603cbae8e9701ea56cc92286f0a6a3316c6188be92c8a542461e905928464f149a88ca12816469cadd8a43251d603e0ae980ea2470c0494b94e2ac4b2c5484592df2bf2179467688b7199630c4b12963515fa584ca8c947f184a30e46268edd278a46ecb5c8cc3196a32b41898feb294945e6180843903aa45e418e94e2a95f22dc21c966903b60c74a57912322a647cc1a5834f26dd5eee03f97bb21bd603ec20900ea11746444544fcd8f0e3f32887d0592a1230f2a96cc31235e46ac61e8fa51836371aa84d1d92a124a7a87bc41f07d2078421a831321ee3faca9657f7a0165fdc887542b915a1d7ca15959aa14f093c87e57f58b2622d483a97f5245243acb7555f98bca22dcafc88ad0d46429c2c9882521165b1c9fa883d2c5248a492c508ba14e57e445688250d46422c2f288b7301e4fd48f7922925b612644518eaf28da5bbc3c38f452fd94b6eafc88ad214e179445b980f27ea3d34562918f211610e48f79229116a03d441286a30b2648fc8758f4b10864b6c6578bcb167e33b46658c31114228bc8c58acd2bee5b148cc8ef911464bd4a3685e30bb64dd4a5c88b3193a595c52188b11eee3d4493c952108a2113c95488af183645dc7458d6718b6550cb11580f916a57e445690a70bca22dc8458439301e3d54a408fc5115e4cd4459856328da535c8018e251d453f164568499104a1a8c7a294d6b01f57e445686a3210e2f2c8538593167e179445b908b08722f8466588a1145e228c62d980f0bca429cafc88ad116a3f1445b88b30b262094b729258b01f2bf4521980f158a2114a36902eb01f22d4457933519363e946188c1d23163c0c8db91991df246947ce91ab282a22cc6578ced159a57dc9678b072cae53c4b1b8c3d18a2508cc0793c52c8a4a2c5f48cbd197e60245ea83a10fce5f44bc14fc5916e22b42b1886b1ac64962afcd0a72116179445b95f9115e3f149fa95f328da17842f1920f28c622cc9149520ae1b1dfc83a55f3a11622d407a85e5116e3f149fa95f9115e429c2c986230872228ca3685e10bc6176cba48fed1166207c83a94c32fea48a43c390eb28d63db4774969d2be65baa7e2c5e52bf2429c2c9908b1f8a20f4451970d1d5e4f9c45788b708723e2c2c988b1107a472cacf82e51d8e107ca6e94a102e250646a78fdb26865c829f3c8b330021ab4a6b570d9f8a429c2c995f9115e179445b908b087222c441e91cb1d8e228404b80951d3e22ccc0086ad0d5e535aacfd07528da567a7e2d46d167e22d47e28a2d2316228484595f9115e179445b90a7266a22cc451919114863ad49ac94b92cae60c49af8eaf18b65c3440f8563193632bc7d28c1d08722f846768ccb1862401471293e721a217842f194d71fda1994b148bcd108a4e2ca788ac51f3a45dc8d59391282a32f4970964b29753f162f295f9115e3bec84555f9a14e)) (q (ReplayFast.packedGroup 6 0x58c465691b92d72330c65a93c52846314461e97651b8d58c618081e11b224f3c90196312e6d405ebda95e111655ed6c22908b2bf2179445b8dcb115e5d444585845967e179445b8dcb115e3e9460e908b15624e3c96f95f9199630c44508a2d0c4a53e4c2288b5195e3b9485793ad07d2078407a88b319360c9487788a3148653ec27b935f23225fac7958b15306250f47ce91ab2f6a372c4578fa518623074450908b2bf2179445b9845116a228c8c88a43156228b4a7c935f29f63cac59f938f30624b7cbf5943d1f3a46ac58a81e107d203d487790af064a48a47728c9b11664eb465784391d9633b4665934d103a46a49db90d30cca405c9c094d6af6b22b4bda963327ea516abdac8b703c25ed41f48b3f08723b2c6769017197e408cb2a839f00865a8caf28113021e3ba490692031eda107493e5017948607847d2843925be30c4562928f17ae405c61e8c51236a46e4b5c8cc3196a4f14a118c590602538c022810f1d91611645085e5116e372c457908b087257e445198450b3a58cc41f946d27ea17842f1945b29da3e2c45690271165611659f8ab1271e28b4a7c88a111464644a5c965730622c549af85e5116e372c4578fa5183a422c21c92df2bf233b46658c31158a4604bf5943d1f3a46acc228dcb115e3e946188c1d167e2ac49c794f911464644a5c965730624b7c56291812fd650f47ce91ab162a3bdc84595f90bca22dc6e588af08723b2c45888a126be28b45588ced2aee5164b5d8113021e4f049018e7529da5d249fa95b329023752b5dc8af183a332caf08c5b158a10e47658fa525be30c464e94152d76508c6288c3d202e45c45eb4ef7abc222cac22c8ad179a42546e38bd5187a31444588c5b308a080c17294231d323bdc1e78d412a4e5c849018f829def326c6189423278a5ff4a058ead2c8a3bdc521928ea69b228427b8deb2699516645084f728b25e92b5dcc9d2d760fa4b5190f69b97179445b908b087257e445188b10602372c2f288b72bf222c4180908b227e10e48c8946d2f75372e45a8ee5215e4eb41f481e101ea4cac6bd832529c2448ca7190ef25824f0445080451b72372c12b91f31b7e370c7dd81572c664834a5292aaa6a35f64894513f8bca22dcafc88b1227e22b4101908b26a24c149fa937111663f5482f8a2f301e44fc9a888ad0bca22dc45895f9231a42c44518203260a4fd48ac908b26e222cc3bf85db20be28bc4358fd519360bac01d9095179a2cfc5588ced1996043482c8a5714aa5cac04e8d650a8e3f2c908951d2bf64082c07d80f022617842f193e4b01f57e484585e5116e22c44568203231a495c73c93711936316c59f8ab1271e290c77896c525be42c4451930527ea45645628db72c32541cb2b85db2fd62f34c1e938b17aa5b0c98e952d282a2c546768ccb301e5f8477496e90b4a535ac07c8b1115a463492b937119360bac01d8203179a603c70e8d47255157ee2b09478a0bf179445b95f9211644fc456935126e222cc435877f1162463485888a304064c149fa9159012a0bac01d92970602529482f84392322028cafd95f9116222b41018e77021a48f441e94ff0bc63fb2afdd2572bf6076ca89984127da044cb8e946d1dd240247e59034a7db22cc435877f115a48f49f6953f1f964e6c92a866b2042435c98687d11e1a56cc7f998352fc14dc645892972cde4dc29a8c8b12bf244fc4568203179a2cfc2f288b70602316c451908b08722ac49c792df19da332c61888a1145a4d44b8284f7232253e43bf886b193652e4c1896572716608cb19946d110a4fd46ca945b226e53ec60d94552fd6371c7ce90ad187a54b4bd8941520163144a1195e7300a078499583272e6e1d54739957129d5608e59f8ab1145a53e49c788a311424644c18913f179a52e4b2b938b162a5c1464d93510efe4d7c27b88b12bf222b410190950bca22dc1808c5b25be33b46658c31158a4604bf58bd52d864c74a969415304622149fa945b226e306ca2a8dc7215a30f4bd8900b201a3144a1193c52ffa502c5218afd20aa45ecb2291a6b0474d44c1181130bc2178c9f25823a27e5c1464d8c5b167e2ac49c78a2d29f2228c45091912972595c96f8ac523025fac5e6983127162f54b61931d2a5a505458a93511faa4d7c2f288b72bf222b484a908b19da332c6189059301e39fca868a433046542461e967515fa5562c07cac511620c0410194a5212a417c62d843925be603c521928f1dee59148879423278a46ecb5c8cc3196a32b41f481e11f765384a5880451b4e4c32887cc31221d529645882e9089e44da82ccc5b271e53e4a5c965725be2b148c097eb30624e2c5ea96c3263a54b4a0a8b1511620c0421c8c3102de290c9478ef72c8a542461e905928464f148dd96b9198632d465683e903c20c9cb1894a52d464b9ab82c8a3114246449af84f7145a22c4afc88ad04062f3459f908b0bca22dcb8293392c6651b49fa94eca673179445b908b26724fd4a3694eca673422c07485e5116e59bc45184392bf233b4665933915624e3ca7c94b92cae4b7c56291812fd660c49c58bd52d864c74a9680df02b203a4a86966f162a4254458830118b630c4a008be91486591494795092b7630f48d38afd20b2502c8bf94aca6a3228c45895f9227e22b41018bcd0bca22dc84588b3193a5c14074815901be) (q (ReplayFast.packedGroup 6 0x5f662f297d8ab271bcc33c86eaa2ef462c56695f722ee564c83c57d99b9622c445b84532fb20c8492c57d9916a5f6445988b11b962cfc8c88f39041628b44518a431d6a57dc45b88a908722284ad9935f09ee114c6768c5b0c4a1dfc7568563103e56ac45794d305ca44dc8b5943726b620f4459881f0efe4d3435197ab0dd21adc9ec535b979a4d6c96f88b511663f546568c9b115e3e946188c1d231660c4a5c965727163e748d5941523722f84a788b1515fa2c1c58e883d1b96190c3238ac522ee359cc21916317aa200c44194410dd240f48e4535b91661dfca368e192636420c9ad4ead916a5f644598fd5193622c46e58b3f23223ce41058a2d2316228c5218eb52bee52e4b2b88b7115210e4c188b15114256cc656935f09ee114c6768c5b18622ac496f83c929f65faca1e8ead167e28b48c588a314863ad4afb91912972595cc1888a1156253ec96f97eb287a5f6445988b50efe3f5464d88b11b963ce410595b3195a4d7c27b88b708a633b462d862509b24d445e68bd52d864c74a969415237255b44508625114613dc45a97d926a213646e58b3f23223ce41e4811111661dfc458820b115222dc2298301226e4c2c78890ad2b364844a5a87f30ff242dcb19946d1dd25b24bf0556d97c255b45ea92df162a22a46188643158a4a3c9cc910f28464f1465a8cc3269e3b6c6608cb11942502c8d395bb2eae3b4cb409144aadb55b470c951d2b365e9c98d4ead915e3074a698fa505ca3e74ab78be1235644dc57e8c3d107a50548b58f0518a246e4a1193c5196a330c9a78edb198232c4650940b1d5a4e64a8c928f16522cacbfc950d158a182cb1986432f56200ca4a92332ce147268e49518ab5722cc2b188a1114613dc312886b2b5640847c094431c321d64323863b26b9386645188b11c32383aa8ec8b310d654749089216a6a322cc435877f103a4d42becc8b11b9622dc229831724b13ce651688a314863ad4afb8cad116a22849af84f7116233b462d88ad269a3ce4bec925f15fa22cc7ea8c9b115e3e94618918b306252e4b2b8bcb271630747ce91ab282a46e4456882d0932158c58a88a90efe5e5c76092f925be2b148bb97eb30862f546e38c3d18a2508c9e28cb519864d3c76d8cc119623284a058ead2b225464bfc950d2d0e5244c23966cafb322d445888a311523ce44598fd51142372c64d8a2d14863ad4afb918b306252e4b2b8bcb27162c5465688b708a6316c55892df29f65fac5ea96c3263a54b4a0a91b92fb222c410c821707765f12beccbcb17aa22cc7ea8c9b115a4d34450935f09ee33b43128a2d18621dfc40e97d92e6a22cc4359128ae6b22bc60e8fa51b8e2bf461e8f0518a2508c9e28cb519864d3c76d8cc119623284a058ead2b22546494797f927962b147f993250bc220fcb9a934729f93ce66e588b708a60c5c92c56a58cd64072b38d6712d4a09cc13a92ef1e715f8645688a92fc210e4bd697bb201e22bc7378f0d09b236c4a8a51659cd63fa406d91649b97372cafc85e5116e4d5445883011ece179445b95f91b96422c9aa88b10602164c311883f0bb622a4451975f0c864fd47b685e12b9642c43c7918d30295d7e84096832eee22ca7b3c8b50bb60fa40f088a929c251c47728f07245222cc9fa9074a6ab422c6e595f90bca22dc45093551142422c6e585932bf2179445b883f11620c048c888a9114610e4b19946d09ee3d9c80294dd110a220c81793112ebe22cc9f187ef1c6a158c89b982721a24c2c6fa8fd8a6ab22d48c881e1086a22a477290af116648a42b1881f11620c0445182992c6651b432184f71ece3a444428883200a4d547b490c1242a43443b685372f7a3fca845cdcb0b2657e42f288b7211622d40f093ad0bb622a477290af116648a440f88b10602538478393f520694eb62f288b7211622d421a95f903c20fa49d6919111523b9485780f524520c948778d7b1b9622cc40f85631142179445b84352bf20784ae188af11463b2c27b934d276e434c33488b106025e2ca7093c0af1710e4bc581e101ea364476492b72eba39fc83b8e911dd251226bdc8ad11620c046bd932b04065cdcaf68db9294a52c402283971b2e439412b8dbf2419422e6e595f90bca22dc8458f652236179445b95f91b96164c412983327ea5a0caf088b2a23722b4b2f93f52e1a22dc456937111655a46b488f0cb06760ccb6358458bc653927b2d08b1b96188cafc85e5116e22844588301114613dc7b293f5308a179445b88a30872372c2c98825223622bcaf088b71166107cb7294a0b08b22b4101945b226e22bc78895ab308a207c3bf886b1f0251b4a765845916651b4a764f65a116372cb868dcb1142179445b88a309ee51b44598f6529d9422e8c888a89b97372c457908b2bf2179445b98451146405c2ce88b106024a5cba888b326a64f8c1018211115a534445a93ad2f694d4e45882e726a644dc9fa9158a02f57e484598450bca22dc21c9017116a42bc9d681e1064a448c45857b583c25cda80bd5f9308a179445b8dcb115e405c45688b12cbe463410193f5012a5ed408993c103b606e49058e172ca55ed6bda8c9b18b6372c4578fa518623074c229017115a60f45e68b3f15624e3c74996c525be2b14afc85e5116e290c6db96192a0e595c9c58f9d23565054458929711663f548458ced1996) (ReplayFast.packedGroup 6 0x55bc64d97c709ee4bac45184f71b9651cc6d093f527861dbc351881d1012044c6e6884324a622d499780f5086e22c4106920921fe41dca1b9545080e5ebc29a85330a724c847a088611abd4bae2278451116a10dc07a93f50d462074997803b1c16228c3b788af05ce4bac1928407080247dc6d6806f25f6443477497a925d14bae35188b5103a4cbc07a8437115e523483e90eb25d6228c3b788af05ce22d41048229044a36b4beb8ee91fee4c6c9329332a5d70a44a62562b9796490c5ea9393184a30fcb6c91b12eea4f5cb55962b1b6e22d421b831315fa43acb09980d2a324f0c742562b99364a9c65e8cbf07421f9cb43951915fa584aaa2c6a3103a41f495f86f90d6e5512bd4ce912f513a16ad28e852d0d5f1e60e92df15fa5f1cc068b29165644745eb8d750c1630948d492a6af8f28bc60e88af116a60345eb8d75184a30fcb6c92a723625dd465e8cbf25c24f5c1d097c72c55382e1e78e0b25d604aac09d725115150d645688af22ea0f3ca1a8e0b04124d949e09812a3d347a46d088af116a10dc45882e7293622b49dd9562a3d3176c454549ba9362ac49c78f0317c222c4a398da1183a22d496f90871b9a4b144228ac51d265b148cc91e9086e2cfc5218db72c32541cb2b919b234a3e748c897eb1b464934ab14da3962a372ca398da111622cfc45a80f5086e1a8c45792df19964a4c6d190292f3a4794a598ea8a0532f8460e956f116a10dc62d88af195e33b47d7902919362bf45e58bd52a064e4c65e8cbf184a0e843f396872ff947a62ed88a8a0530b9c10693bb1ab9526e4588da1115e0b9c45a949b115a40a421b93bb2ac540a62ed88a8a93751cc83a949b0b26207c2b186231162368445788b50d4660bc81492c523d23d5421b8faf245622d407a8437115e0b9c7fb96d72ffe493419281712526480c9e08d511aa643f40b0812102465adc9cb94a7276a47cc6d99112a4573f74332922aa3d3176c454522b8c3a48aca6b54d5a97e025ca6a56cf915a2f2c79c5473916251cc2298da0a8e74c1c6d08dcb114651cc458832b065a0c8445a96cf0d1247a441e8e36a3d3495c8f488ac9caf228c3b787d11cae48babb7c8a30ab61584a3595d30c2e5dbaa39d47330323682a39d4732b42228c6e58689107a38dc7968da0a8e722d4a3988b0ade34a5c7354e378ede3d4a6dacee91b59568645188b11b9622b4ad090611b6a22d4ad88ef529ad568645888ad04160bac45195a11b9622bc088924f00760f246da90611c6e49540dc96f1077e22d4b678da10efe4b14344876f2e96507494986e728ca025404b904102de45927aacf552cd536d66da8da0a19322b43528f411e624322ad0c5db11515f8e39f84d72fc65682796cf2d22c15f1ebe383972551530683b96e6a8172f549c98c24a5eb4bd4b8357fd987e46c445796d9284646cc6768c9b278a5ff457e940b2c2653049eb4e6b916a47dcc018e6aabef22b401d964f1152368441e96e92bee3ba4af28251048a092ca44953521a957de5f0964f107a22b401d92df183a22bc6768a431146462c5628acd2bee5b149bf88a91b96368458a8ccb179a60ac59f96e92cae3ba49c58f9d2fea2ac48c097eb17aa55bc5f48d4b184a30fcb6c91b12eea4f5c57e960eafeb22a407a964f2a2e20f421b92c52a8251b4bfa92292d3e51dc9c2811b023a41f487592bf1b3239bc6ad92ef04f6442a8b4d25522d15beeb7d90d09dbb4f5c61f96d928163b748d890569caf228c72b903909be42eaa2ed45d11654fbe45b88b3062651b484456c185ca3b1cb6093ee9b5b22a421b80f524063a9c6d696eb23ee35a4a3a56b5915205bca3b96b4af2722b41729792a9232b14aac928f16522cacbfc95bb0c165242a19c8a904da50cc81294771c7a3c22b51c3e900865a8caf28ee92e39464e02295e4a46b178c77a8ea92dde1abcb2752fd9b9622d4ad996a6a57f4afc3768f5b291936766ce88b6a7871d9c9e1554f8b463c4cb1f50c9891a4322965c59125955f1e954839d291554f61c987b6a77b03d41f0843b21d64ef4a9e97c72a9e0864188811101ea480c97e923523264732b67d5b32cd554deb39946a9fbf22bc1738317083e3f7ca9b816f2d9e5aa48ff81bd0516445a831d18f23322bf47524eb5a71e53e4a5c5243979622b45f090872485372e2f28dca9e732f549c94dcb916e372c79c8eb507c2418c4584eb5916222dc4568f391b963ad4c0588a32b5622cc40e80f5064210d41f097d91a7a36548a696d726e6492c98a86a3078e0f0498397d522d60c0c17d93bf0efe3ab441e93cd11661dfc756883d2c121ef47a953cd9ea622bc3de96a921a649549e653bf82224efc9de8f5b1b8a4c3c92455ab9b96553c45888b7249653b275acdcb116e114c4584f39916e372c79c8eb5115e5f64ad588b11a7a51f404b80951fd251b46ca55aba32222a279cc8b71b96114c4584eb5916222dc6e58eb51e725f648f48097012a3fa492c4f339d3a2c5275acdcb116e114c4584f399e7222cc45a88a31b9622dcbec88ad1d6a602c75686a3260e3ccc45888b724960eec78c4f33a10245ac79988ad0dea22cc435883d1ea61a0c3bf881d2b8658242ad946b245e220c313875d21953ab6796966aa66f4cdc040955e9d6b372c45b845311613ce645b8dcb062e496445b8dcb08a622c283cc4531161))))) (q (q (q (ReplayFast.packedGroup 6 0x372c8f488b528e6368477a966b2932228c2f18ea90bb65ad48f48dcb1dea418c35794d6ad6b22b440e86a3101248fc9ba922928e239cc28196e91dd24f72831cdcb28e636848f48ef52cd652642f188b10bb63aa4b2788b520c6025c858924d2dd2523477493dca0c7372c8f48ef52cd6228c2f18ea920c63ba4b74850329ad418e4588dcb28e6368483191e91dea59aca4c85e32986176c754964f05d622d407a84372d6a399c89a829305224194203948ca7bb0a540ef920320c9418e6e594731b4247a477a966b2932178c45894c30bb63aa4b2788b501ea10dc83190b1249a5ba477496b527ba495a831c5e51b4222c42ed9062a933176c454566b91624d14b3585db114652644568dcb1b4222a48f488b510d657246b19752ab9322b4336881d0ede3bd42ad85612b92432426f974eab8719b440e886b116a570ca9e9718a933372c45191e91b4222c42ed93452cd63bd445a949928ce42c492695db0d5e535aaedc6431b961dbc85f8e91116a22a46d0954b1eb651c40a4946d1d4d519e451949911620bac2ed934528ce372c3b791e9115222c49a288b51b42552c7ad95db20020524a389229064e3adc79250019b9636847538e912002514aaedc2eb297a3dfaa4cca43307a372c451876f28e6368445885db11522cfc45a8437162a316c4438ced268a59ac442888317c228bc8c591e9212221ac65792df19962b1456696512d8a4dfcb2b94991b96228c3b791e90bc6176c45488b1268a59aca3989471dea21ac45a8da1103a19b435195db012a42c492692bf0d821bcc37d8e551dce5dbc73b87892546495c7ee948d1b3e392aaedcda11162176c45482eb116a4d1444395daa9332f349c59063012e42c49269499116a22a444393451df5526660d8f9d15fa2c1c58e949917aa55bc5f491ad2ee630949289659240a30fc6eb8c9b297a4f74903961d2c1e49547188ab10e6a475435786e4a0c70bac45488b52bb7576ca5e9658a9335324a4c8ebaa15f3e748d64f078a165eba8f4d1e924523c1c85785db11513c1e783947323d21e1467687890f0e316c60e88af25be332c5f085db11522c5459f8afd114651ac8ac8ac520c63a949e788ad1796421c97a8ef9234a2ac47498f9d26fe2c1cb2b9243148636dcbc18bd52726309461f96d923625dd49eb96ab301a5dfca6b53cfa3d251cc3c288b50bb622a457e8dcb11463c1c3c4878728d645645628ea50ede2cfc58a8c5b25be290cc168acd2ca24dfcb2b93cf2ece47a43c39035183a4b7c45891e928e61e1445788b515fa36843c4878728d64564562982d159a59445838b3f25ea2ac46db97832ade60f45f09087234a3e7464d8ced18b6332c77d844f08a25f1abb3d767200e5c1abb3cbcd23d21e1457e92df148660b45669651160e2cfc5588db72f065d9ab83d473116222bc17385932e0e1abcafb5035aefe535a9e7c785115e51b4ba450078b265c1cb7486af2f7e4b2a783d1e9245222c445a934523225d4c4545803916a0c94c0151e9a3d23c1c45a83e911624a5ca398da1115e0b9c2ed88a9086e401c6e594731b4222c42ed88a323d23c1c45782e700764f3c2ce982f2b8e40d48588fcb2f294f3e45788b5279e080c01d88a907d23bc494b88a9115e22d49e79203040603d421b88a30ede0fa4173881d0d46413c8f3903502265d346d68ee9033e3fbc04a90b1249a495cb6f90bf291241f472090e1049a08f41288e471cde52947dd8d7f22224972778cef1012a493492b93c129124e1c11e825130264f22803c8ad103a1a8c8279007206a044cba6979f012a4934b7896df291205bc72096eb1cde093411e824704a2067c6bf90811f76113cbe0925caf3f22d407a83e9115e0b9ca5f844f08a25e7c45a80f5086e0fa494b88af05ce0844125824724063eeca4491f700de4beca3a91f2af3f44d417e8253049a5e7c7dd90ef033a42d492e5813823e3eea778c03b115e0b9ca5f979508a23f2c7f78df920693fbe45782e7297e5ab422782fd04a63eeca54d25d29523fbaaf8c3cf2be13c1e4588da1115e0b9c9a29281012a3c1a8f4d4731b4247a49fa8ef129861abc35694d69de351cc6d091e927ea41d45588a431de222c42278451302650d44568bcd167e4b7c5628db70bb62c54bf585e52ecf2f54558938f14863bc4b6292df1b6e5864a839657183a55bcc1e938b1f3a326c5f08c5b115e22d4a398ccb19da3e9457e91ad2c265d9c6128c3f2db24a9cbba8cbd197e4b849eb83a10fce4d0477158138bca4b7c8c88dcb28e636848f48b3f27ea41d4351881d200e3a4c5588ac5115e604c6e688b5265e290c6db97eb11464e3cb62937f2cae2c5460e908717c25d8c8d28f9d1086494c07a8c5b199633b4b1588b11b9651cc6d091e9167e4fd483a8ab1271e1a8c40e90071d265b148c8937f2cae2c5460e908717c25d8c8d28f9d158a20240898dcd1086494c45a932f302603d421b8451089e316c45782e725be332c01d88a3148636dcbf5956f1c16326cbe393c315fa584c9758097249a41f48758e852a322f5c6ba8c25254e32fc97087e72a924f746da52eba8e6372c6d091e927ea41d455886a3103a401c56288b1089e1144c098dcd116a4cbc40481132322290c6db8b1525be332c62d8be1167e421c60e9763234a3e749c78e932d8a4dfcb2b97eb086e03d401d8e0b1146) (ReplayFast.packedGroup 6 0xa44147975926b2452c832937f30623db40ce920d2cae469485884f725a644447ce8a2f226a45dc110956f17963ce47e85653915a0baca18966f079e399cb2983431f86495c1489134a8bb613ca3988b3116a0c4cba95175956253e2c27c5db1151432e44186271042432aa7ac84529e94d96a399365116622c445788ad309e22cc45681c5083e45d41e7945ca6cb51cc4589365116622bcba885db11514d8620f831326894d969b28c1d115e22c4a398c9d1166372c5f086a3210e4d8441e91e9195a228cb538fb125fa535483b8ac5145e4e948c58ab11d264b7c8af91812d8a2f2c59f961922ba541cb2b92431486609408985e51f624b7c5628ab1230222c459f91390d123a5437d86f30ede446445782e7183a316c67695af19964fc422895e91a8635146a3803522fa590c83f81932d9a40cca0555e9983a22bc81f976528154fc6457841f2aa648a49f895e91efa057401a917d21c64dbc19d9328b04b1a8ca6a88b1304a5d0c2298fdeb04b22c445786a3107a5354ad793f30bc660929d2c83d0b264e94ad78f4aa3d322bca3988b329aa51b42f29748a9ab176c45456dda32222a4b8d946d2d3d502ea0596dca6c322bc9b09473116a22cc189841f268b5ca4a36969ea6c3176c454522dab8e48b49b05365a8e622cc457841f11624d9444388b1268a22bca3988b328da53529b2d36525be47a44438ced128e22c49a29473116622bc20f82e7183a316c64e8dcb17c220f434486a3210e457c5e585db115259bca749553167e332c18996e5063a32b47e5882528ca495c5589133271e45ac6ff94f92d8a60c49bf91a52cae3e7492188a31f622b148c097eb17aa4e4cb6d8cbd207e5f3419b815d2dea355c9b75365915a45d41e7984f038a5176a2e9364a2bf1a8c45988af083e0f3cc2781c528ba457c72586fb251147a6a3988b1268a22cc45a8887266a22baa39cdcb28e647a4bb997bf107a48d2bdfc8b12f7e22b46d08203268a4c126d0cdcb28e647a4bb9883d246a5dcc6e58ef51b421abc2f196b49b4347a46e58da111624d14796883d2d42228abdfd4732bc247a2bb9d7730bc2178c7f65773a8e65dcc8f495e111595dcea3991e92ee65efc45894392ca21dfcaa088af05ce368404a93c101465f2ca3995e123d15f2e101803b115e0b9c41e97cb29fe44dca5290d50252114412d94a8a873594445888af05ce50e2bdfc8b128e659448f497bf268a597abdfd5e111595946b2886ad0d5e535ab28d47323d21dfcb2890752bc222b401d8dcb0d1220f44588da1115e0b9cbb9962929fe47f4b27881b022616942f288a31d1a13dcb508e950ede41dcad98f2d2f7e113c228946d232250d445494d722de22a407a84370ede22b401d88af05ce3994193938724ca58f4b4f939b1fee440c92a943321f545bebcc90d524aa09b48b792652c7a450ca548ff71f0e5a7ab28d47323d257844568dcb0d1220f44588da1115e0b9cbb9877f268a220c79696512162027c45191472d421dbc9f187ef0dce395cb7d90d30ac2495472490d70e0e5be2b28d1e91b9651cc6d088b1268a3cb4af096c11159413682696509c7720fc2ce880eaee75dcc35686af29ad5dce8f48dcb28e65dcc7778e3b0bc63aa441e964e9c7722c471d93452bd622b41019304abd747a4a39883d2bd538eea3991e9107a372cbb98da11c764fd4734964f0b4a4c4a71dd1e9107a372c6d08f2d2d42228abb9d1e928e65dccaf088aca78337e49e08809037238eabb9d77328e647a43bf960f23fa22c472782030076368445782e72cd620f48b997cb29fe44dca5290d508a20914121825b29523eeabb9d4732bc247a2b07c8b11c9e22bc9a2945aaf9720f4be554a9a95222ba727cc5b116259ac45788a323d2372c9b394732bc220f445696a11b423cb49fa8a43183a60f45e68b3f25be1dfcb14881f1562393cb2b938b1f3a1794676844f08a250d464d8ac523022f846658afd2eca2f54ab78be90bb62c54b079773184e3b72b35c5db1151600e3bf8815106e58a28f4d1e90bc6600cb3588a309ee372c6d0949923d2178c45a80f5086e3bd43b78ea92d6a51b42598f071dcd600e6e58ef50d5e5ad6a498e6ca7774eec7bf94bd1e4d52668c888a8acd7372c8f4886b116a51cc6d088b12cd64a5c1f49499115a2074b5a80f53006480c45185e32b865f8c9fa96df2d1a5d3491357e3a8e6372c6d091e9116a59ac1f49499115a5ad445185e32b8603d421b97e3110e1e1438696df1e2a58fca5f8ea906264e9aba6c5a30b4a3c4c45a84370b4a3aa4ba687fb2a9e3e849d392fb23ed5f8e6d091e9116a59ac1f49499115a5ad445885e32b864a5cc019203086e5374a5f8da1116a5ad4458966b252e600c901924d2809570e35594e51ff6156cae154bf9b96526445691e911623684b3596b5297e5f8c94b9803240619b440e88b507d221acb76933f24de4c9c914907d20d2491c70956eda50259aa993d277264d5ad62ed88a8a93359aca4c96b511465bb4b6fcdcb23d2178c45892971b42600c90188b501ea10dc43580952162493492b96df27824564b5194891cee59bc9c38e411eb64e6c7378e152dd216947548ffb1e26199c6f087f51fb938567748e14addb4634b354fa19d52199c2d28ffb116a58fc7d096ec9ae735cc86f56b58bb622a2a4cc8b12cd6080c9a29304acd7)) (q (ReplayFast.packedGroup 6 0x22ac2f098452fbd54aea95971b114d54aea9588a2a16f22cc450939508724c948418fb6aa57228445388ad1f9a22bc7ca88b311565a342298f29269a54ac40e88b50efe084c85b88ab11422294ad99481116622d46e58e8d103a1dfc3b3875b29fa45aca1b8f8d21a61994b7750b7a64a3edc21c9082ad1b229c74e88a89f9b3f344555375a3ee50127e6c8a72e4e3f329c0cdcb114a4e044514fcd915e228445688a71f9a4dd44514fcd914a5c8c4548fcd11665d2445a951f245254827e6c59d1f9a1894a6b8dd909fa5204355968d0b6242da9bac8a726ea22cc99d9417263a229c9ba933b183a2f2c516918b15fa42748db859d0b263a4c967919d158a2ac48c092df160e3ed4849938b1f3a228445688af11665d2462d934d26be32b464e8ccb167e4644bb28b1517aa371c9a2941514864ae4ac88c25271e508c75e9523194246f4b9d91872bea3dccbfc911d1dfa52149ea531d914222b445797492b6652042f18dd4a677229c74e88a8a82f22bc9ba88b3083e5a1445a5375a6ea57844565375914222b44539375115e228445688b1282e22d4ba48c9b195e4b7c516918b15fa42748db8ccb183a229c5e585930b3a2ac47498ac51146290ca7d933b259e4d7c9a68fb5233a4ebc62d909317aa371c9c596c3263a4d14a0a8e9d162a46a4612947f167e4a3a8d4d38f2846548c8de91871ee63bf48288cc3203e46a29bac8a309ee189485b85e10bc63cdca72948126e9505e4538e9d11514a369c79423116a32bc93e91b9083e326c9465381903a17849c085e3282d3ef6a069679237a461c7b98efd20a2330c7de9413193538ee3bf8e3aab9f16943558808ae774774b9d538f9f4a596a9a2cfa5235955ae45a87d12ad55de6456875f0f0e1e2473694e52ef14cee45088a326be290c5168b07209a4cea978ce6d1fda4bc2880d849308542768db8f02ae1f3c74914892106265c3aaf8c25f2be142967dc90a49eaf28b47ab88a0abeb28b4afa88a0abe300e4af855f59146290cafa5849945a61244504ec5914a3f4cbfb8ec4a52f1a8ca6153719a9a37bcb034f579146290c9af9586a5e72f84b2b94f12cee58dca6497f926d14e669cc8c249cf739ecb7c55f5a6be551a704ce091e3d3ef66618fd51f7939765f08e5d2a8d54ee452953b1145504e7bb9412afd3462cbf45697a58e4dfa72fd5231996397a9b1d16b26c5503ea0794c89ef322d44598f77193a32bc7bc8c31212246b4b2d9696a51b4a347cb95f51c8b332c8285691830a5a42875cc9b25a957d68c495f4a0fb22d407a843720fa43ac7224fbd995e22d46618cc5197a32fc9708cb107463ef275ecc9d1d7a22cab4bd4152846327445988b5195e3ddcb4b4ebd9d7a4bcc8288efd1eae3dcabe9d2df2fa53aae77e8f72ae075c0c73d8eaaabeb3bf47804f79a35e30e4a0a8f792be93b4e61c8ed32c15413696f904cabeb46e4a1195f49cbf461c6618e5f1e01475e10b924b23ad5a5e9e295f49cbf414477e4f579eae49e68de93c51eee32b28ddcca11d79386ea2a8e1aa8972f848d28ecd27153aae6228c471d560b1c15f944aa78b4f148dd4ebda78a32da7bccc3f18a546be61e91aea33330f46294f039e0646628c7d18f2331461e6769186a31333b48c44efd99da3bf27a6cf4d1ef23af2b60d6c1116150aea1588a0b06f60dc4524ff19fe222b2b51d6a311494cce99988b2b09f178445556bdad7a22c28d0cd5523415bdeb7b88a2abcb579445252cb89fa4b2a821d04311414cee99d88a2a6cb176c455540fa81e3bfea7c8efea8e751cc2f288b6a8e722c4a3988b326ca228cc2792791cbe4fd4229969726e222c49b288a3309e49e472f93f508a65a5c6e585e32b723aa494b909ca6e34dc4456509d8d461dbc41e86891baa140c259909d0de1397e2f2984f28e622cc21c946d29b95a5e6e585e32b6220f4b4b95b91cbd5a5e45682eb28e622ccb4b83cf0076440492a8dcb2b625e04a6b5279a4f222b42f288b5309e51cc45988b119da3b948438be1268a2cfc558938f1e06228cae793f522ea5b148cc927917963be48d285db1d6a595ca788ddf0d46114c6658dcb0ede0c4c7bb8c5b193a52347ad930f158a3a6c5ea939323b23f4420f96dca91b176c58a88a3268a613c45895cf27ea45d445a947311662bf45838b1d19da3b948438be1167e2ac49c78f032d8a466493c8bcb1df2469475a965729e2377c35184531996372c3b78f770626316c64e948d257a4a54189946d2a414a5660d92431fa24e4c5ea94c916522cacbfc860b252949e645894731166613cb379139116a03d4189843724f2372c17594311cce495c89a829105f60a4c961920d232260faae7d4731166613cb3788b52b9e22b4a3988b3309e22d49a2966f11620c4c9de91391dca03d421b92791b964d9445185e30d46594c45a94730bbe4fbab29d653110e4b3475491f9245a41f4a3892c9071a0a448408d5324ae44cc171920c9aa703d4b738d5327b9594e459946d29b9573e45882eb2862573a9a2c8b1309e22d421b947311660c4c6e593452ca622d4c279473116622c4451945d27ea5ca457e80f52eb610dc2c9946d148660b48db844f08a20c4c93c9345082e522c6e585e31dca188c2f08fed26c2306c6768b15167e114c6658be11eee316c64e8825210e3d347a5923f158a523483e8acd052a) (q (ReplayFast.packedGroup 6 0x22b2761d04d1d85512e8cd944aafcf595cbf3944aa947114c455859327ea528c83a87871f0a178ca6b96e91fda3cdc965539da73a52f46e95581915e21acac04e5d8bb622aa8e3d3a311421d7c8e34f1b97c24a3c78d8e5c9a9b3534aa3567f840659fa970ccbd197e4b843f396f8a05b3bd481652c5a58a22d407a829528c23cf2a2bd457224d5c861069720acab32f465f92e12caa1f9c73d567facfe5e4cb1a504da09a5fa2a67c8b7299e229a9d1d46d27455436a8694c8a327229445a91931cd539466188fa525413c1651688a11146290c9af8f04a1d72b1488088a4a827504c87553a3914e4e8cb9388b6aef35cec8dd4d4d9a9a56ea9b8d18b29f25b1477f95072cae371cb1b93712d994c8e58a8a2d29f2228452194fb1dfe4c8ab2accbd2caa0d94a3b53a3a74622acbbc93f5114e221ca768e50a74722b445393a311565de49fa90c5115a22cc45393a30ac25de491497ff064222d43e8946f200a53dcab58439115143166f58de7110e43147fb9267116a5014a7057ffa45222b445988a1114e4e8c455977927ea2074af088b52ffe4cb4a6b977f114553862ed88a8a74722c4453977911564e8ca70831727ea4962a70d7791156221ca7088ad114e5de49fa88ab27463bac794934d116a22844518fb1114a56ccb53534d915622b445088a72ef24e8cacb94e111464d3445193f51166228479488b508723c649ca900524524c9485b921112a6537a775ceeb114e22ac6e5977929c210e480293a327ea3c64b999229114a22b4450862511464d34bc288032bc60eec95794fcae6722acb9988a0a9c322a48c888a6a74722acbbc93f5110e4e8ca7694e0af1b5e3445054e1a74622acbbc888727ea22cca7092290efe49c2a70c8ad114e5de445593a329c22284459894727ea42acaf0982f116a229421b97ff01ea228c45686a31166207445088a711564d343b792190a6a12b4bd750ab89ee228aa70c8b3128e221c9fa8dcb1b2a2294914982ea9b70c0421c81e1064e536ca7092c1226d4e8e4539191115139462ed88a8a43322cc45692191ce219a472855e3915a22cc40e95e32745423ea8c908f251d5e0ebc190ab211e2ac4a075779aef2229c2f288aaaf0b22843798f311fe65e12bbcc8b11156229c45688a12ef23ed4229952b29964a5cb9188b3115256e445a9749270622baa95cfb508a6332c59f88ab115a54ac8438be11796462c4528ac52fa65b147818ef9234a316cb798de71bd64b7cac488af183a3e74ae797f928065d2445a8cad2bc220f464e8f7115624604b0c95072cae490c9a294152372461c7b98efd20a2330ca919423271e3094bb296ceaff354ac5f088ad210e3ed459f8bcb2316229456297d32d8a3c0c77c91a52b1230747ce88af1156114cb7997f9114e316c66588b3193657849708caf1d3a2c54b4b965724864d14a0a91b9230e3dcc77e90511986548ca11938f184a5b3ca648b1d15fa2c1aadcc59d2996178c85255cf914e3a744545589914222b445388ab1f6a2294a4097792b12573c9c188b52b72535aac4c8ab114e176c45453838ebe136418997492d3e3fdc2f094d71e264e0ab79c8a1115a229ca9588ab2ef23ed445294812de6562471b9589114222b445388ab1f6a2294a4096f32ef247bcba488ad2ef2228445394ef18361364ac488ab1f6a114c45294812de654ac62d918b158a5f4cb6286a319962cfc31283131d065a7cb2b8ff724863de4734942d285649b27bccbe1115a421c59f8bcb2316229456297d32d8a3c0c77c91a51f3a2bf45838f79184a5b3c2ed8b15163a6124b8f97649c6f22bcba488b52b661a2441e8e37114547be45a95b929ad56264538e9d1151520631284fd0b4a520479b8f6cade722b445388ab11662284b79934d11455bce456881d0d463cc4b79866529ad3ed67da94ed114e22ac2ed88a89f6b22ac45688b31f6a56248f78f9711693ed645288ad2ef2228445391ef115654ac7da90932fe25352849d5b32d4e228a7dad1ef1f2e22d2ae7c8ad11663bd4b2094d6a3df22ac45391ef29da176c45451ef914222aca9588ad0d46332cbbc88a7210e2f845e5918b1166326ca7792972bc220747d288a5158a22d465792df2fa6422421a96c524522bf4781912f23de573c583919d156246948c08c5b1f6a424ca788ddf167e5d945ea96cf2a124d14a0a928d116622b43af926f243d4a3660e8c25271e4a34a118cbd197e3ef41d087e723ba5a1cb5595191e66584abbcc8ab114e22846e588a50b3a3b64451512f95fa4b3aac4c59d2b1154ae45394cf114222b445388ab2a56590489797792b72535abbcc8a7115a54ac4509779115659049c0912f0ebe136445a84370626454c7fb841f1fc222b4453952b1156590438596ee9fc33f8433194d6a25f372c452859d1db2228a9c0c8b1270222d4456952b116619b4453886b11562284312875f09b22074897877f1f6e4d344515381914222b44539779115622cc9c0952b114613dc2f18e00a7034e042298f28a43f22cc31284d91c4a487ca4994269a9b3534b03577991523a744534e01915a19b443588a10ebe136440e8e012ef23f7493b855b1e42539439490cd09223c4a991cb1d25a154aea9588b09c0322b445084971c024c8aa95c8a72a561794455552baa565a344578fcd08a6229c4568f291f2a22d4459877f103a) (ReplayFast.packedGroup 6 0x190c27b86252dee22142f085e32b3214e478585612f86141c80d519ba7ea3b6282ad51921d24152a64c8a70bca22aaa3bcf2b21de2284451935f264651dca644ea78c8622aa82ad60b23564e3c82a4f2b914a229c795946d1d4d3cae6e588aa9d4f28b48c588a111464d7c521904d2d8a43bc9bf8f03114a2b14c248ea7114e3cac8cd94cf1caa2cfc58a8e33115222cc45a971b15fa4404afe943d11564fd47bb8c9d18b603d421b8caf2e9222bc60d90910bc646e475388b321de22a477288a4a3732f84ab790af282a46e48c38f731dfa46bca9194232cb64b7cb4e876f1156189427b8eaf0b265df4b848f6d1fda1a0479b914b0dca20f414b92c4ad3b2ac4947960d2d393956a3690ef1d4e22a445994ed114e17944554ea7914a3a9c4538dcb11554ad67688ecd25693a9ea3688ab1142229c87788a309ee229445a88a901ea533c21b8ea71dd217842f1876f1caa228c45088ab09ee3a9c774876f24ca4c6c9ab88a70c4a178c45290ef1152067c0ce8a2d26be290c826918b167e60c4b62937f2cae2c5456298491c664b7c75d943d2f36316c45888b5299e10dc65793a305ca5d2464d95e527ea113ca518f6d15623aa49478ef52d863074a6388ab114e228431288a309ee3a9c77485e3299e22c4af28f6d1d523bd460e8a2d23164d7c521904d2d8a43bc9bf8b3f2cae22a44528b15158a612471992df1d76528c558928f2d864fd445a979b2e92326c3b7926526364d5cc18943d18b632bc9d190952d463a64b408afd275d531e5f0960d1d32531ca088419058a06246b991149cab22bc77a94d71caa12cc6f997af0e5a1cccbd055e5916a5e6ca6790ef11525d2464d88a3114222ac27b8ea71dd21dbc932931b26ae229c2f185e1114a067c0ce8a2d26be290c826918b167e60c4b62937f2cae2c5456298491c664b7c75d943d18b603d421b8caf27463894841927d15fa107420c910128225794b619507116a58348748be1179a0fa4a23881d049a4ccaa83ced12a0e30748488ef5205a51ec8d68ab1179a50548dc91871e023bf48d7952328464e3cb22945b1e355796947951928ef2ac490a93ca9d333b44b0591ab271e4622753d0ef145a2284451935f148641348c58b3f30625b149bf96571152229458a8ac5309238cc96f8ebb287a5e6c45388ab09ee316c45894cf195e22d475393f529462ac494796c31d3228b48c588a111464d7c521904d2d8a43bc9bf8b3f2cae22a44528b15158a612471992df1d76533c45388b11d4e528c558928f2d864fd43b788b5086e03d4a3b90db306250f4bcd88ab09ee316c65793a32e92326caf28be12c1a59dc84885e31dea3aa4bb096410d5e5d1c2598bcd25c25ebc95a8533235a531ca0a95bb23725e0c95c5677967e229496f8ac5148628b48778b1511522284451935f299e229c4588ea729462ac494798491c663aec9d188ab09ee22d407a843721b651dc9fa95e517c25834bcd97491936462c82696c526fe595cb618451089e1dbcc18943d18b632bc60e967715fa46aca0a941320ee3cdca8b96e72dd25c7493283db0bc63ea4a6397032cce582cb2d8bcd1e363aaaa09cc5b116a5e6c45894cf1d4e43bc4549749193628b452188a111464d7c4528b15158a61247198b3f25be3aec8c5904d2d8a4dfcb2b88a729462ac494796c32cee60c4a1e93a3115613dc07a843721b651dc9fa95e517c258348d594150ede32bcbd785350a664b84a6394129d3322bc60d94ef2122178c77a9677215e2f34754976115fa43a4c2886af2e8e596ca118e992cf250348ee8f1b2a8e5a8cb4055e5916222d445488a501ea10dc1f482032bca5a8c022825320fa47dc6b794c49d4f533c87788b5114a3a9c45480f5086e5e6c45588a727464a7c516918b1142228c9af8a43209a5b14877937f167e595c45488a5162a2b14c248e3325be3aeca608ab1251e1dbca6788b51d4e60c4a1e979b114e22ac27b8c5b116203d421b8caf27460b947d7914f19360c9cb2a919317c25834a838c1d0bc63bd4a498e6d1ce64dd46b793f6a53f22bc2f18ef5292639b47398f2723ee35bc9fb5507ad8659dc8d594152372461c7808efd235e548ca11938f2d3b582c7669850a983229c45588a31142530487788a9114a4e8ca6788b5086e22c4bcd8ea705ca453c193969ca98322bc2f1949320595e6e45585e5114d5a769fb82932d3a5e6ab2ac8a9114a03d465e965506c653028c9c8b51152229407a8437232635bc94053f7852641c2719d04d1c6556667f68845114612dcacc93f6a1df46444535333a66643ba8d5cfa5215d389e57e92cea0ab505482a4e5fa372397a82ad1b920a94626a0a942323113aaea11973b2cf1504e8dc960b2573461c9c792b8acf359e48de91871ee63bf48d794131c894ae6a1192b91ee54626a9193c5231246bc7555055a30e508c78092b9aa4646bc77e53afa75e4ae45eb9054afa7462cbe997e8b05b4984c168e269c8b33147225189998646228d7ccc31c895b0e5eb96c2a30f332c8c34f9d9f3a46ba6efcddf23555576aae91aaa35b55748d64eff9dfe541a95ad2b5253d5e0e95a8c26ac8b59146134d4d9a9a5562761cec32f055b2eb6593a2a5e33ee4978536da6da515aa40d48111554dd69ba88b6a837506c45b4f2ba09a3caa880d1011ead610ec219586ae435c844564d719ae2)))) (q (q (ReplayFast.packedGroup 6 0x3ee445088a309fa4e8c70497552f86258c72694552ef55f0e7dc88a111565d5445788a309fa4e8c704949328aa5dea726c8af116621aca67877f1d1a228426c8625215a566c92d8e4d2d4a3fcc29c951d24225f0c8ca937cab07533c450848f2b06568aa49d4cf11661dfc74688a1115e136431290ad2b36496c7268fe50a72547439e937ca13b2bf484e4fb9a74622c4704820311525d5445594cf115e228445184f70bc63ee4a498f1d08a2113c8ac85e11e2639b4a1697812899507658a941caf035d54a678685114a22ac78e85e3114213dc26c8625274620f43b78ef51fda5e04a3183cf100e49546fc96892a2a096c12e8261048a1bc47dd95b302b64282a0ecab125be4a3aac0d04d25be5faaa49d493115622a42f2946d29d9524e4559755292651328e4cc9b215e4722a26c8af116621aca6788a30bc63ee445084f71d1a13643128f131cda5134ac086670ec65074c1d8ff31e423c7c6fe8e031c0a55e4743906aa0db187430c85e120d95b163c7906e9c1322acbaa88af1152228445184f7299e56c42f1876f0c4a136441e86891c12606c64e88b32ace28b48c58a4326be4134b628f0329722cfcb2b944b1f722f8458a85e52122306c62d90851146533cad8870b29ad4216842954b1cc65a84b148ac52b665c54c2483131c662bf42f0975321d64bc478e95fd2796518c6e392e52a322ac485798511a9a5054b2d91dd24f142162f185e11fd9606e77a94931cd9559e4518f3b2acd38266fe86e71c0a3822ac0c8a1115e1364ac0981aad4b22bc43596a4ac9f593c95d9743210947f6451876f306d3d0e79d8fecaeab22acbaa88ab1b9622942ce88a11e863c7476c88a29e8722ac6e588a511623d0c8c888a923fa220c44288a12746411cb93945b115e1364312977b267e566c8568b3f145a5fa48c594b92cae10e4b808c1b30622c54101830118b61674a67883f158630c44518a4326be190ca368f111c9a14e476294dd205e401493398431166326c5589323179a4df4a1e98292d3632b499587551f1e3702baac5e5116d5c9e7a188ab1b9622942ce94cf107e5c9cbaa912f1e3a5c8cb2792bb115222cca369520a25f22ac6e588a523222c5451697e92eaa22c44508f432e4e22a457e927f23165b14781912f167e595ca2584392746411c1728fa517c2316c2ce94cf107e2b0c61888a314863d5c9af864328da57f4a9d925929ba577c81795692aba45ac64d8bcd1562505489b92e5211e08346d292b51ca2508c72f8cad06ea0c9cb9b5755914222ac6e588a50b3a5d5478e8ed9114547f6a6791fd28da4c42baac8ab1b9622948c888a9087222847a19727167e316c2ce94cf107e2b0c4518a4330924d7c76c86431e7612dca368885110654e42f194dd2622577c81797551166326c5e68ab11cb63f549918afd1dfd3d0e45586ad0d5e535aa0cd4191e86507aaaecbe12aba377c76692e4ac1b2f84b0692b49e1b3c34b4884051b255a464548f0d01d25a4486d5527883e549c6aa97912835549ea93943ea39350547224defac164e645fb8def239142166ce88b2b08722cc3bf951c9c8b4a84a118e5ea4f3508ca0691bb24f2461c7228f72a88b5ee43a9957ea7332f849cc52d58bba22a2722cefd235e39147bb8cad25a95deebbd88b09cbf22cc64d8fd51cbd5dee101977a9dff30c460d8a2d231653e4b628f031df222849af8eff2cae4e2c6e38f9d282a533c41f88af1586511458a9843211e43a4c288c392332508c9e291871e023bf48d791bb281a4214bfb863d2531533ea678f2b21de114c45850ef914e22ac45a94cf1e560c8487788a9086e558a7b7c845292d5096a128e972f6d3cae7958f6f0b3a22aa7b7c8a7299e228479588a31ede4fd476c4f6f9162229c7b788ab1b962b0c4508f2b1146178c2f08c5b21de28b49af8a43209a462c59f98312d8a4dfcb2b8ed9110a220c27b8643299e22d498f88a928da422419394ed193622cc93e8c31086e2c5465793a3096e2114aef95391fda388c5e6943b205e4e2c558932330525a6c60d82e52b321004a6d88b0ab3356648b59071226e5e240408c1d04ee557ab4dd69b26e2505495094232a4646f48c38f011dfa46bc722980925aa4a3ca0690e930a230e298fd31f114d3dbe7958f6f0b3a22aa7b7c8a71e56228ca6788a11ede43bc45494c9116622d478594cf28da10dca6e4f6fa7ea3b62785d31f114d532679594c90b3a22aaa64d4c9115e3bd4453886b11421364795884511461dbc25b8f0b1156190c27b8f6f0bc61784a6b8fed1e6a54bc397872b22413c2e45188a11e5612dc3b788b521de22c445394c91e163dac2708e91115222bc77a84d9115613dc2f094d71fda54bc96c87331fc93c2e32188aaa99353244538f2b21de533c45a88a11e163cac450919b1e561674455519ba336379c6f4957d1155466e4538f2b1146533c450919b116a532487788a9299e22c44508f2b114651b4ba48c9b2746080c84a82e5108a1dbc25b88a7086e28b48c5935f14864134b62937f162a3c0c6578e2524fa420caef8afd179a49fc8ce8ea71ed6137c270935711562cfc76c84f72dee595ca3b8c5b288e220c44285e10a724e2cc1482411fda435cb14971304fa20545588c1d2b4a3c14b1b90549e173c2c2ce88aa9e17228c8cd88a9114651b4ba4876f086e389484188ab1db2) (q (ReplayFast.packedGroup 6 0x3974a8688b6aadf595cab7550d8bca22aaab7d56f2a1a4bca72ed3a32d263974a6988af1162114cbbd945504160c047b08e45299e228445384d911561894acd904724520c5c4518f110fe65472823c8a7115622c4b49845324b1463e963918e9b975f4c963582db05a4b1a72ece5d114e372c4554e5d9c8a22ac4438e45114e5a4c72e880510061fcc45488a3114e228431288b127465a4c2299047299e2294423820b0c8612dca3694ed2a7638648b5913705ca4cfc45790ad0a6a610a722c8ab1c8a372c4534e459156228445388a5208e45644514ed1914a1674a285415a82a3b447225627ac4e3aeab49d693114d5bf66f296fcad2722acb4985e5116d5a4e8c888ab11425a4c27b88a2ad274e8c458969304063ee417294f92be24254b2092df083e071497188ab1e3a2c544548b3f18b65d544508625299e28b48c588a314864d7c8ac904d158a52e4c1898492b02595ca1e9695193a1794b379481238e5e34a0c9681207e32b4c2985a30b262ac4a0e96c3307230749d78e98acdf22acbaa88b11f724b8cb499695114259049d1820305ca53e4af888a92cde0f3c0e2972121b247c4b978ee911624e8c1728241047a3a3cb564ee9883e4e8c0e288b1089e114478e82e52dd251b47748f0d1a92412caf78d6b2151614e4558f1d299e614cbb056959156533caf08fb9274653e40e288b12d26080c17283cf21b25c84a67877f2c8222a4b3788ab25c63c74baa9695048208f48f196aca83351b4ba456adad5a50646b591469d1f16942d194cf1e263a3c38b93a929ad5a4ea7c92e32c8222a44588fb9167e5d5445088ab299e28b44518a4326be56c4b4985e5158a6124ac0970d0b46164ca5b8be1145a2cfc45597552d262b14b2088a126be50748c5904d2972595cab4960d306250f42f294f927460f3c7dc841f038a4b8c78e8b15115222c462d94cf2bc2606c5e68c1d273246ac9c7942323663aac55892df15fa5242755ceab195a5d24189939ca96f52dcb5395b328da5d22a5bd4cf2b6220f49d183cf11425c84a5b95b31eb152de9d181c5299e5d2418994b7297a607c901570d91563c74a6796950f1e5d82a7cc8ab114253e427b88a2a9f32cfc516918b14862284451935f209a52e4b2b88ab25c63c748ac8ac530925904ac094f90b265074b618ab1306250f49d1970d212a533cbaa88b30bca1dfc7ea8c9b162a22a47dc8c5b107a37345e690e91da2478c60e91ab2c163a64a0a938f28464f148c38f731dfa46bc8dd8cad18b63074b9d8bcd158a4b7c45893a32d4659fc57e95f4a3c716942d185e323c553e645592e31e3a533c459877f2d2b20f4b4a8806ae1b2f8445994cf0efe20f44558dcd179a2cfc516918b25c63c74b868ab129f252e4b2b909d2896590496f88a12eaa17947ea8c9b162a3ee462d88a3148653ec9af969330365fac5628c1d25ca4a3cab7985123564e3ca0a9423278a461c7b98efd235e46ecb9d8afd29214b8e9718fb928b64e8a9d7cafd275d471e4508625238e5b2a971d7552c8222a47dc88ab11461794971964125be2f8459f8a2d2316290c45088a326be4134a5c965711565d54b498ac530925604ab4909d2896533c41e88a911623ee49d182e518b63f543bf8dcd179a4b94c0d8c1d2ac246acb8d8593128e2ac4a0e9399271e508c8d985e52a4e2c544548a2d19364f148c38f731dfa2bf48d78f1b2ef15c6e45597551152228cc0d94cf0efe20f46e695b12c8222c47dc93a305ca316c450971b2c9e549c5f08b3f145a462c52188a111464d7c82694b92cae22acbaa9693158a6124ac09569213a512ca67877f107a37345e692e530363074ab091ab19365054441971b1faa4b7cad88e8d162a2bf48808def271e508c9e291871e023bf48d791bb2e76524455898010d5a535a971c8b30ede533cad88689107a22846ce83132b661b9435692e2aa4f07141e78d9d2a4e0c4cad996c0b037533cad885e33035593ea67883d2c9e1ab4b775693a99e56c4b499366ac83229445588a111464e8c7dc964109ee456478e945aac8322acbaa94cf1142228c27b95669f734644baa88af145a2cfc4558fb92c82290c45088a326be13f4be18f1d250e2b1445298492b02316c7f28c9d1c124e8c45882030c4a16947b692151e6e533c1e7909128aa3762848cc1b2eaa22bc8488a2d115659045e688a126be189427e95a927464254a6785e509b2410c92d8fa31df13f9662d8b3f1c124e8c45882031f7222acbe18f1d114218942d284fd1eda228c5219287145a2b14452935f3092560490a9755115e590479b94cf1fca0f3ca2a8dd89fcb22bcbaa8fe512c65a926eccdd91bb620f43448fed0ede597290ac8a11156189445784fd2b524d7cb208bcd27464254baa94cf0bca424460d8a2d1166326c7ea877f10d63be490a95829df3462c84e8ef9209a52e4b2b938b1b8e42bca0a8ac5114a2c544548ab1283a43a4b05965b28464f148c38f731dfa46bca9191bb195a5034b5191dd2d022bf4aac55a99142122cad45493915e524c4b18e4caf875f0c45588a90bca51b4a7656a5915e21aca67975511563a3445084fd0b4a136431290ad1d1e566c92d96a5203a3fcc6fa92110f4e600cb6388831d124c827f2d4cf2eaa22ac74688a109fa169445784d9215a3a3c7f296171bea1cf4b63980311064c82be1c8ab115e) (ReplayFast.packedGroup 6 0x40647e350c7a18e3f1a89cd1392d41493692696a09f8f3f1c72e57f1af725fc26e3d7b91b8d3a7ebdc8e9e9a7b5ee469e4d5daf72357299ad7b926695016bdc9404adab5b5445b569faf725a7ab42d7b92d094dcebdc9372a1e75ee487955dfaf72577ab41d7b92d05362ebdc8d8aaa435ee4a9054edaf7253b2aa9d7b92aa53d1ebdc8f46a02b40544524d399a7234ec10c91a2af73229c2f288aaa88b190c451557faafe51143a797b8a88b55fca2254cf914e51cea398e5caaff1d243a5957ea8e751cc45556a1914e39764508e5d114613dc4554e5d915639742f288b69cbb3974b5094cf2dd2559ab50d6a12d2622c4ad9832108a65d4ab50d191115156ce45095b31146533cb74883d1cba5a84b748e5d299e56c435694d6add322acb7488a12b2e610c8ac88a2add35a4cb7488b108a64e8c72e88a1114a4184b4996e929a64e8a830c8af20c20c5c45184f729265154bbd584391562284acb9693274608141e49843288e4c5445288af1cba22844518ded0be23fd298ac8b111421894c2193a32d260f24b7096e9040a4c54ad988a32dfa3c448b59136a88f22c4b7093a30602511a6f6c8a10c4a134c2f088af1bda37946f58e5d1142228c2998ff324e63c4ac21c8ab3086597c9bd88a4acbf228431296e92cbe610c4588de91bce5a4c40187f3115e4e8c1e482051cba533cb7f88b329de21ac77788a309ee178cad491692a99610eb4988050ffa20043f9965f115e5b84b7493a3040a533cc21831724c622acab992ff2d260c5cb7086152ea65c2c7165573ad264e8c10296e1299e1fccb2f88af30865ba418b9263114a22acab988a91ce22004aaa97532e1653629bdce5d1142228c27b937aacbf5a4cb7494d327455bf672e88a11bd65bf2b74c8b70bca22aa8fec67d23f95fc645884532526492cbf84fc791563f1c2ed88a89f8f22b47e396e92dc2597ab74c8ab28e622b47e388a51146190c2ce96e9216246327e3cfc7115651cc4528f0f107e167445688b118b63d3c5e68ac3167e2f84ba188b71146190ca4b8f3b1da254e458a96c52dc2220c4428f7f27c652f4733820d04123c9c9b38cad186210e49888d8b1fa63654521902f1b0a58a44598c9b1b124984c168ab11f965b8c09596971b6e2bf40b496572fce49fc9b494f125a2377c97294149eff22aca3988a51f8e3c3c4518f3b2d8a5b8425b8643107e167445688b105d63d3c7bf9137216245ac7709673306e383c70387ef2b4e610c01d9222ad8b22ac321859d2dd2572c28096c4ae8722aca3988a50b3a221cba188a322b214047a14f0f91563c3c2f288b69e1f22d44559473115a22c41758f4f1e1e3fecb7088871e4e3dfc89b8097249a45acaaa8d5d1ae20c048154ffb9e1e22aca3988a50b3a571c451502b914a228c321859d108a12dcb3998370fde1ffc8154f0f916a22b445882eb21623c3c7fd96e127753fee45588a309ee42c445a88ad11620bac01d8ffb062644e4c1e820325024fac89a922308a2441c17e9282b07b2f3445588ad307a2cfc45a94731586228c27b8a2f1b963c3cbf48ffb1d06595c9c58afd1eee3dec5589181114a190c6578fc70b3a316c4588be1108a525ca9c984f27c652f484f94c32e923f2464e8c311b8e589c5218ad722b63b0ac27c8ab28e6229425b8fc7108a22b42818501216222c4175913522d6613ca6b906d1fda5f72793d4bd1cce0c9c7935283847e08ec0c992829ff7228c7e388b31156140c2808ffb28e62294422906c9ef722ac451850128e622943218fc70b3a1784a9c8fed0b523dea787c5e511553f1e4558fc71e1e22aca3988a5107e167445691831162082c1758453226e45ac451864322b2200cb2f953a9f8f179445b51839162082c17588ab21623dfc22991829e1f22ac7878fc7115651cc452859d116222b410582eb08a644dc8b588a30c8645643fe8803284a54ea787c5e5116d3f1e45588b1115a082c17590b11efe114c2f288b69e9f22b47a78fc72dc2597a7e3c8ab28e6229445688a30b3a571c858918c9e9f22b445782f3183a2f34455947315862cfc7a78fc72dc23c3c44388b71162316c7d28fc7115651cc45296e11e9e22b44578ec727c64d9c4514ec7915651cc76390b12acd3e966188fa51df610e44518a43195a2bf47689261305a4b3cbf38b1524fe55bc8e494dd1b3a05bca5e831d28c93c3e7e388af11623c3c45b8d3d262d3c3e44388aa9f8f22aca3988a51e9e211c45688af05e63f1c2ce88b11e1e22dc83781c51c76474483793e3303947468e892bb1fe2548271dc8ab28e6229471d94c327c65e62837cf4f1f8e22aca3988a50b3a22cc2f0877f0bc641ba787c5e511553f1e45788ad115651cc4528fc71e1e22da7e3c5e511553d3e45788ad115622d47a796e1110e3bea927c8a3114a21142ce87ff0f121e1ca359672a62f22b445893170372493a7a7c8b5115a22bc7a788b71f8e5d2445894bd30393f1e4559473114a3f1c45994c30d5a1abca6b4fc79e9e22dc45688af115651cc4528f0f91563c3c2ce8fc69e9f17944555107915a441c45682eb0076080c7a74fd3914a3f4ca1d9150ace7229445186432a75486e45184b7108e486cb3995c09b8f306c6e392a11f3a4622950cc1b1b8e4b9460d88af254246647698fd2a5074a0c8764ff3915e39744508ff32e623c849b64e5d914e))) (q (ReplayFast.packedGroup 5 0x28bc45184b70c86571c7b797b71f92316c28085031c3e30c46ea8e6d116a32bcac98e391c4e3ddca3c94211d2a4c3c99898172cae512c80c97150a3a135c8958dc7148655fcb664ed9a7365b844559473114a167476c88a2afa751cc56197d2a7374e6c91488ab28e622942ce88451f8e51b4aef8439232222a29cdd5ff115548a67e386a3245257fc4555229a8e622944229229273622c4a3988a51156228c32184b71a7a22bc7e38e5d1c524964190831706560cb486388b51166495c7d88f3b243621ac3368fe72a0a45ac7cc94e707720ec473a90150d061bac79893373015405645588a328e63cec4528e5d202a48dcae991d7007a02b40935015914651cc45588a5096e22a480a92d51d6148a669e88af24b248a418b95c4a18f0c8418b90c7116934f645595ff28e6229469e8845115616747e395e1116a577499a96e1252e22cc20f9553115251b4b4f55538bb622aa99ac8ab0bb634f44559473114a16747e395e1116a22c499a88b3305e4a5c42295dd2342397417388a92aa609dc451924f22d61dbc9b191372a26077c92655e1915634f47e39473114a1a8caf096e11cd25b1445155e1915634f47e395e1116651cc452859d116239744518d3b28a24d8c4548095012e3a7a69ec8ab1a7a176c4544d3da8e622944229473114a22c472e8d3d116a228c25b88ab0c864a4c229937321e65f548b590bf1d220c8469c8d5d1cf250149259553086e3f1c7a98f5b285209d414d8f2323f934f694988b11cba114c69c88ab28e622947e38847114612dc32184391a7a53cca3e916b05a202547a992331fd23d6cb69955304ea50a2949c8b11cba114c17388ab21624a4cbf8913327c622d48b585e1114622aca39953711494a8ea3988a51f8e211495151a1916246844529473114d4686a3691a12e4a22ac2ce8ddb2f722114aef84352fe55c964558ddb2f725b8494b4ddb914e376cb9288a89bb7376c7a391a111665ee476888af1156229ca3988a52e1e5b843519225114651cc452859d0c86456428097b71c3e39b4c0895209bb73b4445588a728e622942ce96e11bb63774ae588a29e8f468445788b3083e5ee476888ab114e51cc452970f28da3d1c739859d2dc2228c8ac8501214a22d421b936511513b468d088af1166107c455969305ce5ee476888a9114e554ca39831d06260c7cb5e9257116a44cc8b58d3b914a1a8c4518f6f0c863cec90d4ed1914622bc4558ed128e6229a768ced1266a22d28d0c8a72bfe22aabdccfc7114d3f26a398fc8a3af34f48eb96a09edf22942ce8f6ea1971d748655259a4b222aa69ccd391161493692697b923415716ae28fc6a033) (q (ReplayFast.packedGroup 4 0x3fae2ed88a8afa74c1c45594511f8e22cc9cd88b5086e34f44528845062641e4be98feb11465fbc96b4fc7a60e22ac4569451116a229ca398fc7114a5b844a388452bba49629cdd39b114d41e62ce9078a60f114cb5088a7260e4e6a7e3d4731f8e4a5c45257d3afa65e8c45991a12d2651b445394731f8e4e6c2ed85e1114a514445888a90b3a22d46bb901f29da5a14b1792212dc23fdc07988a3060201fcae5937725b24b0473c86630e16386c8a457d3abfe229abd1d7a31f8e229a982d6932dc24c12bd1c8b12f465f4c9cd88a6af471a8cbd196d5299e2292be9d7d31146514445a83011af21e243c38e7d114e178c75494e4afa75f4c452859d305d35de6bb8d81086a078418082a2a9cb46842f194e528e6229477a8f6f25463cc4a35927524f653d2a28d451114a51cc4535451914e22ac2ce88b127363f1c4519451115220fca8f93e32eee085410888b31b165b8485193f30f1e572aa8fc8a7115616749cd8fc711465a4ca8f93050f221e3cb7095caaeef5ddc45557d3a8e6229aa8fd693260a5b84a8f88aaa8a322ac2ce88a728e651444515079914a34f6a3988a6a73722ac9cd8d3d20f257fa69ed473158634f4457939b2fa64b1c8c796e1167e22ac4528fc717c23d3494b88450d4616748658ab11166327440590a31db2) (ReplayFast.packedGroup 2 0x45588a72bfe22c4453930727363fac101930527365a847f59473114a228c8ac90b123193fae45588a71fd63f1c98388ab28a222d469e88b3114a211489c831320f24e6cb50843703c25a0c22897d3006a228ca2295392c2a05b474b8ffd1d66095412193e121c5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004008000000800000000000000000000008400000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004008000000800000000000000000000008400000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004008000000800000000000000000000008400000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 82, 87, 179, 207, 218, 235] 0x80004008000000800000000000000000000008400000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
