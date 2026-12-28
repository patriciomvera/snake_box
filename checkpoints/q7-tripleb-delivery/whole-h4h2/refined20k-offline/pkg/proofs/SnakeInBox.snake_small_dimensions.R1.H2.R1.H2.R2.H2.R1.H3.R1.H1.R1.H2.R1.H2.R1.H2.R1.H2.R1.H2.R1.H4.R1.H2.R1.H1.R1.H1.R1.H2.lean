import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x153ea028e)) (leaf 0x1762bc558a3)) (.fork (leaf 0xe615c29813) (leaf 0x6704e))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x10c16f) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17aeee2a4)) (leaf 0x16e2d459893)) (.fork (leaf 0x109159) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x10d1c7)) (.fork (leaf 0x1d21e434867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14c8e8)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xee1642b817) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a859)) (.fork (leaf 0x1ea1d439865) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x10d1ef)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc217c2b84f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043c861) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43284d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 46 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15d6b3294)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1aa1642a815) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61ec39833) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xca18c22825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13625449883) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1887092ac)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0xc21742d81d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x104a07) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14f86e)) (leaf 0x1822c4578a9)) (.fork (leaf 0xf21642b855) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcf597242))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d893) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842e821) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13623c45883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 49 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x149862)) (leaf 0x17a2c4568ab)) (.fork (leaf 0xaa14c22815) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xea1a432863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x181efc2a8)) (leaf 0x1e62d459893)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a432849) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x168eca29a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21dc39837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c632c61883)) (.fork (leaf 0xde19c31827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239464869)) (.fork (leaf 0x15224444809) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c234466891)) (.fork (leaf 0x10216d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10ea1b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 52 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14b8e6)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1a432845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2b5)) (leaf 0x1722d452895)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x151872)) (leaf 0x1622b454831)) (.fork (leaf 0xf21642b819) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x10f1c5)) (.fork (leaf 0xd219c32849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e26c4781f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1181d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x87)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(start h 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1566a5290)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1a61cc2d853) (leaf 0x73066))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c437831) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1762cc5583b)) (.fork (leaf 0xe61ac31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e6f52a6)) (leaf 0x1762d459893)) (.fork (leaf 0xf617c2d853) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3983b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1a232463889)) (.fork (leaf 0x1d21c434865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1656c3584)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae15c29817) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19631461883)) (.fork (leaf 0xde1a433827) (leaf 0x120890))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023c4778b1)) (.fork (leaf 0x110197) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee2e45b837)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c54869)) (.fork (leaf 0x14624c41803) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b42682d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 47 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 51 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15e6b5568)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1822fc5789f)) (.fork (leaf 0xea1a432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3946686d)) (.fork (leaf 0x1a625c49883) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x18bf102ae)) (leaf 0x16a2cc52895)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021f43a85d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12689c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x150870)) (leaf 0x1822c457831)) (.fork (leaf 0xc21642b819) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa33462845)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4d88f) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c32863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1962ac45883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e635c698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023c460881)) (.fork (leaf 0x1d22e454889) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 49 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15aeae292)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1aa1742c855) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c63857)) (.fork (leaf 0xee1cc31833) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xda19431845) (leaf 0x11d80a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1857032aa)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b43584b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15629c51883) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x14e86c)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1dc39857) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722844c889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x1922a444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc3384f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 48 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x161ebc576)) (leaf 0x1622bc4782f)) (.fork (leaf 0xb215c29817) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d439855) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2bd)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x10215d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043f879) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3746684d)) (.fork (leaf 0x1da1b43584d) (leaf 0x12781e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1776e75cc)) (leaf 0x10e1b1)) (.fork (leaf 0xf21642a849) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21a433829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1722d454839)) (.fork (leaf 0xe619431823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10613f) (leaf 0x1d638c6586b)) (.fork (leaf 0x10e18d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ba35469855)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x5702e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 50 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(start h 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 56 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x148860)) (leaf 0x1762bc5588b)) (.fork (leaf 0xe616c29843) (leaf 0x6d05a))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c437869) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1c61cc33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1538f6)) (leaf 0x16e2d459833)) (.fork (leaf 0xf61742d853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1151c7)) (.fork (leaf 0x1d21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f899) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x164ec2582)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xae14c23817) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1d432855) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023045c8b1)) (.fork (leaf 0xee1bc34867) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1121ef)) (.fork (leaf 0x16e27c4b817) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14622c41803) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(filled h 44 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 51 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15deb4566)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1aa15422815) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1822fc5b8af)) (.fork (leaf 0xea1b434865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a625449883) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x15787e)) (leaf 0x17a2d459895)) (.fork (leaf 0xfa1742d855) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021f43d85d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a23346588d)) (.fork (leaf 0x1d61ec35863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x16fed829e)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21642b855) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc33857) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ca354648c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x122894))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1722dc5a899)) (.fork (leaf 0x10218428821) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x19623c45883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc60881)) (.fork (leaf 0x1722c454889) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 49 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 54 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x159eac292)) (leaf 0x17a2b45588d)) (.fork (leaf 0x1aa15429815) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439833) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd219431825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14224446889) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1558fa)) (leaf 0x1762dc59893)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x14e29451883) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1696cb29a)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x103133) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21dc33837) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1722644a889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x15226444809) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1161a7) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 48 4 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 52 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1616bb296)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xbe1642b853) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1d432825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2b9)) (leaf 0x17a2d452895)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3346284d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x176ee62a2)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1b21642b819) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43b869) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a433865) (leaf 0x123896))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1822e45a899)) (.fork (leaf 0xd619431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x19a2b44680d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235469895)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45582b) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 50 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(start h 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 56 6 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1576a7290)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xea1742a853) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1762ac4d83b)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1548f8)) (leaf 0x1762d459833)) (.fork (leaf 0xf616c2984b) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d232463889)) (.fork (leaf 0xf21a432829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x165ec4586)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10a175) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19631c61883)) (.fork (leaf 0xee1bc33863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4748b1)) (.fork (leaf 0x13225c4a889) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 47 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 51 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15eeb656a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x18ff1862e)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1736df2a0)) (leaf 0x1622bc48831)) (.fork (leaf 0xf21642b849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822e45b899)) (.fork (leaf 0xce19431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15a2444688b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xfe1bc3382f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x85)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 49 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 55 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14a864)) (leaf 0x17a2c45682d)) (.fork (leaf 0xea1642a815) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61ec39863) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x17a2d45683d)) (.fork (leaf 0xea19431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a228448889) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x15687c)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3a473867)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x16c6d129c)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xc21642b855) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ce394718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xce595242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22e44c889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1021842e859) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1101e9)) (.fork (leaf 0x13623445883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 53 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1626bd578)) (leaf 0x15e2ac5382f)) (.fork (leaf 0xee17c2c857) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x104131) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439855) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e27c4b893) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x63e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc217c2d84f) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043f841) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b43282d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1528f4)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e434839) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xf21a433849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1722d44c839)) (.fork (leaf 0xd619c31843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15e2444788b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1aa34c62855)) (.fork (leaf 0x10716f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x5b036)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 50 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(finish h)⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1546a128e)) (leaf 0x1d62bc558a3)) (.fork (leaf 0x1a61cc2b853) (leaf 0x6a054))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235462895)) (.fork (leaf 0x1021c43786d) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15e27c4780f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x153876)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xba16c2984b) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1111c7)) (.fork (leaf 0x1d21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x164ec2298)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23544c859)) (.fork (leaf 0xf21d432855) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023045e8b9)) (.fork (leaf 0xde1a433863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1101ef)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2781f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c72869)) (.fork (leaf 0x12622c41803) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 46 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 51 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15deb4294)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61cc31853) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca19431845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16625449883) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x188f0a2ac)) (leaf 0x1722d4598a5)) (.fork (leaf 0xba16c2a84d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021f43d86d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14f8ee)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xb215c2a819) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x122814))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842c851) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63bc768eb)) (.fork (leaf 0x15623c45883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc7c881)) (.fork (leaf 0x1d22a452889) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 49 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 61 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1498e2)) (leaf 0x15a2ac5282d)) (.fork (leaf 0xea15429815) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc29833) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219431845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15587a)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f821) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x168eca592)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x101133) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc33857) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239454869)) (.fork (leaf 0x19224444809) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c234466851)) (.fork (leaf 0x10716d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x110a1f)) (.fork (leaf 0x1111a7) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 52 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x160eba296)) (leaf 0x1622bc558a7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1d436865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x109145) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2b7)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac3284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1518f2)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21e42c857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d639c71863)) (.fork (leaf 0x106a0b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32829) (leaf 0x123816))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619431843) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a2b44888d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4e01c)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 50 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(start h 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x156ea6290)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xb215429815) (leaf 0x79072))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c428831) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61cc35863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10d18f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x154878)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf617c2d84b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b232463889)) (.fork (leaf 0xf21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x165ec4298)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x102175) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023c4748d1)) (.fork (leaf 0x117197) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18624c41803) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1da1b42682d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16e2bc53827) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 51 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15eeb6294)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea1a432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3945686d)) (.fork (leaf 0x1a62cc49883) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x18c7112ae)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xba16c2681d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021f42e83d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3346588d)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1508f0)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b21842c857) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e6394718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ca33462845)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4b88f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619c32863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 49 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15b6af292)) (leaf 0x1622b45282d)) (.fork (leaf 0x1aa1642a845) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc29833) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xea19431845) (leaf 0x11d88a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16228448889) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x185703604)) (leaf 0x1e62dc59893)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61b43582b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16629c51883) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x14e8ec)) (leaf 0x1622bc56891)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22844c889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10aa13) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10e1e9)) (.fork (leaf 0x11e23445883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 48 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1626bd296)) (leaf 0x1de2c45782f)) (.fork (leaf 0xbe1642b847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1d439865) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2bf)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc217c2d857) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043f861) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21b43284d) (leaf 0x12789e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x152874)) (leaf 0x1121b1)) (.fork (leaf 0xf21642a819) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e434859) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d21c434867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f22e45a899)) (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x10813f) (leaf 0x1d638c5586b)) (.fork (leaf 0x13e2444788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1aa34c62895)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x5a034)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 50 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 57 0 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1488e0)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xe616c29813) (leaf 0x72064))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c437851) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe61ac31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17def42a6)) (leaf 0x1762d4598a3)) (.fork (leaf 0xf61742d84b) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x19231c62889)) (.fork (leaf 0xe21a432829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1656c3298)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xee15c29817) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1a433847) (leaf 0x120810))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4778e9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xfe17c2d857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c64869)) (.fork (leaf 0x18622c41803) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1da1b43284d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 47 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x15e6b5294)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa1d42a815) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61cc29833) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1a432845) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da394668ad)) (.fork (leaf 0x13625c49883) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1578fe)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xba16c2a81d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c53867)) (.fork (leaf 0x1021f43d83d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12681c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1706d929e)) (leaf 0x1822c457891)) (.fork (leaf 0xc21642b849) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d639471863)) (.fork (leaf 0xfe1dc33837) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19626c45883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e635469853)) (.fork (leaf 0xde1ac2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f460881)) (.fork (leaf 0x1d22c454889) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 49 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 54 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15a6ad292)) (leaf 0x17a2b45582d)) (.fork (leaf 0xea1742c855) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1a432863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16224446889) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x184f022aa)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de3a473867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d234464889)) (.fork (leaf 0x1d61b435863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x16629451883) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1696cb594)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x108133) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc2b837) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a324628c3)) (.fork (leaf 0xee1bc33827) (leaf 0x121892))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1b22644a889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19226444809) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3584f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15229c52889) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 48 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 52 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x161ebc296)) (leaf 0x1de2c4578a7)) (.fork (leaf 0xb215c29847) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439865) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16e27c4c897) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2bb)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043f87d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3746688d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x112a23)) (.fork (leaf 0x15e2a4538a3) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1776e72a2)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xc21642a849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43b859) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe619431843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x10413f) (leaf 0x1d638c658ab)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba35469895)) (.fork (leaf 0x1de1bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x5602c)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 50 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(start h 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 56 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x157ea8290)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1aa1742a853) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x107163) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14224447889) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1816fb2a8)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf616c2581b) (leaf 0x20238440861))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1d239c718a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a232462889)) (.fork (leaf 0x1d21e434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14d86a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x116a2b)) (.fork (leaf 0xf21dc39857) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a631c61883)) (.fork (leaf 0xde19c31847) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422644b889) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a233464851)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x128820))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 47 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14b866)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219422825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x2b3)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfa1742d81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b435865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x173ee02a0)) (leaf 0x1e22c457831)) (.fork (leaf 0x1b21642b849) (leaf 0xda19426845))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xf21a433865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xce19431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x19a2444688b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x10f1d3)) (.fork (leaf 0xde19c2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7)) (.fork (leaf 0x1762bc568ab) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(start h 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 55 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14a8e4)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1aa1d42c855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61ec39853) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1d432863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a22c448889) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1568fc)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742d84d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x102a03) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x16ced229c)) (leaf 0x1622bc56831)) (.fork (leaf 0xb215c2a849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xced96242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842e851) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1111e9)) (.fork (leaf 0x19623445883) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622a452889) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 53 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14c868)) (leaf 0x1de2bc5582f)) (.fork (leaf 0x1ae17c2c857) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646a899)) (.fork (leaf 0xea1cc32855) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc217c2d81f) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043e841) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b42682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a6ed2a4)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x102159) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da39471865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xf21a433829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba3646a895)) (.fork (leaf 0x108a0f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x6604c)) (.fork (leaf 0x1d62b45588b) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 57 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x283c195ca3303f50c9e3e28a770f3d0c8e5fc8855196e213a190c65f0cc2236218dc131026607e218bcb97171218c2189c6630c510c464ed89df03ed0c3e314830d88020ffc0fa41b99806282c0dc8a0e86170fbc1f581f486130fd41f981f4860f0f0c1e481f8860b42b485e426384c63c32181c2631e150c061318f0885ff098c78342fd84c63c1208fc11f1c390bee08f8e1a85f3047c70c42f7823e385a17ac11f1c29060e0c18e0e85e7060c70642f18306382a16dc1831c110b660c18e06830b06146f842cd830a37ba158c1851bd90abe0c28dea855706146f442a784c23632152c2611b150a7e1308d88853b09846c3429b84a635aa12cc2591ab50a5e12c8d5884b7096c6a6426584b6352a11ecd3d04ca08f4697429584ca34aa149cbf112f90a465f8897a851f2fc43e8428d97e21c1a145cbf10e090a265f686f6830f2fbc0c34287895a3012142c32b12da301a141cbf5014a134c091428187f607d213fc7bf10a509f660085e104f70d1c1da427790ae1eac41642758f161e3460b406980d207d2138c12717e909be7908f2304cf0d2460042639e020004781425d9be61ecc6fa425791c2238c47288e703f627444ea8c1684ab12c424b4251840a2fe2014cbf5024600a4094423b966a2fe40298c00847329e453d81f681531d140548bfc830b37941018de68307380c702818183021f2c3e68bfd030a30220c0cbf90302060c5fe87cf181108ce6f98c511be908ae70f8e21036706cc0df8bf70fea2fe208fce110422384a088cdb9022236ea005c00b1b9636e46dd822b0016097c1308dcb023e35f46c68d9f001637346d48db2845736446248d92823f36ec6dc8d73187635d2005c267023e09846c7825f1b0209746b882591ac208e4119823b04a20954115800b217642e4678400b801633fa115c22b1a19095612a8d1684a30944692423b847634d2119c2331a8908e612b8d52823f098412f825304b2096c6d18da51b22364c6c68d7d1afe35cc6ba8d6d1ab6353408f823d047234b46978d291a3a03dc68d411f9a7a34dc69c811f04c5099e6d48db684cb099468c81fd1a35099611c8d1c84c71db45fa42619b06083c6c2425f84a609746b7425384be0984129823d047234fc6a08d391a5a34bc6948d1d01e6346a130c25b1a9d097e12c8d5c84bb097412d82571aa1097612c8d5e84b7351c0018d4884b335540ff8d5684af08cc1298d42846708ec1198d328477094411d8d2284a309541288d1484ab095412b90b9216e33ba12bc00b19f909561158d0a84a708cc11e8d30846708ec1198d208477094411d8d1284a3094412990b7216a33b2129c00b19f509461158d08847b08cc11c8d1e846708ec1198d10847708ec11e90b5216633aa11ec00b19f108ee1158d06847308cc6878239047642c48578ce68477002c67a42398456340a119c233047242cc8588ce88473002c67b42339a0a08ae5f78d0080172fac67940098012328c00542258012328400542238012327c005421f80123274005421d8012323c0054007801231b40054005800a309c0034211800a3094003420f800a308c0034003800a308400340018002307c00142038002307400141ff8002306c00141fd8002306400141fb97e22fb460941f997de2fac60841f797da2fc460741f597d62fbc60641f397ba002a0f8cbd7001507be5ea800a83db2ef400541eb9776002a0f4cbb90015075e5a6800a83ab2d2c00541d3968e002a0e8ca55001507364cc80068393265c00341c7932a001a0e0c993000d06e64c88006836b263c00341ad931a001a0cfc98b000d06764c480068337261c003419992a6000a0cbc94f000506564a2800a8327250c00541918fd2001a0c7c7e7000d06363f2800683131f8c00341718fbe001a0b7c7dd000d058e3ed800682bf1f64003415d8fae001a0adc75d000d05663ac800682af1d5c00341558eaa001a0a9c753000d05463a88006829f1c9c001414d8e4a000a0a5c7210005052638f8006828f1c7400341418e36001a09dc719000d04be38b800682431c54003411d8e26001a08dc711000d04663878006822f1c3400341158dca000a089c6e30005040636f800281ef1b7400140f38db6000a078c0070db20012077c0070daa0012076c0070da60012063c0070da20012061c0070d9e0012060c0030d9a000205fc0030d96000205ec0030d8e000205dc0030d8a000205cc0030d86000205bc0090d7a002a05ac0090d76002a059c0090d72002a058c0090d6e002a057c6a9001102b633d800881571384004409389ba0022048c35f0009023e1ae8004811b0d6c002408b86aa0012040c351000901ee188800080f30c3c0004077833a001203ac199000901ce0c9800480df0644002406d831e0012035c15f000101a60ae800080cf0564000406582aa0002031c153000101860a8800080bf053c000405d829a000202dc0c10009016605e8004809702e40024043816e0012020c0b3000900e603b8000806f01bc002403380da0012018c065000900b603180048053017c002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x110201ec03f007a2ffc37a8bf6819b0ac40668dd91bb637446e78da917e604e46dc8dbf1b5a096c06ccd911b26036460240cd853e36e42a28bf31b5236b412d8d91019a364a2abc2df057d076e0ed8bf68aab30243358c0902fe06122a9c0e101ba07d22a8c4b106c512465e78490809b2fd4176804d0245153e72a885f1cad0d761ae8c0689eb13d40fa412982522fd213fcbf910ae09fa2a6ca37147e305a1dccc01076a0ee419d803303f1152e59a85499616335458144e789ce34ea14fc29f1b8511a623490808a8f11a483f4545853e371226ac4d51acd08161028d768a872ff405282ed04e5150660189671492282a29ccbfb0e6614e229fc84d17f114ee4e18bfe8a732fec47288bc8a5f4184831852f0be2302229bc5eb0bb23052298cc03095612c45ff8967142514be8308b3720c50f2e7bb83cb1ef1149e75488e91d55148e7e48a351f951486436823703f600140fc451f9dce0b8c772451d9d6e3ae47548eab1d3a31a474a451b814e028c28bc8d317f9145660284911886126a289c3470ad1017e0bf856680bb017c02e82508a230cc431a450f81c61a4c15f420d841a2fe2286c3e3092d142e24b8c7b092114265188a2d182d141e4ee89e1067113fe335827289fb2ff43a18356899f267c37889c087b71fe43ff81f685d72f4437c42e385c60bac5fe893d17e90a9616282b48537093412581f484c313342678bf50e861de212fcbf90f9210b2129c80d101e07da119c563181106162f78466830707f4375412d9012200c0fb411f889a3ed2035c06b00f607d2088cbfd0f82238c46b410f97ea09c461c812c81d73ddc1ed8f78801708cc27e811f030609647008185054a0a6c005825304be09846f08dcf1bc636446d4810f1b22373c6b180eb17e5043e6b58d7f0222364c6c88dd11b9e35cc6ba810f0ece2fd2088cd8d1af6362c6d08db30222371a14dc29b1b3636a46d842a59b520a946d98dc90016378a27ec22b1c5508ce71f8e3d09fa38b41198e2e89fb09646fe82f305f60b361158e2884b30b3427e829f1b9209641528db489fb377c14f8dc31b7236ec6ee8dd1189a373a14fc2591b5236c212dc23d1b2d096611e829b1b3908f614f84fd09fe096412d84e7047913fe26a8d6889fb08146bc44e7980213f42738bf51a721c0c69b44fd97f234e402b8d3689cf34dc02a8d3889cb3bcc0038ef489c73cbc0028f3089c3300479e8c0506ee3cfa26fcff907623fea26ec4df09ba301c82d8b2920b1137e5ff84df09ba301c82c8b2b20b5137e5fb90590b96416a26ed059085e416a234d07d08d241ea26bd09d044a427a153d0a50012429a152c29b1b420a9c102825f1af90a6e15284d709aa0a6a26bc2051af513566b18bfb1aca02245f9427384e62ff2261cbfb170e13063d888b8897f05d4109820c84132fe410b804506a108166b980a71ae901b65fc820500da082225ec20f03f112e63df8850896f291c5228c16895b00041b584ac89672f0458e8b04895b0c7418a44a997f61ec45fd8b87123a22fa251c8bf17f5127e3d888be892b40fc2c4904089272c245b08b06891f2c64584448d8faa293c4c2448b962e2c22244cbfb171222ea0aecbfb02c6057445d448597f2213c238814903f511fe601847919b2284223dcc07150e334454444799412300a23bc8b717f511c65fc842d02be213a140c3f7050111b65828cbf161911a63208457180d0206227808108a9119e1a3855e88cb298c53281f688c320a45fb445d8812301222bcb9517f511262b8857303f1034e06780d303e9111e4e789d903f5111615a82bf18d62442221ca0b180511065418c06887f40fc5619040887b28f452181fa887728f451c8a4303f610e64338c1688632c5c4ce8b04885f171c5908bfe885b212c5fc42bd85ca068c15e4429868e3002213cbf3000600d40fd810b020a30d40dc433f98120cfc2b884258ad231542b1405580aa3002211d0830ce2421220ec7c91811106e4298ca710a1104e629820a882329c453781f68817396c738412b82562fd2201ca1318050ebe27583ae872b2e741ca43f38b1e30521f7d069043e41aa1f5cc6305690d860a9836087030b741c043e59f9211947e543e1a07e41045638ac903f50f760968bf487a707ec1e7c96114250f3649a893904e1049e5fa8c37024d02a63f98b08814f029c0548bf487933e6c7d843c7a00a087480343b3a10e0eca1e2cbf505ca049a1e1cc0507f212421e0c4fb0c510ef66428630877723745fe4223844642421d9c223211d0e861d08c028763135460043af8c7e18ca127cbfd049e0ec45fd432d865a0eba1d8c8e311b90ebe4b58c06875b1314600439987322ff21d4c49318090e8e0ab81fa874310bc6388430873f2c246728b06873b40fc2ba90408447422c111908c87332ea43e488d2872f2f145f04395974a305a1c8c15b03f50e2e6438492870b1ff4585438184860aca1bfc7f3161d0da65fe88dd199223521b3c49118090d8e24a8c0486c307340fd435f87c612621aec967170a2a0a197c32f18050d6e2b28c770acd0d661de8c008113022439a8c0286af2ff45d588d286ab05fc2af42bd857a319c15b435388c6117c0fc435184122fe21a7c9191236305a1a6ca7514ee07da1a4c4eb0c690ce632f8628865728bc1954333980a12ac2498331880a101c0fa432f8372)) (q (ReplayFast.packedGroup 6 0x1ff458c8b0e89e713cc27a46a3805e03540d2802a80c705a40f0406180c6018431446a19222090c4968bfc8d3f198c31486578492091c0fa465582f216c2329c5030a0207d20ecc1d918b2076a326c213042e07e2325c63f0c69191e16e82c503460afa212c4251811115e22b8647180d19263b08562896b12d45248c028c8b0de41bd81f4833329a453581f6832f06640cb85d2850b0a144b48bfe8a433f547eb83e51f7a3e7c7d4451f97e6042c61a810489cf3024335817d0abd0a5e14b8fbe89cb3e947dc44e39ea23d9a270cf511ed9137627284e089b73abc76144d79d5e3b2217ece831d310b6616c8e7085eb38cc72642db9c66391a14bc2970caa3e9a14bc26f0ca63e52137c26f0a3e3dfa137c26f09c63da2137c26f052e0b6c17e8f1684df09bc7a9429785ea0a5c3268eda85eb0bd43258ec485eb0bd43248eb085eb0bd43228e9a85eb0bd42738e8485eb0b6426e8e7285b308ac17a8e5c845708ac16c8e4884570aac1158e3480fb07fc0678083048201f226ac865045e1482112c91b044a291c5968b9117b112065db898288d32f4443c426589b6120211ec23d1b7e099426b8dd6855708f415584d51b810fbe1f7846889bf137c32b469ba07a413234cd03b20991a2e81e904a8d0b40ec8254683a03640aa33fcfe9060119f67e28fda8cf73f1c7ec46799f8a3f6233bcf9b1f6519d67b98f888ce73dd47c5466f85f23d72131cecf04c519a676882628ccb3a9c75d46619d4a3aea17dcea71d79002e0058e6885e7002c733423d85e608f46cc42f39b2a36ba153d093054d0b368499098819b03347284295819a393a005c0cd0016394a12cc2951c6d033633082cd05f60bcc06682591bfd198614a8e3a8cb70a5471c42a7a12e0a9a111d089044511a683c84688caf41dc2344547a0ea151a1f7d05707dd137e82a83ee8607414418143019fee0c0217fcff505fd0f1e7f983c709be3ffa1e3c3c7201519567c886539ef6147e7b284e384de3d3a17ccf1f05f10bde78e82f685e33c6417844e19e2a0b6a137c2fd09c2138c789826f1e49138e2718f3289c313847a042639dc6098a157cee1055d0a7676e829c89cb3b6414b42fd8c9a0bf42728ed70a3e3ba2272c4e51ded1936760864b9d5a192674b86459d02139e73784dd9cb20bd672282d9845638c2155cdd504c908ae26b822b05ea0b646fb8dd3055508ae1158e2289af36f426acd951b5508166948204860b349c10242a7860a0a9c26b90a2854f0a9c8554305860a135426b90a089ab0a9c85443ef87de419c26e905e87df0fbc83743038606419426e905c86070fbc83643018602137c8014301878e403a17fc2ff09be400217fc3c720190be617c82ff04de3cb217fc4e31e750be62708f4885ef0bdc17c826f1e550be62718f3885ef13847a342f185e20bdc1378f2885ef138c79b42f189c23d1216dc2db05e209bc79342f189c63cd216dc4e11e85098e13182db0a3e3bc216dc4e51dfd0abe18182af0a3e3bba157c4e51df90a76180829d0a3e3bb214ec4e51df50a5e17f82970a3e3baa14bc4e51df10a5614a82f9019a37ec17842958456389a132c26505ee0b6c1578df884cb08ac7124205853a081426a829704ca0a5427346438f6a2fea320c03d17e518b653587a9111e1682311cfef050e3fb221cca31145a10e4195443b948210ea187c65d061d18660d882a48a63129c2984617894e300c5c2853089732fe442b84b88c2b08945e08bd88a27302432e85128c272c2c2f88c0082c3080c277816702c115a60ff80c5013e01f2214cb3518122cec21485688c2307fc051807c8c1f07fc04183e900f9183610181b702f605821cbc009072d093e121824e8c172c545978b0884ef09dc5fb432784060c9a229c04100b6114a29ec2b518ba0ae2047cbfb118232a445f408b980e022c047853c8c1318cc633862c824f049c0954607909e2fe2302c85517f1157e2af8c088c07236c5fe460191ae2ff22ffc8bd17f517f645d8bfa8bf723645fe45f991aa2ff2003c007128d17b64288bf88bd3214c5fc45e7905e2fda215c42b1805179600089548bbf2a1460345d7955e30222eac0051335174e5568c088ba32ad460445cf844a1ab2083c10717e5126e24d8c04893312646024497892e30122e6c20f0ebd17265088c028b8f283460141878302061a18ac001062916fe5078c02843b087452b45b993922ffa2d9c9c717fd16c61018160886710cc60145af84221faa2d3c1ff00f9042e0858bf28207040c5f94105820a2fca084c10917e50e1e1c38bfe805707f4015420b84162fe22b0c561181116962b48c088acf159c60445658aca302210fc21f0c19081e1038bf883c7078c5fb41dd83ba2fda038c00300e107660ec8bf683bf077c5fb41e183c22fda147c181051d1686101879e84f309e45fe43b7876e30021c7c38f17fd0e361c68bfe87130e245ff459f950e301a2ceca89180d166e4158bf68b3320945fb4597905a2fda2cac9bf17fd163e4138bf68b1b2a2c603458b93822ffa2c4c9c517fd0efe1df8c00876b0ed4600458180122f822bec8b917f515ee5408c06824b04945fa412382462fd22bbc77f17e9158e0ff872c8abb1de45fa455b8f022fd22acc77b17e9151600486b4856315dc2be8c14853f2ff4471836884b72fdc3f98b1f105500fe6038b2708ae) (q (ReplayFast.packedGroup 6 0x2660284a71806052c0048b8917f500266008bfd180a12ac5ff84b5094e300c25784a10296035c039809100122fe436a8153056a0ae4262836704ca30241a3865d17f62ff42558bff096a129c60186d9180e02b400185d706e62ff42558bff096a129c60186d9180e02b425784a101ae04842f8848509261bdc58d8b1317ee01fc0c54357898a1db41b342658ea22fe20c5c1ab0ed9061e390859a82a70b2c162871a824330242af85a503021dcc27e8bf481db2fe412f87c90e8901fe0018bfd17fe12d403f80a706ae17ec0c088e711c208cc3b98bf501da048203fc5a701ea01fc22485a504660eac0c084fd025503b65268a4b182d02b65fc800317562ea460484c5068e19b4227845900861124119842903021d1421640098db2301c0768bff0a7a0b2c16282c30e3a2fec5fb8731163e1bdc2ff861513aa27444708257072a00245e28b7914da30242f7856d0a25024660280d7098a0d9c384407398022ff460284ab17fe12d4253814b01ae1e343ae853d056a2fe40a98b35181217c45fd8c0917f212ac5ff84a1094e01cc6048bfd0dba238c5d584c5068e1e2a039c6d1098a0d1c32e8bfd1806113c22c855f0b4a0da4021806500e6061c056809111ca062a0a9c78d180a035c25584a717fe12d45fe875d0a7a2fe436a82b51802300c0a58bfb02a63014262836706e61e4a0a9c6dd02a61b440fd896103721314201873506ce28f40e385b9163e2fdc0d5876d0b4e029c1cc87951811062e0c581fb04ca28f423e47979cfe3a1a3cac3470cba11623c9cb5d16b22c0a14fc29f17f91d765fd875d0d591e366008c0501ae13141b387088f1719b41b447838d5a2fea0a9c15502a51e0653c8774887b3f2421e8fca82ab056c0aa85be82c717ec0b185168eff2c7c58244a397f61eac48c84a28efb100c0ab84428ef7301c530877992ce2c5c0c4429f8f7a0a7a3bac95b0bc91dce16b82e90ad91dc616582c517ee2c7c13b476d86ea0dc40fa476b847e09040fa4769858a068c15b475f97f61d76471874c8eb73c3c1968f108e1b3fb425a8fee8adf3c3c1428f1082bb2fec5fc81b1038a2fdc0fa8857000217a43db815c8adb15bc2b646d1894e12d4197456392ce2a321aecc0714c22c5c3d7835c833f2eac3a184fd02c617ea0a5cc0501ae067c0a58c0501ae3004262870c829718a4315865d0cc630245fe8bb318021c14262836706ea0dc45fd84570eb62fec2558bff096a129c60180d70a7a052c07d871d0ac6029c39e86d08eb72fe436a87518f922cd412f8745823617a22ebc44f08b2029c021851708920604119442591c21d121b0c4251811067e60280d718021c1426284ab094e0d9c5ff837506e21c2425a869f0c5218ac5fe865d0ea22fec6048bfd18062ffc22b86c50d5a14f45fc87c9166a180c28b88e503f6067c4b085d706c2100a356cc0317fe0b2c16286ad17ee07ec58f875992c216e40e384028eaf32942d9415382a617ea1e7ca3d079d067e4b0819f0805054e601873302a616fa362cbfd11c61b123aac7b117ed127e1628bf70596127c5fd415d82ba1d4e39881f68ea319745d98c088e9f0224081474d97f60b2c16284a30f562fda3a5c5a103ed10961a284248e8f1d1c5fa474983ee1e8c2d0474785ca048a3a2c8e7182d1cbe7d6872d9f823f52395c07f0b4d121607680c3023a1212394cf0f06523c42393c1bd05651a8e5738ae30c0d014602886a28e4b301406b84ab07520dbc1b5829a8e47129c1d4412f8b1e04bc2cb414f87b62c120a5c53d05960b1438e8bf703fe053c0a581f50afa06dc3d983810b62060428b425b84b61c8665884608e3f2cd412f471d97fe0b2c1628bf70de62c7c37b813b0292256c1ed84608e372fdc3798b1f10b61182090cbf917ea1bfc09085588e33409c38bd037208d1c5626685148e27137c18182230a8e0b341d982a68adb15b460a42bd858a0af2127c24317fa1b74656824e8e2323940fd46e78dce3022387c2e718291c361b3870986ea0dc414d4707963e1fcc59a8b068e0b301424b8c7d07511be67438e9c8def2ffc3798b1f0deb14ec66685888ac71cc42b146eb8366166a374c73314291b9e2b685db0acd1b9600081f68dc7301406b84a7092d062622081890b191b861598c5b05711b7e379853b04eb052423041418dde060a090cbf90dfe2ffc0908141028e181c29d8b3116722c6c13a46dd97fa1ef447186028db706440b786028db32ffc58b83d392ce04ee2c5813b0b710cbe601832f06561ccc1e946d7980e2c5c52c86cc849f090c1278bfc8dab1fcc40582a517ed1b4e60389670f6200fa169c2c305a60ae2127c7bd049d1b465fa80e305ca04a222bcb9708ae300a367c57d02aa128a366cc070d4a1ada355c6ab17f91b2e6018b930a811b2606880d503e90ca6142832918051b1e06880d50ca51b163e086028d8729e411c825303050da62af844f0302029c1b446c184861a9a35fcb13161910ce5fb81dd189e078a192cc03064a117c21946bd8ff61fdc0fb46bb89de13b40fa45058a0a29cc60446b9871231bc1c646b7980e16342ce89630f5e07ea0e0c59d0382110235ac7af0bf91ace52e8a5f03ed1ac64ae85e48d5f24543fe89108d5b300c39985ff02b616fa355c73711ca1aa61dd8cb90bf51a9e06b86468d4b2afc56081fa88272fe4209835089eb) (ReplayFast.packedGroup 6 0xfc660284a707e21c120e3c5b90276071a3abcbff12ce2c5c2dc86d9038f071c0fd42458eae09145fe477b97ea04c404d81288097040c02581048e47090c189423787c6035c2628722845f395472b822f046e07e2389c4d3014a113a119c1810f9208ca386c135026e305233fcbf70f622c642c7460f8146183a02bc05718010aae10282ab0e4e36e201fcc0712ba00fa337cbf902ea084c105452f842207ea21dc66f0a5e10ea337cc070a5e40e434d877b0e25196e29787128c47188c33f43c78c460f1a12ec25d0cb513762b784dc85e315bc17842f78ade0bda14ac56f0cdd09be12e829484b3097412c40cd84ba03320b8c17104ba15bc1378f9285b309740b882d8845709740b8822a855709740b882aa840b09740b88204852f09742b78171052d137e29784de87df14bc1f743038a5e0c0a341c70d0d050bfe31182fe8603188c7f583008f3f1c3480b432d8e1a4062142c285065a300a0e2c1b7037607d20e1c1c3038a07d23cec51d1cfa3a1a3cdc8fd11f207ea3ccc5c7199a16fa3cac9e313ca07da3c6cbf5019604a23c5cb35181102260448bfa8f0f1a745e5853c86df0dac1b781f48a1b3014253850c8f0b06ac152478397fa2ea43e486028a17142c60240d981b22fca0dec1bd05ba0aea3bdd047209210fc81890348ed30b7c06482b88ebb05c412e822b08160b642a78e428ddb1bec37681828eb70f2c7b58f4b1ea90d7e60284a706bd1d662fc8cc30a2d08f6496889504791d5e4428bfa8eab2c7c0a74751980a126c38283710d911616561858518111d36255838b87160d8a3a4cb17161914ee48a8bfa85e7257c220400b84ba0bcc3a48e410e5214ec0054749852a002a394c14b1c591c368088505202509766f9870d1be637d4394825d17f51ca60b58bf68e1b301c3218df48a5f14bc600417182e22fca2b7c56f18061ca43ad8bfe8c472fcc311870d17fd14ee12c80cc805703240d7802a836b2ffc37884cf036a14ea3a2c2cb031615f22bbcc0501ae15da39acc030e66290c23c440f882a103c0814185830a3022395cad315a207ea192c1bd037e2c12031c21300c50af606482bc810f021c19281f88be72ea45368b788bc717cc2f18b0c8e4f374409c8dce8a8315042e84723894e127238fcc070f5e1c764ae84408e370d1c26284588dcb300c3ac8bfe8da31c7c5fc46b797ee216c12dc7f304b500ae027802a805f2eac5da8632805700bc01545778e4630122aec0f701e6157208cc5770232157235acc0717fe07ec35b8963039216e2356c5e30b591a8e5fd88e30d6918d6594842f180d185658d86148c2f14ec0da858a8c0f2fdc3f98276864f07dc09687b7064d175e1a18314812f025c3954541835a174a27ec64f095318dc31a44938f0e1e1460b4489980a0dcc242c4c50a2911f63ab85b887a30f440fc44758cbe18d213bcbf710ae1eac13b8ca50bcd025604a872a88c70b743934009980a035c00487051801114e42b81fa887740e434d87130747411c824839d205e40d21d0c73d0259089e72a82271cad0e5660481750ae60d6a1b4c1810c050d5e5fd88e50e6609d2182c919118509d65fd85fd196217fa11ec73d0a2d08166d4823c837300f4081418b858a1d545fd4171860a00f4102415d97ee068c0424031820e040c229803103f1054e08380310205021e601808708c60e820a5ce550436395a048cfc908ea3f2a042cbf703f2193401a843280ff2fdc6038b1917ee2fec6038a6109521ec447281c1025e07ea004c14b180a035c2538c030012300403f84c506ce02145c48bfa810b035c25584a717fe12d40488bf90daa05c41b984c51806054c15a82b905be2fd40ae8a6d166a152c1cf8bc517822c7c5898bf703561db430880a3010a16fc0dc827517f62fe42538c0303160d5a13ac27517f2290c21d836903f509d6331845482bb12ac2538bff096a035c0488bf90daa05c40a984c518120574335834709562ffc25a84a71806301c13a86d90c2e150422c8a3d07450da637f86a286af10e4303434b8cd60d1c2278c8d08b5054e5ff81530f0505c62538c0302e22e245fd4171894e300c06b84ab17fe12d40488bf906ae0ad40b8815d0ef505c65fc80d7166a1efc13f85e917ee06340b881ab0eda18441a58bfa86af1dc45fd415d98120d1c33580d70956129c5ff84b501222fe426282d3095e128415c82e10ada10a40908269089e05745fd4091980602445c48bfa86970224244432784721d2213ac4ab17fe12d42538c03180e1dec36c832b0c2d08fe5fc87bf0ba2063c2f4418b974e2fe42538c0309562ffc37f87010da21efc2f4818f031a05c455c8489064e25e43a9415d81ae0ae417084ab094e2ffc25a809117f21b541698c03095e1284604865f0316302432f80d705720b7c5fa82e1056a12ac2538bff096a02445fc86d505a6300c25784a10dfe1c04368877b0ada08fc6048bf90daa18640e185a317ee057442b81ff0bd208e40c087b70aca07dc1a58774847f0e7c58f8bf7035e06ac090818104d217a40c6817109121cd439885a7047207d42d086e4831711c421686d103021b64090856d180d0486604823318ea159a048cc0317fe14f416e876905960acc5fb8bfb037e2c7c04886ad015b1bcc13a86f681232fec5fb82cb0e9a1eac0c6859680ff301406b823f04820d5a039d0232069)))) (q (q (ReplayFast.packedGroup 6 0x2c7c05444db900e152a1f4c4db09b901f605183e900f9214616f81b1058a032434882be837b1a5c0de484f980a13340658362909b301426680cb0931117622e83669097198c2a142ab81b20aaa423c5e51edd211660284a71087032c24b483f92163afa41ec99d133e07da41dc1f5106f028c22747b7980e2c5c2c64713992a18ba20bc41708b11a6e443888903ed19a659a8a591611126e602849b18961262320cc090ca60d1c3db460d8ca618322d0c80d0b4110ee2378a3d087518d61a3866b0e25187e14e8eb31d8d14be313861f0569076e2d9864103b505f60be8160853b0f1c14e44dd878e1372157c3c7055d10fe1e3866884c70f1c1314171878e05c221dc52f03f110be31a842f17fd0cde19b8314865b40bc604832d206e10ec34d90230cb6407c21f90468c7b0b7415946398c7218f410a473797fa24d43e487370eb1177e2ef81c1032207ea41ac17f0ad5010e22c8043089d20ce5fa80530e8d1f5e53287e68f2f3adc28e85270f2d16165fa8053021d055e0ab8a0313fe071a2c1c5830b0a07e23cdc79b17f5118e5fc87bf10c217a20dec1bd1882118a3a5c12f0fae165a1e8d03f20822b243a540eb9eee3de407583d08c872e1432145e78bce32942cb416b82d62fea13cc76917e901be5fe82df04f201bc139482f81922fd212fc70104bd0f760df8380813302641ee482d911e22440fb44479eee111c7bc482b8f56238c42b85ae905330042f7882780a60ed2412c7c70b4117ce44185f28b97172c604482383021f0c3e38bf9181217bc2af45cb8bde0d52217c42f0b96301c58c8bf690430294264844e878f3b541688ed2819b0f1c066881f1c9503360668e62903f395472b8e4318c239023cccf8f07fa3e323a5d03f0f3241021cbc397180115f65fd8b870af906660cc874a9037301c3d889670af63374220478f926a206a3c4c7890f1e07ea40ecbf7122a19fa1aacc090cbe0d522efcc070bbe333c2ce42198ec21d8c0fb42158432085460a481b81c62fd240ccbfb1712220c13a4817981206142f78347102732442b0481185361f7c2d848099f5a411c7e090371faa1fb43e043eb81ae0b14143c3eb056d015e1438bfe80ab015c02a8bf48ba730243e48b350ba51fa611d825087fb0ff4602479f8f2a02fa12fcbf9126a097a332cc090cba14140c2414f9632053a17dc66505f63aa47558ea11d2a31a47494765980e2e1c220468384861da22fbc011002e0a041a084c5089d15be3b0876304710c067bb8f790796275c5ff407f85a201fa178c3010d050a7614e82f084df09bc73143c7819a3992196c32d20510be61e38fcd1fc50bde17b856f05f23d7a2f8c2f71eb5179617b8f58878f0f1c3cf42ff9fce0bfa073c0e70fd10e5e1cb8c09166a17dc5fc43978be23002168c39705a22fca1cbcbf7123a2fea072c0e50eca2fd205fc0bf0bc908fe11f8c08849f0914127432993ba0ca2165cb39072d018e0318bf683170b14165818b0b2d201659a8c0918020d1c2f8855e90033014262836509311fde16282cb0316163a0cfc19f17f91e064ce87808f4f1314600472598ce1c9236ac8070da91b0634986c08c9322243988648899f133c5ff405f9812197c02f47998b261e9a37ac799180513b612080e707f6184211ec23d17f912b637a8bfe868b13b41fb834509591e9644387a50fee168235cc6b917fd0bd612e82f48fff0f8c38d47fb85c60b7c3acc75917f91fe64b38b170b15170607184968b7717042dd8c148feb259c5c98a148fe3259c5ff47ed9fca0bfa3f5c50514da18aa238cbf9166a11c2074c0e905351f864ee87e08fd303a40fa47e78f5216823f2c54103f51f8e349862e84cb25dc13281fa8c132ec43048c088fc308e41944475848611d2194cb8911060ca23efc4f709f207d21bbcbfb06ee15f223bc477180d18265da8bab0c1213aa381c4cd0939188e5fa8129185e04aa1ecc6230d050f561a38c0885b30f541ec8c14829708ac16c840b0296390202bc0570e062fe21eecbf5025230c41ee47dd9fa21f6e3cf8fe1078d08a672a82291cad0f165fa80530789114e42d84528fb324b448847d7831e07ea1eccf7707b23de22f2c46512be17921eacf791eee0f5460043d987b230022eecc150bba08641a847d58c56322431846958d2a30123e9c5fb196a180222bc45717f505de604857302ee04823e8c1ab035e07d223bc7b1163211021bbccc308ed05161bb8c00827f15b409f81450891023604681f88f9f2ff474985271d3a3aca155cbf31b520aaa38cc303065a1c6225fc4bf17f10e5e49f83968f9b2fe442b87bd0bd11f2e5988b390a110ac609a813705620c6a28eceb90a3a3a4c74e47b397f62e24399847685770aec62082b2892b036c3e243f3a07e410424a83f2846b3aa43cd8eaa83bb2fdc16281dc846308c411a8c1482d705ac3d98bf68f8b02842d347a78aea164460481f9158e1e9a3e0c32d204d160e2c18ac3181104960918c3f02490ca65d58b78850b0ca41428bfe824f24b428b4047808e049a044c08917e51eee4458b8916f11ee6001846f03f11ede0bd855e8f6b2e242be47a7800607ea3d1c9790bc908365fc820b185e08323d0cb170d691c7660381f703321c72261c4c317f5190e52d8ba716f1130e44584c2808309c4020812282d705ac3218c0680531dec014808103f1) (ReplayFast.packedGroup 6 0xf0a408c1fb06561732320c013001e19023cfc017002620421d6c3ad180918366028c67121910fe12580130c190bde05e80c10f3d0b3621f82f6852b10fc14a426384c60a52111c2230599102e449840a9133224c7d7489591263eb2137c26f113103360668898855f3b3415746719cc22252336c66d18122ecc3388bfc927724ec60245c38b8630120aac155180517fe13a85fe864f20b419346a1848a1a823c6c78d1809249e4a38c04811b0234602491f924e3012428c91f1805110e2218c0281bb03745fa47ad8f5a2fda425c84b17f91ab61218850817f02f405f45b589d2069c2da86ac90a7214c60248d191a2301234fc4f90d3d0b3e34082ce8ebb297c3ae47d790fe1f5a1adc35b18111e064f187808523099c148428d80aa0a32145c05505150a4e1338292929330141fc848506ea252249cc4a70d95211620889388f1b0fb442245578486155a37ecbf50e1a1e32023cbf50266011a093c7c7024d050637e814084cb30245d8826492930dc4035494787da129c382412797fa1d0c0934335866a0c52026c04d0cad02361fc808c823324b408c4945834a06840fa485386ca12ac429884f9916213a488c69301ae24ec15f484390fa2442404cc0507f2210a26bceb309ad175619586a50baa07ea32dc6851f0a196c44988089287090c16f850e928323d40fd493f980e2c5c4b384408b2b16cc66a859491933f54464493d8c7e1f52132c23f04c910e643584388fd72964603863f06121faa49dc69304961c2419885148e2f1a1438b4939907a174c0fb492985be090c37045d592ee25942ea472f97fa2ec43a189350f921d620f0c8930e5e1fb20efc1e11852077a44dcf831135249e1b28484893b1a4c24e48d187f21a4c46845578fa2155a492c15b1429175e3358347098a175c1b8883a806f00dc22c474d8e9a3012049c0930ee5247e3998a430de9170e3b688dc859f170c31d82ce8b9f0b9415f42cf895e0b3c2e748678342219a324c73d0c912476053831b02511dd64068253107a1dd248bc6ab0d8a07ea1d6c145075924362628709078524165d98ba911d70fe4389459191d62fd225ed03f20820f842c985910979240e58b86689203029c1dd4125824a2fd2463c7d105691a7e0d088c680d70fe442a869f049201aa47ec2430d261c4a421c4c910851276262836509390b0616082be91a3234460248fb8fbe21723aec87f0eb923e606b82a4900705142428c0088e7200c5fa446b88d611cc60a4143828604fa015c375005508ce119842c91e704b42a448f19d960aba1d6c3ad078502362648498806f010c01b808c91df397c44a483b850220ea2ebc3470502175c41d4837880220da476cf81113523ae17682828e9b0d943a648e9828a237660283f9090b121460248db807a00ec2c54145828a301246ccb0919822c321c7cb1714b20e3c6608b0891af07fc41e48d58aa61f12464c7ed11910f1e1e38e8891a70f1c17e43019eee3de418089d3182d10ee7e48fcb012210ea468c4c901c6142a21dca430875233e7c0889b1f51110e5c284428f6f259c3db47e581da1f9214ecec7053923361e38e891d3901be052806e871b0e345ff48cb86820c521c7ca590e910e361c78c2d07191f9611f87e481bb0374050812291931a143e087178e2e196a1c5c38b18091f9e34d86ce8f5b215c3d6859a8ebb1f1c3f346238136188a2ffc5ff0bfa0b443ae48b792ce2c5c45b46d78dae301a463c24710cd1b5e5c986d68be72e242f9449d87f212ac06b849c824b029409248c586620d9a460c4ab162e2e4c36585310e6220f40ab48bf83ee1cfe39f8648917b301c45dc967162e2e4c22048b994da2f2c5d387ba916f1ebc54645d392b61e8a0aacbfb0e66055413a426598122ec45fc82650ba522d643f888103ed22ce51986f4870f2ffc25583869153259454648a3824a2fd244fc6e503f513065fd8b9309812276071842286270fe4189487992ce11e21bbc37717f5200e386810e86ef2e4c3d883768faf200c3e187d690cb0a6c314446f812207e47e4846f1f95190e4ee86428f7329342c047999f923f2c04887b90879110e4b384428ca31944254475d82d607822a3c87918110ece2a383b28b0718dc31d8c148847160c602432d87f212220a5c4230659036643280d9029519de43280d90eb9196e211865a88171e6433b43c98f320f22115c0d90455081606c8204878f2194205400b90ca002c73c8e90852f1e6443280d9078e0a5a111c42304450ece21183b291371e647cb489990ca39da44ac8651ce9224e3cc8f98911b18dc3278632911318cc632862a910b133407183668e23238c388487b82ce16c243ccbb10ba5160e26483c282e321943cc80d91ec605c2107c583041e1caa43acb190ffa2c12439c5830ac121c63d4876490df29b42a546af8df6050226bc4d7053915ae58b8a611609016e496887d0d5d00ce02d8033011914ae18386b889a313442a241e38a5615aa03bc6f303f501d603b807503c5108e211886f1812420c5d990848847108c5fe486fa10619b4842451d9d461472436c1810cda2aac0904869980a05140728367098a3002405c80b03522fe2433c1670ca9219673582451cd91e765fe8e951d421e7242ec63f07da18aa42ccc0501ae12ac1d4485587f2198c389c7130c51214e60284ab109913763e090368153)) (q (ReplayFast.packedGroup 6 0x5da0c5cb1903151d965fc8b3504fd1c0e3e882a48d7b1d94603462b8c5618ba33bc18102fe145a2c7cbf70d7a163a11ccbcb04721dfa13ec66b1075084e1f6870282d32fdc0b4821303bd06760ce827c81b319dc06c8bf684df09bc72a80cd04b238bc7168c5f1cad21de5fc8bf7043621da144cbf3007a0a223bbc4ab0eed23064608c0292232444602498b86ca262a4c3c98717ed17262e48c02832f32fc0cb48c7817626420c6c18d17ed20064008c048dbf1b7c5fb48b79916231a3c5cb93116d13c6278850509d61e2c054453b935e3012261c53b09851fbe1b987ee8db705bc36d48358bde20d20b2c00f02c91b2e3658bf292cb259460348b39166300a4b5c96b1805174e4ed85d29173277445c49ad872e2cfa1dec3bd0c511f4e3e98bfc87eb0fd44d640cf88020934067809692972ff44a5860282470b8c091455b8ab62fd2028c37500a11cfe4ef873e887f003c21f44518cd611424dbcc090962017a35fcb2f0d7d256601e81028acb0dc41ba876b06e21db43e8817c877f2c7c3f9839e80f72984236406980f6009c034402d877e00b41da41d983b22fda1acc30718020d6461983be86a330242d28c570ac9082634b8958833b0dcc600414380920d4209fcbf905ca082209ec13f028604f4224419b833606742c44885980a1a5c1b988848857300c253808308551e5e3cb8b06936b19044d9cc59040d26be253884c892b020c24a479d980217bc029879d105121d65308874935b020c2b444c38112130a47ec3f911f909f660084c504f926ae5fe842510fa1aa23bfc7fd0efd13062608bfa910b2214602446d962e11b24cacc0501ae249a4bac68f18090cf6604833d03f11ed604487b517f51d963d8876482632fd40988974904f300426988268a872ff4496875885db2fd45fe80a505da150c014479d98f20eda3cbcce11609095e4ca89cb04ad105e743879d1d461e5a206c40d082d015e524805688b719ac22d49a997ea07d42a9804f0081269e6008347098a20a4050876c934b1314021c34700851ede3db8c068fdf05141b2856b17fd09de5fb87ef04ed1c0e253870293472c64582483397ea13340718832833f2ff4496819e9343022404186f4919310ec464499ba05e2a7481847779492129c3be47538f521d4a311cbf50262188a0efc1df17ed12c628284eb127d0f5e1eb821e845f12c45f9422797f61cc41bb405b80b6068c5fb42219caa395c1178bf70a9e2fe411382208247029c3bb81228a872ff40b98542933306d40fd43a9875230124cbc83d017e07da4c7c98f06e6301240dc81b180d265621289cd04ad264e5ff8b270b150cf6224833d0b4913fe5fe817f09fd2116188884493230d34412464185c61902421c92d1085263e602868f11ba2fca400c4ab0d9220021d0c3f7074109ce0518272931b0f2433c498b89560cc438146db8322252c36d43a98d920ea2260c7310981165e48a87b10b2d1c3e16a870e8dbf1b7c5ff49898de212b23d1ca5d0f45261e6038bfb06ee1ec45c9873308f607043a5459b90b6166a4c2cb89065d0f4e1e98bfe93071d2c546481b9726206a0c6cbfb0f56165c0c6808e90c71eac431420f825e083a45fc74b0b39206e6038b27103520d633588348ab7156c6578558906b0d1c41a4221844207e23cfca61088105960b2816d0f3d190e44586428b930cbc19585c8908314a42d246b3862222fa23ec47d17fd19060c0884104a1161e2c3821e8bf31ca447744378bf218046638bfc886b10d421b83b489a3196426845f797261aca139cbfd0cbe05fc139459198121974320409997ea04c404c438397ea014c3318591014a17dc2a942af9d660aba093cbfd1762049a1bec37d07060ea20f0c5e50f823dbc0f046a98d522ff24c0c9e513c6094c4be497b93ca278c129897a8fc32f2c3f0497f848a1b824becb6916ca2c0a4bdcb6916ca1522042c01b0032007404248cb8976125a12fc25f17f11fc634b8c048b171fc42c542a9855218322a0cc0914da0e62076cbf917fa30243e480ed0a2e150430147838c1a1b821d0c3711195065e5fe893518121f240cb83a10a2d0e665fe8c0917522fe43e483990f0603b42a0c1510a8125e6250856c81cf301428f80e7112521ae255880081cf140c073478f85c61e3c37040e98d26197447580e90c19122e41e848a8ba30cac43585088a8317442a086db03f525de306851e92eb026c09549738536173a4b8c245111618a24b7c457171222224b6cbfd125621f43e7496b972622ca4b4cbf512722022459c73311651df63be81c70805227644e8c048b9f03242e74965964a2aec2c6470381961c0a4acc1b107d5255e2f88f6e83c33e140f042ff9fa60bfa2b4c2490ad11f3e5fe87bd11c61f3a3e2c30d0f891ba651986e8929732b41dd46b383ee1acc3d48440857f0a6c16282be90c721f4388808e8d471a8c19540c597ea03144a547a392be1e8a153c87d0e22230a111c223054d20de33188368f9f0eec65686dc853b1f3c14e486190c2218c60b49558e661cec2e6462b993218aa2e7c2c50346173a4a9c20505b525467c28894918f101420380e7118d147e1fc851e929f0cc419c494d813e169a365c03b0956040a28fc65d0c51042e08581050a3e0224365494b814204aa29fc0550a7d251e7e18fd4921b011422445c999521722449cc05098a) (q (ReplayFast.packedGroup 6 0x12bc4bc430b981217bc2c84305926a1d0c3ac42b19d423ada149c7bd105506461b98190851f094c41e856a84e701540a28347098a17bc1da42698cda245a112cb190709085e6038b850f6d07ce6008343105107c60f88bf882c72ff4496874302c507c62f7825083db197c1de4191828a0d940c841eb8b1a32cc2cf41e9901a1d720eecbaf12662ccc3dc41d5872e1fa20e8cc0106ca0d620e6c807166a2c0a0e5c63f020506f65f980d71809050e5fc8217028506e618f83a083670c6419a419986320cda0c8c38f17fd062e5fd89150981061e15885790afe1c320bcc7a1180d056e5fa83fd110905460fc864d006a07720a7c27317f905260a289ae82171ec42c7410797fa05e442541038cba0d22047c65d078100e630181510a2d009e3368ba70e2500965ff8967029e1ec45c38a61151a023c122888b110622444478bfd107a2fcc0cc8025036600945c387b1029e2ffc4b38a61151a023c122888b1122223c4418bfd03322fcc41e8267035a30140a480270206222c448888f107a009c0a48bf311062ff41228967170e1ec45308a8d029e00f437986f1105a21140008c01020e015c523870500720b44162874b1166249a01cc7b1127e259c5468c090aea2fcc01e82870a7a06e420781d517f200e44b5810916121c0c3e589190e95041e5c38a610f6224fc4b38a8d181215d4013814917e6053c0e686e903f606440c7818b050e14f415c8769021607545fc82e317ea2c24083815b0f95041e3fa85310e9d040e4c984ad0fee015c143853d0ed22fe45fa8103039619fc0c387ad114a22844598a330e7217343c48107082a07a2081c88317fa09144458bf30fee1da45fa82b905c614f45fc805712ce2e1c3d88a61151a06b4447814f02161d3c0de81030a7a2fe45f9800118021c14207803912d61c0c0c341bd905a1c040de818f10b6114c19587890e7217342ac8a4d03a106f60d683230c0a0a4c0b7848d051d06ce4cb81fd0de2133c25687f700ae291c0e48c050292009c15a853d17f2300438281b304121e140e58b09061625ac08484530f96246441841b3830e0f8c459415b92321e440034025980a2e1c3d8814f17fe259c5308a8d011e09144458891111e220c5fe819917e620f449f814903662fe401381eb17fe023c4458891111e20f44b3824511062ff40cc802717e606cc0a4802500020fdc41684cf00ae07a2012c967170e1ec45308a8d035a099c5fc8149127e053c0de802511f20ad4168815b130507ae4cb86f1099e1fdc02b828705720e2c2d58669181230041a38371004907a63828c00804f1a5c34e856a804b0b8c5fc8a6112ce00943b286690eee16ac1c54025981215d433581d516120e5c2148c010ac2019c262826904fa113c2288027004a10d20eacc0909d2168c1a841bd82922e1c3d8814f05721b84168877100ee056e39987b302b61bd43d3850c8367222c0a48891111e20f44418bfd048a259c5c387b114c22a340a782dd037a2c242b5869d0f0e18f43fb86f1105a265c0008a93038a302405184fe83332fcc3f981b317f20b7415d8c050d25023e0478c050d2605241d6419387da192a0a4c0d717e5023e5ff8b8717e607ac0cc8057148e29140f98bff033230145228a4700ae2e1c0a78bf303d607c44b387b114c22a344d881d5044a0524600808f03da095c25b8bfd032620c42cc87fd10161a4c1f5408f980a29840a787b1170e07a43d88919011d07a660b81e916f22f2c34e8705093e101c20286270a5e1c0c375422592ce1ec454681d50392074411287b10e6617f2112c1fb159e128c25b41f3895a1bdc0f98c05170e053c5f981eb03e2259c3d88a61151a07b40c88225032200f40f58a61029e1ec40c988f5032a07ec0d686b1060a13041ed430583161d3c2be4225982e2b2c0e9871103f62ff4399815b0dea1a4c5f9803d0e8a06e420784c30f6a15dc14388150b560e7a0f9c03d0f62127c3a785fc83a307540e481ed0322250425b4199970e053c5ff8bf303d607c44b387b114c22a3436c858b08fa07240cc819103f61ccc492419992ce2e1c3d88a61151a053c0cc808917e607cc11281d10a623012112c49f037107ce5c381cd12ce1ec45308a8d0392053c0cc873303f62b3c0ea8c1712ce2e1c3d88a61151a072425181fa83e329845e28b79174a07cc5fe874909ea2c3c1bf897507ba2fe20f5c0d71809073611281f10c2906660ea8a15118607ac0e8834e829f1ec45c389e507fa278c60287f114c22c641ed89bd0966053c5848b630d3a2f145f980d708fe2ffc4b38a8d03a6300426283f104aa1b6423e84cf039206640b781fb0e6611e40e683050a9911fe1fe87f1137a278c4f28a61029e301434e8bf3123e30021c8c17b06b50736546847f039a0e424decc05028a300434988dd17e51fc65f987f107fa1224600407797ee01dc0c349bb93ba0fc460149558e220cac4aa81fa8ba729bc2e947d9980a0fe43924645912e1f6205bc68909a102d605b80b50a6e1342279c1af07d5061e5fb87f308a6061a15bc2e312560ada20ecbfd0cda197420e875886f7092c43d437986f60de42798644808b011408744f382f613ca35ecb270d7926e66028373112513ce0fa84f310f526be60084d3068e20a20e0cc070f622c640e041098b8e0224081410797e6041c084803d0fed2646604865f09d6) (ReplayFast.packedGroup 6 0x208c2a14001832e0ebc1768b5f16d22dac5b28c0507fa007c3ca8bfb18021a4c0388c05098a203c0fe8001082a0aa444987050a16051419b87ef17fe2c145fc8c0717e61abc217804d064a0ab40d1850b08a62fda026c2cf058a1b04250804d1222018c47f82e7122e00140a880970fbe1db427e8167042a077a038c975082a26e2026c2c501ae1a84222401f97f62fcc10489e516ca2dac5af81970002278c12980a505da2da44ee83fd02e6080c00f86630406301460084c506e20dd419d883a803f01c4600801f0cc63014262804d06e20dd441d8bf9074a0e9c16e864d01f901c66008203180a01345fc80710d261c120b9c3dd180103f60b98206814b2ff449686450f8e029446340718eda0dc402884c50cc620ec32b8611012a0e4c1d380f501fa01c2104cc0501ae2fca0cbcb5f16d22dac1048bfd077230240cb83c305d9065e5fc8197126a2cd41cc43c397e6068c602869301ae0a943068c008773277432e83b9180a1a4c1768b5f16d62d941fe8c01098a0d1c22783c3028a1c241b88bf301ae0a9437087030346202c1718bf90fde25f428d8c07030213ac40243c3980a300434988dd17e505860bd8160877330040e68bf28413301417683b904122fca1dcc2ed13ba2d945f98243180a1a4c06b82a50d4e1e144058bf91802131424e85c317fe20dc43783d4876b0b1436543af96d22d944f289e3075e051460283b506e630021dac75517fe0d9460043af9802301434988dd17e50bb61768c00869b27dc4fd84ce85db2fdc1a682ed0d2630121a6cc05093a2fca176c9e313ca2d945b48c0105da07345f942ed97fe30043aa88e917e509261fc84748473179c5fb41d584760e5c5fc820718b2075210ecbf905c606044da41db8efe2ffa0d2c693132901be5998256801f16545ff4001980a1a4c0078bf517e630043b0876301ca249c6018bcb069a0004124800f17ea2fcc60081cd0ec21d8c0728c0507f2091c5ff886904722fdc5e5834d0d7e249c6018451034a2ff444b806f195e00044f1879512f6094c3e38b33160a209428b8603085e2c6c0b5876f0ece2fec2128257043a068c16289f303b509263dd8bfa834b03940078bf517e630141fc8c01048e1d843b1806f039a06945ff82390d822fda123c86b1809073660283f912ea12220d2cbf3180230140a2869311b901be0078bf50ec21d8c1a68bf301ca2fe4600804d980a0fe426283370922237424c89750956136c5ff400f97e63004037804d179629b460281a500de2fcc600804d14da30140078017039a30045f9885317fe30145e5877f0d2623a20e6cbf70d2625ca0d2c1a50d263004602885317fe005400683f910d21dfc4b98bf6834b2fcc6008c050d26170a060cc01076a0ee41a0806d034a07d2052c8ab0c0502366028681094a125a038c64d00e207e203ccc050992143202bc05710122fca037c97501ca26e4600404d94da2fe45e584db10a62ffa000cbf3000225d41968c0080532ff45fa80a505be01bc0144001974e2ea45fe800116b2338c33680e5018218845fa80a5180a023421184c9075e2fe403c804c818300045fa8ba716b2338c5d4866d01ca301404683f905da2fe2046cc0509b607345ff814509560232000cc01174e30141fc87610ec62ea45fe8b4f0cda039426280c1048e0f0c4ba861d0492201c3fe8bf917ee202c000886b17fd09265d48bfd180a091c5ac8ce309462ffc4ce84db0862152411c8bf9180e2a845fb869f0f0215cc60140c18432080c1248693180900066028051018200044338655180e05ac2bb40018002301426285731076300c13387808aef2c5c38e4573980a13141af860f0ed9092660284c517522ff41e182490b850f0e3b0876307f203941e1850b028a2ffc60089b9066e08e45fc864717ed091e31082470492170c60042ed97ea132417645718a0a29b418945458cce151204ccbf501920b7c04c411997ea086408c4559972621e218fcc0717260c7a233c65d08cd15361fc8102860b0c145fe431590820c521bbcbfb0e660dda2a0cbfd10fa24b4355453b83be2fca298c3f90fc5062e5318bfb08ca1a6c0c544e391363d8c27144d989b217ac2a2450198122cd42a044ff98120d0c2e544f5960a051413d44d1970e18aa1b6c36d0d1e16b2261c015002623520bec76b02fa07d2260cbf7017a02e459386f10b1d12ce16889150571128e1b286931125127e5fa84c9025112565fa84c901ae188a1a7c35303f20d3c22c448d81e21e6a23fcfc914723f2a23ec76b129909464d9825084f73004262827a850f1fe45ff41f3980213340f941b183620a1a229cb1f17fd0e1622b85be831f2fe4720854f070905be0c7816f0bd91146602822f0e09043e5fa85710ae60c6c264810f0ef6243221ac65706710b0616b82c0882b2fcc06b8c04881f17d42684011802e0044280830e87ef30141b883f7090a2fca202c871180d0cb61968c0488070f9c0fa829b09290fae3398f631edd084e3b6821287bb301434988dc85b70aac16d43c1980a1db402888c4875f0fe441043a987da0eba0f5cc0712c62afc0f543a1828a300438a8c04870b392c477437f980a0dbc25583a883d707ac603406f80de2ff2084cc030806015c08443598eda14ea1a7c33b18010d262758474866f0dcc1b28bff066b2f2c53684da863f301c52e82f28633))))) (q (q (q (ReplayFast.packedGroup 6 0x85c5e5888b0cba0fe41ea8455153a2c5c202893f000209cc5d2807900aa067203cc56b00f6236408981ad05ee265c3a9864917ea015c2218bf3019601e2177c6c117f90a4660187310c9225a2128c64d0a7506b60e981ad135a0a442408b4483b32fcc06b8c0317e6249c600416b834e0db203cc07917e500fe1fc8273162e2fcc02a851f011e18ac28288d9072e212401f851f0a0a0fe432e83d510fa094428f8bf30d8e0bbc28f850504e60fe45f986c70c5619741ea84b10da605ac209803b06fa0b140ec441387f21974209841f0e363002209cb1712ce0fe432e817918010bbe6018bf3124e3002128cbf7122a1ec436781c0807f2ff401f8c030da61b045fb403f82fe147c36385030a0a0fe431580110cba0f5430781f503fa00fc25383f904a225141778413119618e201fcbf7122a1ec40e0803f0fcd05e60c484510e360f4c39a81788383301c5fb87fd16321ec40e088be8947147c475808f0c5614146038457071e2a5c3db427384e63002030c061087d01be46c806f0b7109a660386cd03d609a41ea449ba05e30241b983d10cb5078615781e08933138c7d4449597fa2ec43624491921624243cb421b80aa20e410d8412891f031c07786cc891b0d9420a88928707257c246410797fa2fd40838382891b0e9c5464445980627742224489980e259c2fb44618d92249a1a5cb1708ca2c120f8cf550695046e08d811708c106f639f8844804330243358020837306f41b340dd89ee06e200bcbf5099203740f88017128911f65e580010be511d632e84eb0c650d2e17a834a83e330040ee81f088cf30041a384d30f39116e282880b0b522c0a22ac00116f1114e25e88c8867725443ad833a888f1bcc35b412597ea13240924445930a300a19fcc0909d60cfa21bc83d050d10c620a83c485cf3d54173439980aa0e62216c92b02b5108e602868f13710fee5fa82e50b0909de34983fa849b2fdc48a8276838709340e1441d9eae1382205c1170b110ace171892d05650ed61da8bf28797115c268422d845a161a10ec5fb0fa60874300436d8b6e0db2021c65d00850dce2238bff07963002075c0eb18010d46147818f1c5d0d2e19d83159ec63daa023cbf5099a011a141cbf5009e0a0a0f9c66307f211520eac66311f9016660483470bc20754274835100b2112460284c5005907561b98c04813b0d2c4d04059980a1314604837309d20d1c1a885e10d2e027460484e90cd60fe40ea845b0a4a0c5402c85ad09da070a099c5fb0c8210da00bcc01002e00543b681f2808b2fd4099804487fb2a7443941db828a0d940ed428f851e23bc338881f05b50fee07182e5056509461288bf887ef234c26b43eb8e2618a46038505091d0f761b28c0087ab115c5c3862e874f2b04352832b0e660e9a0c6c18d0d9e07ec35288a880db2fe402982e500d90f0e477872904090ee60a2849a81b3234c39480d8810f300c1f1808686a330242f08350875f2c9c2b143a798062e4c2e3439980a610b21bdca3110c21742033cbf7164e019a1bcc59717ed0d6616d88d280cf1bc4033402180423022102c20511de19c440f89528683301c5fb881d08ee1bc4232417982f22ffa19dcf8711290cde7c38898864b3e1c20542fd8be20faa17ac5f11ee10bb62f283ea85cf17947b8426f84de3a2a158c26f1d19002e137800a819b033474542ad819a3a32155c0cd0015036606c82fc851f0aac17a425d85560972102c20505e909c63f28c088493129c4604071964e01c211dc61309e908260d38378840f25dc60240e78022039a0eecc55180209ec0bd876c83ab1a4c124417d8fa205f20e5c50117f106c6006847c816b0d6460240b1816202d2074cc0501d1065e2ac8c0282e7119c604416d87ce072a0b2c4f906f5058635e8c0682b7198c20e4151834205820a1c3fb098504b65e481dc821726742e940fd8db62ff2060c9db0f4502be0db8164814b031c246409383fe1042045c7b1117501c63d886a512ce2e4c546406797ee24540854065979615bc322405d98020d9413d404d858a06c2014c4d30051008e102825c804305fc40b401f97fa3a4c29382b0803b0084011801d0cda2ec419e40018002007c0ad8c00803f01340008bf505da300402e801f11a22ffa02ecc050d26038c3c1401f980201344ee8c0500022fd426482ed16be2da45b58b6513ca278c1fe825312f60e5c00f823b0a9607545fc809304060194033805d02da20f41478143160a10bc04581f9092a2fca00fcc010992302432e8635068e2ff422780a700e22fe4495851703021f0c00f84668117300419d808b076d024e5fc8bf509920374600876d104e0d044d48553018209c2038cc0918020c2c4d3404d980200045fa82e517f227744688bff180a1a4c44e814507fa1324071849705be0b8c5b48b6b16ca27944f1815b0c1a23cc03d812d0a02301c32e871b09d6153421480af012500060008bfa803f13ac27d828f180d00060cb89e313ca094c1fe89dd000230146008b5f16ca0134349801e809b065c4f189e504a60ff44ee80011812197460284c5068e113c0538b5f16ca1e540fe80710d2610541548893028a1fbc4c08c07072e13ac2a684670b4a0604294854309ce175a00fcc090cba30142628347089e029c1018c09068e3014262865d082a0fdc44987ef06ea301c41d84eb17fa) (ReplayFast.packedGroup 6 0x301c0a48874806f2f2c23e8c0300662fd42698a6d07ce30140ed81b90d2500ce3fe89151796019420a8bf3180a076c262835e806330242778390804b005c6008c0317e600945f987fd122a2ff45e5803100ca30140ed83f9098a1454349403197e630242f787fd17962fd402984d305ca228c04d80a1082a01142248c0507f2091c5ff8b1f047614140ee835a804b301c58c8025093a301200bcc0117fa2fcc00b847d18060f9c60284c50d261b8a00bcbf317ee30045e58c090bde0d1c60284c5082a068c16280b9180e0fe432e89a50e3600cc60280b9180e0fe46008c09179629844458b870cba1c6c4d28bf317ee0b1420a83470bde115400b84a708be10841da815300622ffc0ba83fd0f6d005e5fe8bcb1802105400b80371812301c53083f9170e19744d2805b17fe24fc58b89670f5220f434981788067300c253807517fe0ee403d803300920d4c25f82a30e0901d66048bf70076074403a81750ac102e66008c0517e62fdc02880b9058a068c0428c090bde19744d284490175020e10c8182802f13146048bf717ea20cc3118053135e119c17283f9014205145ff8017010601ec603405b898a30241a385ef17ee2f2c01d824703a203940ba805b058a01d42b040bb981213ac28940b998120a0432e817b102d020e5fb8051058a30242f7810f0d760d6c1ca817b02ba1db40cc81f4806f2794324403592a23a74157884680670d1c26285ef076e129c1f1866f0ffe00dc1a98033041600d4086808303b9029675580a51d51006e06180c706e5006600c801b01d501ae5fb87b1172604bc122818c80d317e41474067892a048c088405f94b21504038400798020aa4003405d81fa1e2a02bcbc31792095a01fc57500bd003e18585c2800f2fcc0038bff180a30041b288dc800f2fcc01f8c09162e296460081511726259c602800f11ba23a41b2819100ba212402b803f181204cc6008c0517e623740c88b3306ea0dc41b284c507f223a40a88a59162e001c03480b9017a044c0798067160a12b41438bc3179612d4475806b0ea219b45fe81a109f221ec43e892d04ae0da2034c03f181204cc0a88bf3180223744748c0507f2001c0c88849162e259c1b2805d098a0a3438582eb00d225240128bf705121a7c14384b50ea101a66028a59162e2fcc5fe854110fa24b44828071122e0a2430b80d708a1015e5fa81070516015c43e870b0b160bac079828906ae01c2003cc01180a06445978b3310920e5c58b896706ca01745c98a5917e6206c36b87b7091e025c5fb8abd0176044c0798b05050e2f0c5e58451096e124c18980d1122623d449180690436001a05dcb1712ce0174146870b05d611a41448877050e291c25b8493122623d44918006801f05444b3803f1812300458b8bf31172042c05d800f17ea1bec39f81a70d3612244a481268177054401f8c09026630045f9819303160454079811717e600fc60481331802054445c81930316044c52c8b17022a2c145e180bb0172122c5978b3312922ff42a0887d176224b43a18163122e26ac4e585d4822f2fd44298057050d003e08b811d180a214c26680cb00ba003c0a28550834f1bec0de419d980a23ec06889268317042c60289671726296458b869b0316042c34d88b9037a2524093418b97ea1334065878d03161ea42d08a8d152a0e9c0c8845c83172e4c52c818b108a1a94047878b0655064e60289671726300452c8b170dae1edc49f81eb091e25943998a330f52062c05c8115022603cc2458b0516662f0c0c98abd0e66259c5c984930e72204447a84b70dd2162c4f0891e83272fd442984cd01960a1c3c6825508121bd20c5cc05037a0c445fa896b099a1e320a8cc03180226545f9413397e60cb4600411b97fa21f439d88e50265025e5fe854110fa24b4134403f807e301202ec11d081500fe5f98b17007e01745fe865f02fe025c5c98967033a062c27585070326046c5fe81511801046e5fb89150ffa1ec41d7811b0aea0e9c0908c008317025c4b38b93033a11dc5fb805d03162fca0a8c15109d6197c2f780510a22253c2968bcb0c86017a0cec50514c2147a04bc05d17fa197c60181a700ba2ff432f8c03012e0fb41e5819d00ba062c5f9419d97ee24543d88477098225740ce41a789d6064a0cec69b00f1062e3608bfc812f141453083bc80bb00fc02e84eb012e040c28f416b8e62023c51782a682c32fdc48a84c10315040e5e58a610651025e5f98c0307da129c06b87051801023e39889df0de901e65fb89150f621b3c0e0405d97e600fc03c8b170cba0fe4139851f011e18bc1ea85050d8e2364424809709461edc36981d302062f241cb8055180201744d6845107a60a1c5a080f305d60a22081cbf3007e01e428f85050cba0fe41ea8097127e1ea458b896703121b1c0478273160a044c18887770e0a300204bcbf3007e01e428f8c030a0600445f98461180101e65e58a610652300c06b8927180100fe5f9805507f209cc01f84eb020614b403c83f90cba1c4c5308b171796178c0b68c030002040c29684eb08fa16942b3826703020bdc1488775047618b40b084eb07f2040c296865d06c2159c0bd86c9067e05b460185350a661c4c2da81a702d60824012809704a1058603381f680f32ff441a8c00807f2fcc01f8a6103b2259c0b08bf705de00fc53081d912ce)) (q (ReplayFast.packedGroup 6 0x30242f78087010a023403c8093048601b45c98c090f6212c4283807a80db2ffc25581db000e2e4c40e803d01ae01b41b1403f8d36257c2208a8d09d600fa03ccc0517960fe403c406d981217bc5fb8915000a0ec403681c109d61ae41cd835480f72e4c3d889b712d601ea049cb93181217bc3d880cb10a62ffc03189b700f71cac1d740799812023432f8087172630042f78bf70f62301403d870509562ffc25889b712e22224296816100f102360438bfd180a02146008c090bde00141fc8bf7122a2c643d887fd025e2e4c06b8c090e0a12ac5ff84b10982259c0b5846506822a342ba8512810f300c6028693010b2654600407b9812035436384ff086901d610c884280db2fd43998739118605642ad406981ea04a2031ca330e6625ac0cb89e108a1017e600898e808b1ebc07e857a806716f41eb4005980200140198415137100d620a89b88067001434b8c04805b04bc0c6401b900205ec0c2401784ae16ca002c017180200cc002841517e630141548041098a0fe4349849d0dc614542288c03028a0dc400d8bff163e24bc34983f90ffa2cd440d879701520fac0ea890f02b62ff42a0802d0e7a01d4208401b981203a40314005802e30040028c09003601b40318c028037302420a84eb180a1a4c103400598021054019801717e6301426283f90d261274371851508a22ffc6018145103607540208005203e1b6402f400580661ff400b8bf31802301424e83f9082a1a4c22884c50a2a05145ff8b1f0f2e243c48386e31806206c0ea849105521c4c33686c50082150403a8f6306e6390c827803501262fcc00b904f1802390c20a82a90066301424e8bff098a0fe434986e31806206c3fe8515028a2c7c3cb890703aa1244389866d0d8a01042a0837308a23d8c01a80cf00163a4c5fe85270cc219643278bc906e203a40228705094212bc1ba8f9f1e963f748398fb50c1600142e781a3042a36e415f8e7d00461c3c1378e4b0b7a007c1e182951d0e19d474e83c9055e211c4a88fc10cfa0f6424d8fcb08fe071c0ab8425140217fa002cbf3002e413c6008e43082a0aa40198c05093a2ffc26283f90d261b8c601881b0ffa14540a28b1f0f2e241c0ea84910e2619b436280410a820dcc2288f63006a033c0058e9317fa149c330837101d23e7c7a58fdd122a41cc71686df04b207ec725800500d20b6c11082ad078e007c74e8295055e19d44238e7d07920fdc00d407597fe2c7c3768998806b002c60281d51d262ff429386610d260fe43898659098a14541b880e9205e1c1425084af06ea1b8c7cf8c03093a3d2c7ee90731f6a170c0e280af1cfa1e64137801f052a19d41e4867907b201d416a82e507e636e438b80230f82392c3f683c31faa3a1c01a8fc080eb301425084af0d263f7448882bf058638b41f9828f0e2e3a1c74e81e0808330141fc84c50d2614541ba83710e0a2fd41fd883305ca03ec05081c5122100ce0198bf7180a1b045f940379f6a00da019cc01002e00cc6048075002e00cc6048c010082018a03acc0300db30141fc84c50cba0d1c20a869305521c14206862a80c7301c5c98c0507f2197438d84c5082a1a4c246870506ce081c5ff8419028a141458b896702f1010600b8033181230042758c050d260aa428f40338066300420a8041180e29645f98c05055213141fc8693091a1434228836717fe300c0a28b170db2025a020cbf70346300420a80330a822ff44968e2f04b20aac2938e930cc221f400b9073209e3ed46028fdd055213141fc8693091a23ac482849708a20d9c7a5865d0c9e1964362814506e20dd45f982c5059e173c286806309420afc0428db91f3e085473e870f040a10cc06684171d0e16f401e80f9052a3a740b481df050e36a46e782af08de059c80f804105da0f0426b83c9019e3d5433c82f507b2126a031cc030c7e0f9c5fb81a3058a021402880dd094e0a6c043893d11f6018c28c842a806f148401b8fc080b73ed433e86791f820f947cf81f0808308ac06c4037862a0cda019cc01002e2fd402984d3082a1d1c050807518022fd42698053082a1d1c05382e500822fdc0d1843117fa005c02d8c0307ce301415488d1006e023434982c117fe301c2078033075a0e3c0558397166a04fc03685dd0c9e0d3a03acc090616301415486930eda039a02dcbf505ca2fdc0d18c01082a2ff443e805b180e2e4c52c8c05055223441fc86930a1e2ffc22882d1075a2c5c24786d90a721ad202dcbf51802134c02984150e8e029c5fb843117fa005c01bc2e5034610540298c0505520fe434988eb0a1e0b04382840f0c9e10b416380ab0bb9006e8178fb51eaa0cec7b58fc10cfa0f6401b88ed0032006c22940498d0218ec23a40458ffa2c745e18796806f40bc7da8fa90a423ef43f687c102961c5c3ed903f20823f4456485930f3100c61b58030806713242e0402d922a031c0788862804b1a4c1fc8859019e0dba00bc02517ee2f2c6028c01002e24543fe802d17e62f2c53681db098a1a4c1fc8514805b13145fb8c09004215542f7834702fe19ac60385050ac22e1c3f787b1163200b4107859c806300ec2e2831d070d00965f98c050d82005e5fe8c01002e00dc00b8c0117fa2f2c604802500662fd40228c01004a2fd417284d300a630242f78bf31146028460283f901ae043c01880b4808b) (q (ReplayFast.packedGroup 6 0x301c03f87b11632089c04b83da80c30f7c10f4011800a301434980d70a7a0b1416883f90cba004429880610c5223ac22b85050116301c23b8bff1632257c046837f17fa07fc1ed8986815b300c0168c008157413c18140a1980a035c3068c0081171414275808b180d026e4418008812f301c53182f281272ffc5fb8b1f0dca0b443af81fb0efa00844ad83da811f1414369408d85ba301434980d707ba0e0404281bb066501065fa80c900823002038cbff14b21b641bb8070810b06dc12582ba80b718fc184862a806f255c7aa805b1ed60f644768685006e0212037d01f00dd021e09c849e808f2fd4065804680df408c037408580c61fb4111871900bd01be80f8c0700de0e8c181805f04460fbc03ac69900ea0e748174083a04601ba03dcfd105f101d63e0868a80df1f0481c406d9f863f5a035cfc10cf9019e7e08fd680cb0aac330400b80160bea031d07309bd017e83983b280bb08bc34e849680af018c601402180422ffa006c00d0f89014e516837a806b1a4401a4051811e300a017c0db0361006e05980b0802f16f4116400783560592002c007180e005c00d8005005e22e40ea8c0480432c7c056401b802e001c60380211801005e60280d7000a00bc02b801b180230141fc8bfd10fa1d0c49686a9092a2ec4093812d00a61cfc1238bff021606f441e825304321abc34989170656249c22889610b92288402e884300a22f0c2ae801680bb22b445784788037301406b8c050d26302460283f900362ffc0038c07000a015c0178c01001e249c228801501d22ff443e819f0e7e2f2c3f08329088a1d8c37d86ef133e1b0a00dc007180e30242758c0507f219746028c09000e301c1a2801b1801014e002805717fa1d0c496887d005e30140038c0717ee24543fe869301ae017402f8bff163e014c60484eb00ca300449385ef07f223a40b9847508a219dc22b86df14460cba032cbf717fa1eac471823902be0eea029cbff163e1ff448a8bfd0e8624b443e873f025a049c354810b00ea06f441e8bc300a5017e02f8c05000a00bc02b8bfd17ee01743498007180e0fe439288ea80bf3014255800501ae1a4c60283f90896125a02ec7fd122a2f2c032832880a3301402884cd05ca068c162891080af30145fa8c0101960102029c257131101165fe8bb100cd00be6008c03005b06946024007980a00b4360802f000a30145fe81e900ae014c39f8007028a20f45ff8c0101ae01b2003cbfd10fa00143a1802f125a1aa402f812d0e7e07a460280c1180208641298693000e035c130804509560d941b14045808a29645ff8b1712ce2c145e1805c80a7015c0178bfd03d200146028bf500a601ac600405380ae30045fa8053180a017c0178045005a00145fe8bb110fa29644298bff162e259c1c78397166601bc5ff800501822ff40f48bb110fa06a4407825302360c4439887410222087447388e1096e1d5c3fa406f960a2f0c02e821d014e20ca036cc0509560e2c645824680d705144298bff133e20f418887311272213c426405d97fe239c47084b700dd015e6028c030d26301406b89271801011652c8b11165e2362017c085005d00fe0c486b4805f3014349802f11ba3002017c06d000a2ff443e807b17fe259c58b8c01180a2e4c0a2802f101a203c188803f0e7e24b4232805d0eee1a4c02280d1001d01161fc8704807f3014349802d17ea3014600837100a225ca017cc0518021a4c01780d1001d00be602800500f62ffc5fe8145010e01b43498967162e00b46008051181200fc5ff8371028a2ff44b38b17172608bc253848709061b642dc8063005e238c3888777065607244ed8479115a22c45468a6500ae01d2017c6d917fa1d0c496810310fa2ffc4b38b171726252c2fd8321005e011435a850510c900fe046803d11b6291c0a28bff162e12b40028743125a1cfc1b8887d181217bc003870513c2101c1988653128a080c0bd808304ce066c2af866d0c360c842d8871104ae073c0a38a4d1792160459c803f00d5020e05f8083132d02365fe808700be01ec5ff800500da1cfc0a2887d12ce00b46028c01172602346008c050d3a0fe4382408d858a0d2c3a787630d5e1a4c4ca870513c21a8c084402f89d621b4296802e810f00b46028bf518020dc40288087090e25ca043c05f028a01ec5ff8b17011a2c142828c0517ea032c6008c7d181217bc04386810d0e0f140c38512811b301434e802d17ea3014600805106e225ca043c80917e902160168c050d8101ee60280d7180a01ec6458247180101ee6008c0506ca237203cc3c90cf501b660280d7180230146018693124d01ae5fa87430ab500fe0d0817b041900b6602869300da017c01f8a5918022fdc3fe881d16321ec40028c05005a2f2403d8bff06ca2372016c797044a0404599807b17fe214c5fa808514b22fdc58c87fd122a1ec4097806b11722e4c03c802d110e1a6c1888382810b11ec18f8a950f4a1aca03cc079124d01ee52c8bf716321ff448a87b1025e01ac45c8b9306f2206c08584c112ce01c41d7869b14661ccc0eb8abd1186065425b86e9032e0fc403cc0d5033901b6602869318022654601403f980a1a4c604808d02fe30043328079011a021c5c98c01181217bc02f8bf70ffa207458c87b11346040401f8c05000a017c5fb8b19122a1ec43fe812f1802) (ReplayFast.packedGroup 6 0x23c59a80b107f212745ff8b1f075a0304601881b09e20324211860d08a202a43ea845700160094005800517f22fdc600808f0162301424e8bff01ae0eb40648b350182300c40d84f10c1a147c8178423015229bc3f98903203e0fe41f5870708a23f747a58e411c5a09640c780bd0562075400f82950a4e3a4c73e86f9055e0bb458f80d1087a3e7c3e484c50a9e20fc45a861f04be06d400881f117ea36ec03c895307b2234c1f4807b00c63ed408f8955010a021a012c35700ee25840da81c70822053423c400b800a2fe45fb8c01011e02c4602849d17fe035c1d680c90182300c40d84f10c1a1f5422b87f30846240c38383f908a23f747208e2d04b2063c15881d5003e149c7498e7d0df20abc7cf8b1f01a21b94012832f02aa3ed441f800a81932cd40e683be8183131406b850c816300145fc808f166a30045fb87f3180a035c5fe80b1093a2ffc58f83ad065a2c22047cc0117ee301406b800517f2302406483f9075a127432e80d31806023c6018bf7163e03443f98b89000201bc060408f8c1a23ac315808f0c51034e60284c501ae1432064cc01180a035c3a68bfe81831c6c4288451004901f626280d70a1901c660281d507f2090c603872307961ec42588c03046e01f41ba8070816f2fdc58f825a8167090c19c402597fe009444f40ab9756220c3a180aa8107300c3998a3308f10116122804480df1144222400d81120032036cc09017602dc09e406581120192003cbf90356001a033c66304861c4c1ff80d300cd00a65fa8bfd0cc6090c037830d0051019e12186630e0610043894063a03e301c5fc8b351f7a01b43f6808309ba1f7434c8fc91f96018c5218223018202ca00ccfb51f3e300c3968067003210ea003c00702ce06040f2885f0bd100a65fa80c900522fd2020c04117e900965fb86f310b61c8401240db8ee61dea066c177067900960128bf68173015423940b5856e0332055c0f101de031c49a80b4804b1bcc2cd402397f21fcc59a80b880173d2c720800b04c60bb401186f9203e2ffc5fc80d1004a10f411a84d707d202aa020c13100821dea045c72f17ea2ff45d887c90e76022c3fd897e81b3097c20840d5800a2fe43b88765017220bc15b40d1888e2fda066c24f0569032e6048bfd0dba0a4c33685750b49030e39b827081832fe41e883e10ef604c442d82e30a7d02fe5608292801709bc00540bd8562002a03fc07f0a5d02ae0f8898d0e5a107424c83d90155013e26680e1009d01be16f806e8123106c5fc407b883a126202fc2ff09ba017c34c809100f502c652c8a6d03aa301a042c2df17fa1f245d887fb010a28a428284eb0a8d005e00b846a81573ef43f680aa81233f247e5809100c6290c11183d1016502ae3ee8083980e407c02f407591ee2b142d7407397fa24d43558737048a241202fc08300ea018c111805f016202ac1ce902f00e502e625c8ca704fd02de2f582e1016d02d638881fb0f7a237a059c0b100bd018659a8061181100862f582e1004102ae82480aa8163411c0554063a09e018a035c32500d502be1e3851c815b138c19b406592b22fca018c2e30402019200dc6890035004e495878e801b004c006400f949a003a017c03117fd005600a802e80370ba400d406f80de2fd2050c4cd01c6048a027c04f0245025e21b8bfe812730245fc8b3501d900fe09d803e811b056c475408b97fa1cec47287d2810b1f545128a1f070901fe0d588b680e3194c0f64017802e07e200ccfbd0032233a037c0df0505019602a860480c30e5c409880480830b8c1cc40259c8200945fc403782fa004c13e402d8502113a012cbf71c5a153c1ac402384ba0d42010c4cb0d1a1512008cbff163e0d32007cba305950016002869318090016600800501ae3012002c005001e2fdc0d1860d0549003e002800f04860b74602869301ae0fe4042853d18021c142e180ff0c21003e010800f000a2ff4011801114da00045c48ba9110611546028695178a2f0406b83f906ae0094602849d180100965ff8b1f1006009437b8c0104ae00b43068451103214f439882c50125009660283f910062ff40028c01180a0fe406b802d0c1a1144372853d0ebe07ea011c00f17fa00840028c0710361ec45c98b1917fe025c6038b1914b230143ec869301ae14f416882c5130e089c1ed401198020044348832c802300443498c0480233d8c8278c01000a00445fe85271d260194010800f00823afc6028fdd005a237406b83f9093a0dd47cf81450e120dc429e8e7d0e261c142288f4b00460b4416282c90586033432c864f094203fc07d807104c640bc716801f05b20fcc60a8dcf1b52407c33a828f11e208a41e48e87108e0a744a88f55006e3dac291872f089a23b433d8e430b4e3ea41ec81c5128e09dc3f68db900de0a5c3ee40238cba17bc1a384eb061e10fc0bd81e30c610086601802d1801004612c80231c5a0af46dc400f980a1a4c60480a1001e02b460480a100222e240008005180a1a4c06b853d058a0b441fc804111061d7c1ab807f02da13ac0108c050d260fe406b850b098e12ec42c81450a7a0b0c1648c090cba13ac19f854d095216ec2b680090b060b8c15985db0dce02141ca81e7004a01840fc402197fe0eb458f8009056606fc01081fb0dca1144600400f97fa0b740a7800f180101fe4418b8905a2)))) (q (q (ReplayFast.packedGroup 6 0x345fe80d700160b1415c82e30076200c07484eb11060004004401198122cd448286d10f9201543ac80a70b4e03d4062807304be1044138400f801a2ff460280d700160b1415c82e311f206bc3c2800517f21b5401d8c0102da03746048403166a1fac48287c901862fd2006c00d180a035c00582c505720b8c47c81af0f0a18640028bf90daa00ec16783f9180212745ff8803098a019c03e866305a60b8460180011712121422887050b86007401980cf014613b441b8b350ae207cc040808901ea26841d283930f2608fc4288427002d003660280d700160b1415c82e311f206bc3c2800517f21b5401d83f91802003c5fe801108a2170c0068c01180a0fe424283710076200c06b80e909d626ec04d400d98122cd4397808b004e1f241388bf514da0034042401197fa004c0b688830395003e60280d700160b1415c82e311f206bc3c28619000a2fe436a803b07f2300424e8bff1006019c03e892905a60b844dd8c0317ea00445c4800f00de1bfc38285c3006613b459a886f064626841cf81ef087100ee6028c0101ae18346008c05093a2ffc60383f91006131400580d7000a2fe436a8619120630241a3865d079600c4236805d007a30141fc8c01098a035c603849d17fe00145fc88030daa240c604803108da01741e58b170076300460280d7124d00ee6018967007500f622c8927004900ee041803e80631414530851e805b300c6038bff1206302422880570db200bc1ae844480272fe45fe801300b600b2017cc07162e259c5c980b30a0a12c4329803f0f52235a016c85d1812141459a808b04c900465c48211180a035c00582c5002230040028bf9048624a4279804d00fa1b5415c82d317ea0b8c170800f005a00bc3828033166a1efc085847110de024423187011782014c0288326805f00bc01880950e0500b6602800b18022e2410880d7058a0d745ff84ab00760d94016804b060d00ce25082cf181200f41a483190c6e160c29b8231006500f625082cf0486035c604865f09d60c642548537019a169404a834302f900c65ff84ab00760d94295402d8d720e341c48c07050a10bc3d7879e804b300c6038b1712ce1cd401f4023980a00145fc87d70491007e53c88070ade0504359401d81ae131424285650482028c04e8610803315a404f80688023189c03f400b980a035c0028e4117f22fdc716854f0fe609640c782b1017a002c0638211014a215c3d5801111c61ef4149803d049a1dc43038ebf1b52246c48c82db015e23c41668c01003e00c474988cd0c3e0bf400e8fb5093a0eb426283f91e9613c41738019180a035c600860d005900664468e7d11a60fa420e80ad00d6009459a80230eca035405f8075097203045fa8dbb05c624dc80f830100aa300c7cf80190e4e12cc17880a1079a233c0b882450e121f4c18d8fbd09ca266c0cc81c300bd00961fc8bf90f7a215c3f98c090aea197402480bb085217ac2ec87cd012205bc17180b8803b001460280d717ee002c0088bf9052600f412687f30ee2300400f803110ae02dc3788607004a013c5fa84cd003a2cd43b284b905c6015402284b2803b3004602800517ee002c008803d17f2181c42b80b70de2007c06b8293049a1fcc3b88031004a013c5fa84cd016a238c1088c0909d60164122824f053200740028bf7001600445fc801f052630046048575072e02ea00ec16f00aa02841e687d3063604dc09a866d003a13642ec858307f2182202cc91912362fe43de88e30fe60ae442e82e318061f344a587cb10fe229c45283110de9013e48c891b17f21ef447188570fe6008c49a8091060a30244a58b31167219b45cf83a910fe229c4528c1718060c4451686f48063090c34182b917ea09b41358023181213ac2ba8120804b007c600800517f2002c00887bd11c63014441802d01562eac1218709049e18943138bf50c0200940d9804f053500b60088883003e3004005800517f22fdc3f9803d0ee209343de8857180a035c15c82e300621d943e68c09072e0164262834704f60dd4030829f0dba032c053866d09de00b2030c26d04d6018202cc8830f7a238c05582791295007e6008c0501ae18340058011007a2fdc58f800517f2181c42b80b70de2016460380bf1812007c60087f30ee209343de88e3180a035c15c82e300c6002c0028bf9007a093460280d717ee1fcc3b882b905c6004458f860710ae02dc37880590f7a238c4a5800500162fe401e824d180e301406b8bf700221fcc3b882b9017e30241498ad318021eac32f826b0242141445e89271805018e262834700e20fe432e8901089d01666038881114e22d4232871e807b2ffc60280d70e9a3002012c88311c6084460280d7000a2fe43e780ab17560b8c5fa87d3099a2472008c00517f22fdc00587f3180a035c5fe801104860094126877105720b8c3b28c0900e23002012cbff180a1274600401197fa00145fc8bf700161fcc6028011166a008c3b284b905c60154092401197fa00145fc8bf70016215c3f98c0501ae3024121865f00222c7c1268771016e0b4c15c803d05c2300400f84eb0a9a01641d6863b073e0e5c214806d0632041200fc6f1000a2fe43f98771163e1eac07780c7180a035c603835d14c22e1c601871f0bbe129c416806504e900466028bff093a3002005cbf7180a035c0028bf91802) (ReplayFast.packedGroup 4 0x12ac5ff84510026300c0048c071726005c6028c0101ae1c142558bff0026300c6038967162e2e4c6048451002200145fc800900ae00646038c0501ae300438284ab17fe004c02b8c031726114412180150002276c66b8507005e065c25881fd0ea500560098c03180e2e4c6028c0101ae1c142558bff002a02cc28284b10ef21ea4124401997fa25b43eb80230622277c0fe899f012e00fc07b80f304c224ec0184017898a0aa440183470cba00c40128458802b30142558bff180e259c58b8a6106ba101412440139802301406b892680230024600800b058a301406b800517f20b8c495892f17fa2fd401584cd128606ac198801108ba005c3824011800a2fe46028c01001600244978bf5005624ac5fe82c5128606ac4c58bff06620e8440386ad05c6241c12180d7005200440168013166a300c22d896f12621e5c58989211636142426686f5011200543b681b8802f00643b64013859e2fd401582c5128606ac19884cd008e026406b8c091322197c01084eb067a07e432885d90dfa027c2ab8565036500461fa82128013300460280d70c1a0022007c53705ae11ca006cbf900061bfc22484290465002601d8c0507f23004262800b058a035c0028bf90daa1e1415c82e3001a2ff438285c303fe00446008c0507f212141b8800f1806)) (q (ReplayFast.packedGroup 3 0x4c6018011000a2fe400488070016302400a84eb002e13141548485068e197427e80430a3e0dd41b8844f006e116418b8001014e2ff4428829f003207ec001800d08922fd405d801b001d00661e78c02802f302400a84eb180a300406b8017098a0d9c384851e802f300460280d70e0a12ac5ff801717fa00145fc800912da302400a84eb0026300c25084af08a22f2c194844514f229ec001801906ce0514384801f17ea13f400d800f0176036c224400f97ea17641d5800e80330ec42668bf50e86046200bc0131806302400a84eb1802301400580d70e0a12ac5ff824312de141c00e40159812301460080d70e0a) (q (ReplayFast.packedGroup 2 0x35c38284af09562ffc0008b35098a0aa401a8485066a0dc40c88c0710aa03a4389808d17fa19b43278659014e21f436887c9012601542f4803900062fd402088a30256135415080f901ea1c3421981430b7a001c2e1400397f22ff43e48b35100e08f406c4001980a300406b870509562ffc25084af08a2) (ReplayFast.packedGroup 0 0x5fd8bf3180a1a4c60283f9002200145fc8009100e300400582c5180a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004004000000000001000000000080000008000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004004000000000001000000000080000008000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004004000000000001000000000080000008000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 115, 156, 206, 218, 235] 0x80004004000000000001000000000080000008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
