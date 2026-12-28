import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x12589a)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1428d4)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x10c611266)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1887092ac)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x12c828)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xb615429843) (leaf 0x14a8e4)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x125e44274)) (leaf 0x1ca35462845)) (.fork (leaf 0x1ea1d439865) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1288a0)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x14be9028a)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x116e2626c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1d21a432849) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1005f93f0)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14f8ee)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1346614c0)) (leaf 0x1a233448851)) (.fork (leaf 0x19224444809) (leaf 0xcbd9031e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 26 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 33 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 44 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 29 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(prev h 22 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 37 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xe05b924c)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xb212423809) (leaf 0x145683504)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11161b268)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21a433865) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xfadee25c)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x164ec2298)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12de54278)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1ec3585b) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xeb5cf252)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x15369f28e)) (leaf 0x1fe3bc678af))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11e635270)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1942682d) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x105e04406)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xce19431843) (leaf 0x17a6ed2a4)) (leaf 0x4207c0e81b))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x13a66d280)) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2b44680d) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 13 6 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 42 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 27 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 21 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 35 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 31 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 24 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 39 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xdd5b324a)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x142e7e284)) (leaf 0x1da39471865))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x10e615428)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x2b5)) (leaf 0xf61ac2d84b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x12d8aa)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x14b8e6)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x129e4c276)) (leaf 0x19e334658c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xe7dc8250)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1468dc)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x11a62d26e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21b43582d) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1035ff260)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x173ee02a0)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1376674cc)) (leaf 0x1e635c69853)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 12 7 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 41 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 26 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(start h 2 (by decide))⟩,(cycle h [37, 45, 53, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 34 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 15 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 30 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 23 6 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 38 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xe2dbe37a)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x148689510)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x11462126a)) (leaf 0x1722d454839)) (.fork (leaf 0xf21a433829) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x12f82e)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1696cb29a)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x13e84c)) (leaf 0x1e2344678cd)) (.fork (leaf 0x12622c41803) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xeedd63aa)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xc214427811) (leaf 0x157ea8290)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12263d272)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1de1bc35867) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x109e0c264)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1816fb2a8)) (leaf 0xda19416825))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x141852)) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2bc4780f) (leaf 0x124818))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 14 4 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 43 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 28 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 52 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 17 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 32 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 25 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xdc5b124a)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x141e7c284)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x10d613424)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x18bf102ae)) (leaf 0xba15426845)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xf4de2258)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x15e6b5568)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13b8c6)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21d42a835) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xe6dc6250)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xda14426845) (leaf 0x14ce92522)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x11862926c)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf61bc3582b) (leaf 0x1be35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1025fd260)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x150870)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13666527e)) (leaf 0x1e635469893)) (.fork (leaf 0x11e23445883) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 12 5 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 26 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 19 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 15 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 29 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 23 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 38 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12781e)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xb214424809) (leaf 0x146685508)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x13583a)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe21a433849) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xfbdf03de)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x165ec4586)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12fe5827a)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x102a03) (leaf 0xc658523e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xed5d3254)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1488e0)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x139842)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe21bc35867) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1328b4)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xd619431823) (leaf 0x17def42a6)) (leaf 0xf616c1d81b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x13b66f280)) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e27c4788b) (leaf 0xd55a3246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 42 7 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 21 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 36 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 17 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 39 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xdf5b724c)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xce12423843) (leaf 0x144681286)) (leaf 0x1ea39452865))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x110619268)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x2bd)) (leaf 0xd219c32863)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xf8dea25a)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1626bd296)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x12be50278)) (leaf 0x1ba3446684d)) (.fork (leaf 0x1021e43b859) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xe95cb252)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x150e9a28c)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11c63126e)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfa1b43584d) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x131832)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1776e72a2)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1386694d0)) (leaf 0x1ae34c63897)) (.fork (leaf 0x15a2744888d) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 13 4 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 42 3 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 27 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(start h 6 (by decide))⟩,(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 20 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(inc h 35 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 16 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 30 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 38 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0xe3dc037e)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x14968b514)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11562326a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d21c434865) (leaf 0x1de39c578a7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xff5f725e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x16bed029c)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13365f4bc)) (leaf 0x1c234467851)) (.fork (leaf 0x18624c41803) (leaf 0xc9d8c240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xf0dda256)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x15a6ad292)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13a8c4)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021c436869) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x10ae0e264)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1857032aa)) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x13e675282)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a228448889) (leaf 0xd8daa248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(prev h 14 6 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 28 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(inc h 22 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 53 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 37 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 18 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 25 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xdbdb024a)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x14167b284)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x10ce12422)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x15787e)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xf3de0258)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xb615429813) (leaf 0x15deb4566)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x126e46274)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ea1d439835) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xe65c5250)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14c691520)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x11762744c)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf61b435863) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1308b0)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x16fed829e)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x134e624c2)) (leaf 0x1ae35469853)) (.fork (leaf 0x19226444809) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 12 4 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 26 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 19 3 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 33 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 15 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 44 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(prev h 29 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 37 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xe0dba24c)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xb212422809) (leaf 0x145e84506)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x111e1c268)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd219c32829) (leaf 0x17e2bc4f88f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xfb5ef3dc)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1656c3584)) (leaf 0x6b056))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13d8ca)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61cc3585b) (leaf 0x11f80e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x12a8a4)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1546a128e)) (leaf 0x1ea3cc698b3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x11f637270)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x106e06262)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x153876)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x13ae6e280)) (leaf 0x1f23646b899)) (.fork (leaf 0x19e27c4888f) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 42 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 27 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 42 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [122, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 31 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 24 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 39 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x12689c)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x143856)) (leaf 0x1ca38c52865))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1348b8)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x2b9)) (leaf 0xf61cc2d853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xf7de825a)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x161ebc296)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x13c848)) (leaf 0x19e3346584b)) (.fork (leaf 0xf21dc33837) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x129822)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x14fe9828c)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x11b62f26e)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xda1ac3282d) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x103e00260)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x176ee62a2)) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x137e684ce)) (leaf 0x1e636c69893)) (.fork (leaf 0x19a2744688b) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(start h 4 (by decide))⟩,(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 20 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 30 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 23 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 38 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xe35bf37c)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xd613425843) (leaf 0x148e8a512)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x114e2226a)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1d21a433849) (leaf 0x1ea3945a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xfedf625e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x14e86c)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x132e5e27c)) (leaf 0x1a233c66851)) (.fork (leaf 0x18622c41803) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x12b8a6)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1498e2)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12363f272)) (leaf 0x1a632c61883)) (.fork (leaf 0xde1ac2782f) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x10a60d264)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xd219431845) (leaf 0x1558fa)) (leaf 0xea1941a825))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13de74282)) (leaf 0x1be35c6785f)) (.fork (leaf 0x16224447889) (leaf 0xd7da8248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 14 5 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 43 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 28 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 22 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 37 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 32 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 25 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xdcdb224a)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xca15424845) (leaf 0x14267d284)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10de14426)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x18ff1862e)) (leaf 0xea1942a845)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xf5de4258)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x15eeb656a)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x128e4a276)) (leaf 0x1ae33c63847)) (.fork (leaf 0xfa1d42a835) (leaf 0xbfd782ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0xe75c7250)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x14d693524)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x13783e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe21b435865) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x102dfe260)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x172ede2a0)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x136e664ca)) (leaf 0x1e635c698c3)) (.fork (leaf 0x15623c45883) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 12 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 41 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 26 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 19 7 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 49 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 34 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(inc h 15 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 23 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 38 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xe25bd24e)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xd216424809) (leaf 0x1448d8)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x113e2026a)) (leaf 0x1722dc54839)) (.fork (leaf 0x1d21c434867) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xfcdf225c)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1686c929a)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x130e5a27a)) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021fc3b85f) (leaf 0xc758723e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xee5d5254)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe214427849) (leaf 0x156ea6290)) (leaf 0x1fa3d4798e5))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x12163b272)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xde1ac3384f) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x10960b264)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x154878)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x13be70280)) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 14 3 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 28 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 21 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 36 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 17 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(inc h 32 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 25 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 39 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xdfdb824c)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x144e82502)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x110e1a268)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x63e)) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x12e82c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x14c868)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x12ce52278)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021e434859) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xea5cd252)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1478de)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1388c0)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xda1ac2682d) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x105603262)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x152874)) (leaf 0x7e0dc0f817))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1408d0)) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44888d) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 13 5 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 42 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 27 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(finish h)⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 35 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 16 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 24 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xe45c1380)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x149e8c516)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x13683c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf21a432829) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xffdf825e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x16ced229c)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x133e604be)) (leaf 0x1a233c48851)) (.fork (leaf 0x13224444809) (leaf 0xcad8e240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xf1ddc256)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x15b6af292)) (leaf 0x1fe3dc798d7))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x125643274)) (leaf 0x1aa33462845)) (.fork (leaf 0x1e61dc3a873) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x133836)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xda19422825) (leaf 0x15687c)) (leaf 0xda1ac1682b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x13f677282)) (leaf 0x1e639c728e3)) (.fork (leaf 0x340580a012223846010) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 43 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 22 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 37 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 33 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xdb5af24a)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x140e7a284)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x10ce12266)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x188f0a2ac)) (leaf 0x720dc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x12c8a8)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x15deb4294)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x126645274)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1cc2a835) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xe5dc4250)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14c69128a)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x11762726c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d21a432829) (leaf 0x17a2ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x130830)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x16f6d729e)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x134e6227c)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 12 3 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 41 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 26 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 33 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 15 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(inc h 29 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 37 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xe05b9370)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xa212422809) (leaf 0x145e84286)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11161b434)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd219c32849) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xfb5ef25c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1656c3298)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13d84a)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1ec3585b) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x12a824)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x153ea028e)) (leaf 0x2023c4768b1))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x11ee36270)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1da1b42682d) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x106605262)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xce19431823) (leaf 0x17aeee2a4)) (leaf 0xba16c0e81b))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x13a66d4d8)) (leaf 0x1b235c64859)) (.fork (leaf 0x15e27c4888f) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 13 6 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 42 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 27 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 21 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 46 6 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 31 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 24 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 39 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xdd5b3364)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x142e7e4fa)) (leaf 0x1ca38c62865))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x134838)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x2b7)) (leaf 0x1a233c2884f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xf75e725a)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1616bb296)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12a64d276)) (leaf 0x19e3346588b)) (.fork (leaf 0x1ea1d432835) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xe7dc838e)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x14f69728c)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x11ae2e26e)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xda1ac3284d) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1035ff3fc)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x151872)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x137e6827e)) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2444688b) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 12 7 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 41 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(start h 3 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 20 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 50 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 34 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 15 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 30 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 23 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 38 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xe35bf24e)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xb613425843) (leaf 0x148e8a288)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x114621440)) (leaf 0x1722d44c839)) (.fork (leaf 0x1d21e434867) (leaf 0x1da394568a5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xfe5f525e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1696cb594)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13e8cc)) (leaf 0x1a233c66891)) (.fork (leaf 0x14622c41803) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x12b826)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe214427811) (leaf 0x149862)) (leaf 0x1ea3cc72875))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x122e3e272)) (leaf 0x2023045e8a1)) (.fork (leaf 0xfe1bc3582f) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x109e0c416)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x181efc2a8)) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x13d673282)) (leaf 0x1be35c6789f)) (.fork (leaf 0x14224447889) (leaf 0x124898))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 14 5 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 43 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 28 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 22 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 52 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 32 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 25 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 40 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xdc5b1360)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xca13424845) (leaf 0x141e7c4f6)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10de14266)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x18c7112ae)) (leaf 0xda19426845)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xf55e3258)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x15eeb6294)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x128649276)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1d432855) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xe6dc638a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x14d69328a)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x118e2a26c)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1a233c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1025fd3f8)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1508f0)) (leaf 0x7a0b40e80d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x136e6627e)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x13623445883) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 12 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 41 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 26 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 19 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 34 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 15 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 29 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(prev h 23 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 38 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x12789e)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xd214424809) (leaf 0x144858)) (leaf 0x1d239c53867))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11361f26a)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe21a433829) (leaf 0x1ee35c5b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xfc5f13e0)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x14d8ea)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x13065927a)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021f43d875) (leaf 0xc6d8623e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xeddd4254)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xc214427849) (leaf 0x1566a5290)) (leaf 0x1f23d4798e5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1398c2)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe21bc3582f) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x108e0a264)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x17e6f52a6)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x13b66f4dc)) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 28 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 21 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 36 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 17 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 25 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 39 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xdf5b736c)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x144e82286)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x110619430)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x2bf)) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xf95eb25a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1626bd578)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x12c651278)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021e43a859) (leaf 0xc357f23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xe9dcc252)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x14785e)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x138840)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1b43582d) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1318b2)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1776e75cc)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x140850)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2744888d) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 13 4 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 42 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 27 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(start h 7 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 20 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 35 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 16 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0xe45c124e)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x149e8c288)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x115623444)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf21a432849) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0xff5f73ec)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x16c6d129c)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x133e6027c)) (leaf 0x1e234467851)) (.fork (leaf 0x18628c41803) (leaf 0xca58d240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xf15db256)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xe214426811) (leaf 0x15aeae292)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x124e42274)) (leaf 0x1ca334648c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x10ae0e41a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x185703604)) (leaf 0x620bc1682b))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13ee76282)) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0xd95ab248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 14 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 43 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 28 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(prev h 22 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 37 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 18 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 33 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 25 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 40 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xdbdb035e)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xca15422843) (leaf 0x14167b4f4)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x10d613266)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1578fe)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xf45e1258)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15e6b5294)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13b846)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21d432855) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xe65c5388)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x14ce9228a)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x117e2826c)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xf61b43582b) (leaf 0x1da394668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x101dfc260)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1706d929e)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x13f84e)) (leaf 0x1e6354698c3)) (.fork (leaf 0x1922a444809) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 12 4 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 41 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 26 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 19 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 15 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 29 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 23 3 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xe0dba372)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xd212422809) (leaf 0x146685286)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x111e1c436)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1d21a433865) (leaf 0x1de33c5788f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xfbdf025c)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x165ec4298)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12f65727a)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11f88e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xecdd2254)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x148860)) (leaf 0x1ee3cc718b3))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x11fe38270)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x10a16d) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x107607262)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1538f6)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x13ae6e4da)) (leaf 0x1f23646b859)) (.fork (leaf 0x19e2bc4888f) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 13 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 42 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 27 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 21 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 36 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 17 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [123, 113, 89] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(inc h 31 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 24 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 39 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xdedb624c)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1438d6)) (leaf 0x1ea3a4728a5))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x10fe18268)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x2bb)) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xf85e925a)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x161ebc576)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x13c8c8)) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1298a2)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x15069928c)) (leaf 0x1e23bc678af))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11be3026e)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1da1b435865) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x103e003fe)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x10815f) (leaf 0x176ee65ca)) (leaf 0xba1540e815))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x13866927e)) (leaf 0x1b235c698c7)) (.fork (leaf 0x19a2b44688b) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 13 3 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 27 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(start h 5 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 20 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 30 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 23 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 38 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0xe3dc024e)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x14968b288)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x114e22442)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1d21a433829) (leaf 0x17e2dc578a7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xfedf63ea)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x14e8ec)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13365f27c)) (leaf 0x1a233c64851)) (.fork (leaf 0x14624c41803) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xf05d9256)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x159eac292)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x13a844)) (leaf 0x1ca334628c3)) (.fork (leaf 0x108a0f) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x10a60d418)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x184f022aa)) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13de744e6)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16228448889) (leaf 0xd85a9248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 14 6 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 28 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 22 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 37 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 18 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 25 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 40 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xdcdb2362)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0xca15426845) (leaf 0x14267d4f8)) (leaf 0x1d2394718c5))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x10e615266)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x2b3)) (leaf 0xa213c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12d82a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xea15429815) (leaf 0x14b866)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12964b276)) (leaf 0x1a232462889)) (.fork (leaf 0xea1942a835) (leaf 0xc05792f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0xe75c738c)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x14685c)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1378be)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe21b43584d) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x102dfe3fa)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1736df2a0)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x13766727e)) (leaf 0x1e635c69893)) (.fork (leaf 0x19626c45883) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 12 6 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 41 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 26 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(start h 1 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 34 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(prev h 15 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 23 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 38 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xe2dbe24e)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x148689288)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x113e2043e)) (leaf 0x1722dc4c839)) (.fork (leaf 0xf21a433849) (leaf 0x17a2ec4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xfcdf23e2)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x168eca29a)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x13165b27a)) (leaf 0x1c2344678cd)) (.fork (leaf 0x2022043c861) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xee5d53a8)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1576a7290)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x121e3c272)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1ac3382f) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x10960b414)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1548f8)) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13be704de)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 43 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 28 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 21 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 52 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 36 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 17 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 32 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(prev h 25 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xdfdb836e)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x145683286)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x110e1a432)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe21a433865) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x12e8ac)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14c8e8)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x12d653278)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xeadce252)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x152e9e28e)) (leaf 0x1de39c6786f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11de34270)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1da1b43584d) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x105e04262)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1528f4)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x139e6c280)) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 13 5 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 42 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 27 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 35 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 16 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 46 4 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 31 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 24 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 39 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x128820)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1458da)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1368bc)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1d21e434865) (leaf 0x17e2ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0xffdf83ee)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14f86e)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13466127c)) (leaf 0x1a233464851)) (.fork (leaf 0x15224444809) (leaf 0xcb58f240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xf25dd256)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x14a864)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x125643484)) (leaf 0x1ca33462845)) (.fork (leaf 0xea1cc32855) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1338b6)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1568fc)) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x142854)) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(pinD h 29 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(prev h 22 6 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 37 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 18 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 33 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c6514cb5853a1c3414f4cb3953a0c9c54f4cb195ba0e4456f4caf8d4216743a5859a995b179435c4cab95da2f9c5774ca9891218b2650cca10d31329e287850d179532963408ca38912145a64ec5cf19393286220872d0885327e285850917952eb65d68bca991b0e9c34f8551092a323264ec5cd1795326e26a873b09ad32662d785b10d71325e34d84b30e7612c264ac3070e1a0c22649c6a50ea2176a648c5a30e961682647c6a918e2307a646c5050a7d322e34e85050d02145a644c5d31795321e28286ac990b2f9c1cf4c83820a11e43534c8180f61a7420886a498ff075c34f4c7d979e31bc2c185a898f71a9c181830b16b20c8c5e64c798d3a1a0c28b4c7797aa13fc236846898eb121426a4c73892631a2638c6090c162f2a637c5b30b5a2f3a636c67f0d5931ae35083dd0b66167a634c4850c1611a2633c4dd0e721362632c0d901b62f32631c69d03761be40db4c61850a0a045e44c5f858e317603280a898b70b1c03980a898b309841338bcc98af2c3458e4c13982625d262acc1312e5314e609897098a3304c4b74c4f982625b2607cc0f11193136607888a9897303c4444c49981e221a623cc0f11092ff65fe887e988b2ff443e4c4397fa21ea620cbfd10f130fe5fe887697df2fbc4304c3d97de217a61dcbef10b930e65f7885a986f2fbc42c4c3598222142619cbfb0ff530c65fd87f8985f2fec3fb4c2d97f61fd2615cc070fb1300660087c8985330043e34c0398061eea5fbcc030f71302e3d58c0b17ee1e72613cc0b0f31309634a804c98471a4401b4c21842616043534c1f8d5219fc2c5862c983b137439384da983711fc26d4c1989c211cc25c4c1788b6117435c4c1581a21a62609c96917ae25aa5f9c6a104a62ce412d4bed881e1a925f7c85517aa215a5fec87310ea2fe6245848d0d3a045c3544bf590c61bcc4324bf1911e22445ffc13109321a6a607c88117ba220a5cdc841107e1bac40a4c05905202dc4154c11982220ec414882b180a30446048bfb10762e6c3f587fb101a30445fd8c0710762e6c41e88211046205440487f9181e1fa2602c7ff0dce20025cdc82b10521f8436f87e2982330445cd8bfb0ffa30243f78c050fbe30043e78bff17e22fd45fc8bfd17de2fb458d8b190ebd2fb65f6876c97df2fbc3bd4bfd97fa1e125fccbf90f252fd65fa87a297e32fc43d94bff97fe1f025cdcbfb1812301c6008c031022204c3ff88010ff61fac3f687e10fc61f6c3e487bb17362fdc5f9879b0f3a1e5c3c58b9d0f112e6e3d587a50f4e031c5cd4c1197f630246038825104e2054606880d0ff61fb4607c7d90fa21b643e94c0d902a1ffc37288009817302c3c38bd10f11302e5f9878a973710fc34c4bfb8fe22f6c3f94c09980e30143ee4c07980e30245fd8bf717e61eb43d787a70f361e743cb878b17361e22604cc030f79301e60087ca980b30146018bff0f7d301660087cc98071ed45ec87b698031f0c5e987c497ff2fc45fd87b097e32fd45f887a097eb2fe45fa879097f32ff45fc878297fb2ff45ff8b19162e1d725ffcbed0ed52ff65f7877897f72fc45fb879e97e32fd45f8878e97eb2fe45fa878097f32fe45fd8b17162a1d6a5fdcbed0ed12fe65f7877697ef2fc45f9878c97e32fd45f8877e97eb2fd45fb8b1516261d625fbcbed0ecd2fd65f7877497e72fc43be8bf317ea2c44587875497eb2fb43b14bf397de1dc25f8cbf117e62c4c588875697e72fb43b24bf18ee62fbe34a876e97db1a443b04beb80121c840054be980121c7c0054be780121c740054be580121c6c0054be380121c5c0054be180121c1c0054bdf800a1b240034bdd800a1b1c0034bdb800a1b140034bd9800a1b0c0034bd780021b040014bd580021afc0014bd380021af40014bd180021aec0014bcf8d2e1a4c35a4bcd8d2a1a443594bcb8d261a5c3584bc98d221a543574bc78cc6002a5e2c58f000d2f0e2ba8002978315cc0054bbf891e001a5dec46700052eee2328002977310740034bb78836001a5dac419000d2ece20b8006976310540034baf8826001a5d6c3ff00052eae1fd800697530fe40034ba787ee001a5d2c3f5000d2e8e1f9800697430f3c0014b9f879a000a5cec3cb00052e6e1e480029733001c1e38004972f001c1e28004972b001c1e180049727001c1e080049723001c1df8004971f001c1de8004971b000c1dd80009717000c1dc80009713000c1db8000970f000c1da8000970b000c1d980009707000c1d88000970300241d7800a96ff0eb40044b7d875600225bdc39d00112de61cd800896ef0e640044b7586f200225b9c2db00112dc6116800496df08ac0024b6d845200125b5c22700092da6112800496cf088c0024b65844200125b1c21f00092d860ff800096bf07f40004b5d83f200225adc12100092d6608f800496af04740024b55823600125a9c11900092d460778000969f022c0024b4d811200125a5c08700092d260428004968f020c0024b45810200125a1c07f00092d0603e8004967f016c0024b3d80b2001259dc05700092ce602a8004966f014c0024b3580a20012599c02100012cc6002801f000d2cbe002801d000d2cb6002801b000d2cae0028019000d2ca60028017000d2c9e0028015000d2c96000801300052c8e000801100052c86000800f00052c7e000800d0005) (q (ReplayFast.packedGroup 6 0x380e5ed841e9c03176c3524dff97ae08026fecbd907f937ee18186a69bf32f540784df7852e1a8a6fac29b0d4537ce14e86a29be30a843514be397c60b726f7c29f0d4537b65ee84909bd72f4c02f4de984a61a826f3cbd10045379612886a09bc70c2c3534de186021a9a6efc3070d4d377618286a69bb70c243534dd9863a1aa26ebc31b0d51375618c86a89ba72f740914be597ca0dea6e8c1610d35373e0ad869a9b9b2f6402e4dcb82ae1a6a6e4c15d0d35371e0af869a9b8b0d2c3554dc397aa11a26e0c1b50d3936fe0db869c9b7b06cc34e4be197c207ea6ddc1b90d3936e612d86a09b6f09643504db584aa1a826d9c6210d4d36c631186a69b5f12dc34d4dad89621a6a6d5c4b90d3536a6259869a9b4f18943534be997d21a326d2c59f0d41368e33486ac9b432fac3474d9f8a7e1a7a6cec61b0d4d366e06786989b33033434c4d97888e1a626cac44b0d31364e22086989b23110c34c4d8f8a821a7a6c6c4450d31362629d869e9aeb14dc34f4d8b86520cbc35b4d598d4e19346938cfc980300d401986a107c21a6a61dcc3b180221244258841107e2e6c0708829105e20646ac87ff013a2002600cc011052362c6ba8d891ab2206c4018c2d1a8a2fc46148bf71aaa309c3ca86cf0f2d362e60088291aea205440c8d591b131ffc04a88009b0f28ac6738a2c9b0b1a7c29c873f0a79360e0ac869a9b03230c27388c49aff0ba45e44d7d81a61a626bdcbd10b260fb41e84c1b89c2306a633cc67177e138c5e74d798d561c441a54d559aaa1ea2600cc01106532c66588ae29aef32c45704d75980220d25f8cbf10fa935166a287e4967f1a840178b3f04a935ce0d386f5035535c64ed826913b9350e5e982851a8535be4898529122935b651585dd14592d9e350825316ce09526b5cc61057e0ae26b4c4eb03122f3c6b3cbdf179935964a78c311299358e490892312262454483870511fd35864ed85b513b9357e28b869c9abb095c3504d5b81521b840534c0b8aca14da61ac42d0a6d301632f83710d513036350825b0d9a095a5fdc20f05313026353820f071e0c0a603c0b10d9a02b2608c69d081a31e2618c5690d3e07c40f9869d0ade1a62619c40d08812fbe24484d497fb0aac2ee86a2981f2f441e84c838206320c34d4bf593b609d44ee4d579aae2fd46078bfd187a21c45f78c33186230446038c0917f6214441f88530ffe303460287ff107e028c3e84c058fb21fb460288010ffe210441f87e10fc602d421e8698980b1fec3f487f9101e20846028836986330c44048c3517362072619cc35173630cc41088391822214a5facd4b1135355e45788ad1aae22745fa889e9aaf30f44368c45189a300e6a58898987b30f46018c011072355c61988229807213c6008833105220ac42688410dda20fa600cd57103e20746068d59985e20126abcc2f1862202a617cc2f1aae35646008c031aaa302a6accbf10fad355e6a287e69aab1e941f887a69aa7256c5f0895c9aa326545ef89969a5f268c69789a304722692697c6a10b2a2692660ccc10d32296c1698a5c9983296c6608a5c9a9f353c69786a7156e193c55a4d4f8d42353c69786a7156a194455b4d4f8d362ad41b18ab69a5f2ad46798ab6996332c456f8d2715b932c63538cb115be34bc56e4cb199621ab2615cafd17d22bfa6a6cb0517d62c1a619cc31101e30cc6a28c090fd530c66188d4d17e230aa6a6cd450fd12fc63e880710fa5352e4478d4b111e2fc434f849f1121352e34d8891026a1aaa6a4c6a5130e16344c44d478d3a12242af851e9a8b1f8464087e299171a74244855f1915350e033805e9a832f3c5ed8bcc9a7f0f6425d4d3d953a0ce454f4d3b84fa16d43504d39953a0cb454f4bb78d322ecc5db84429a6f062c35b4bbf89aa2efc26c4d3584fe09dc5e64d338d5a1d3c3344d3183761a72697c3811a5b349c3534d2b8aca1102694c4b50d352ffe5ff849f0d3d349e33983850d59349634c8445175e348e2288bce9a43063c0c88bc897e71a8412d8bf30d4e0c2c1818b6f1a39347e632802d015534765ac8bcc9a370d3c1ac86b69a33152c2a4854f0d3600c40554d178db606a268ac1bf01f606aa689c0ad01661544018869a9a2331945e6802d0165343e1c481c3034d34360c8805e9a1706fc0c780f30355342604986989a0f1a9c1aa82e70605341619183251799340e1a8835b0d6d34062df85c1179d2ebe34c8445175e110267fcc5904a933f630e86a699f707045e64cf980de02a267bca9d0c7a2a7a67ac1a50daa06a2679c3570d5533c607e8c9499df13d427986b8991317546444ce58d3e15446724cb195ba2b7c65886770d4533b634f85610a0a14f2675c6a906da0d2a674c5510a71339e2f485e3179d339634f84950842159429d4ce3871e0a62670c8c911bd337e48981c5122933762e686a499b7035434c4cd98d3e12542a04cd78b1619746484ca58d3a15b4203850b1949335619f86b699a7126c668c46f08d1333e5648be51595333664e86a49997035c34c4bed8d321b740684c8199022fb434c4cc993fa2842663ca6717c629a2661cae919853316290869c995732ac5794cc399562bc265accb50d4533062fc86a4997f124c2428c76997b111c39284489973085465c4cbb8cf615ac3474cb98afe1a9a652cca50d3932de27d84689947) (ReplayFast.packedGroup 6 0x19346354eeb97fa2f32774c31f0d6d3b9e249849717953b9647889069dc70fbc66b4ee18d3217cc34c840d07de364a76fc69d08fa149470d4d959b2a1ca46c64d978d32113c2018d969da315447684d2d872634b276ec5bb0b721ae276dc54919b13b6604b809917913b5e61082110d453b56350835d006237a26dfcdc10dee36fa769c5491da312542a14ecf990202ec6c94ecd980a0db42d04ecb81da03ac35b4ec9894a04bc6ba4ec79aea1cf47034ec587aa303a761c4a309422f2a760c12d17913afe24e849b17953af61eb8c0e9d770b8c1708bc89d73009c67c4eb7822237e275ac0f5024a37e2759cdb50e1636da758c49b19a13abe2ff860117953ab659b8b3b015d3aae5e48d211c4d3aa631c863b179d3a9e09c812b0d362ffc6744ea58d3605d40178e229d4708dc04c8e8e9aff0b9c6bf4cf983c633e2750c1ed03ee1ada74fc6a702020d841078c090e32378274ec2051bfd3a6e01380990252379a62fc54f0a96025c62f4e9983ba07ac7034e978d360d840808dcb0df6360a74ac17102ea2f32749c06f1c212fee350820f06c237a2693c6a31a4e19c435386a318c20af45fd4cbb80c632ea693cd2707221a9a748c69b03c603d46c14e8f805204ec6f34e8d859217b43514e8b848a091c5e44e898c0a181c5e54c21984215f43504e878d3e12542a48d9e9d0b1a7c25184311ae93a0e05886d701553a060728e7f80d602b25f8ca7714a62fc273eca2f148139ee5028a209cf3281450d4e7793c227d273ac9b7139535464db89d09aa7354c6a84e35923224b271ec919126531467198902989f23b44814c4b91da242261bcc3711bd352e6a588ba9c77228c45d4e419a9622d2721c8a31169391671f8e45146138fe71f8e43143938fe71f8e41140d38fe6b28e3f13ed35966a48d6513c535266978d49139934be6978e3b1896313c4bf4d2f9a5e26e271dce3b18a238f44a24e3b9c7238ec4974e399c6e38e448d4e379c6638dc4824e339c6638d44774e33986e38cc4704c37987e30dc4654c3f9a9630fc45b4d4b988e352c4524d1f96562ca40498d1e9c9338a416a4d4184fe16dc2de82771a8135a627481851ad132c634f84a30aca10ac29b4cb7894218045ea848508e232da669cbd50c0e14346694c2b85b200ea6a7c377009d30be1d48038988b31146174d45988a20bc6a28d4f108d311e6228c47185620c2660ccc11961333e6678e489ce733047244e7195322aa2737ca9b154d39b654c8aa69cd729f45464e6994fa2a2a733ca4b17ed39965138a3c9cc728a451d4e61944e28ea72fc9fd142539764eb89ec9cb727644f64e5993b227ba72bcc391385304e49c8c129cab24ec6094e5392222492728c90f1249393e4888926987b239c47c4d579aae235a61dcd5711a930be4178c46988b31146178806988b200c40d4c5795ea315a626caf515f1393672688be9807393445e4d579c9a355c4604c499892229a726ce4d180631346228c3b187a21ba726cc491155392e62488a898af2bdc62b4cab95d632aa658cadb1961392656c8cb09aef2b5c6bb4e4795aa35da667cab3199d33065588cce9aab2abc6aa4c27955a309a5fbca5917ed30a652b8c28998f29546638cc114c1331e6638a6c9c8b2864721ca031c8327cc71fc9df1acb27246a4cd2f136930e64c28c389883260c6204c439302310a6a8c97d189534be6278d2f1aa225ec6a4898a9aa335444cc4d2f9a5e269a609c94b182531564a48c5498a7251c6294d5392863142627ce3d189e354c4a08d6512a1354e6a9895e9c7b24ac71dc9171c73240471bc8eb1c6b2374719c8c7186f22cc61fcd4b1141311e4228d449a97353c6a58c47187e219c4218c369a97352c4494d4f905a30ae4018816985b1e5c6164d4d8f2a30b262bcc571a9a30ac5814d4d9a9a2c2a62bcc571a9e30ac5804d4f9a9a2c22667cccf158e353c55e4ccf999e2b426aacd55158a353c55d4d55999e2b3a613cc271586353c55c4c27999e2b325fbcbf7198229925fbccc714e130a66148cc114c530a66638a6e97e32fc46608a5e97e3331c5354c3998722fc46a4899297e335444d04c399a5e26ba620cc41187235244c84c399aa2267a620cd2f1359310e6218c411a92263a620cd511339310e69789aa9897312c6218d491319310e6a8899a989734bc4d44c139826312c6b289589897354c4b34c5598aa312c6b289569897354c4b24c5398a6312c6b289549897354c4b14c5198a2312c6b289529897354c4b04c499892312c61d886b188531266a588969a8b35146248c41187221a26a2cd4b112930b66168d4517e230a45fb8c271aa938c617986a905d6180c3534e2f957e30145604e2d8c0e11c427f8dc29c5729441618a4e9c5317d43524d0d97a601e46864e2797aa04dc08780f0986b1a7c2b28c349a7f1a6c2718d3e9c4b2f4c047807900bd345e0df80fb1a2e3452668cbd519a132ee5e98d0c99e31a9c1928cf097d72fac65d4c1998321a6a634cbd518d131ce5ea8c729c471a6c0ad86ef02b9336e2b88beb0cc217ec3474bed97da336a64acc950d4d32fe3058cbe9c4314ec34f4e1f97b6023270ec3170d51386e28f869c9c33146c34e4e178a3a1a7270ac5190d39384e25d869a9c230a643514e0f8c3e1a9a706c62f0d51382e31886a89c1318b43544e078a7a1a7a702c5390d3d))) (q (ReplayFast.packedGroup 6 0x338478a88b09fdf3fbc3528d6d0d452d1634c8d7d0da6332a5a0cb41168a069a603c069180d3fe65198ff79eea290c6634ff59fe235d27f9c63f153d36fe6df869c969f2d245a781a6968f2d1c5a581a69a8b138c6a24ff18a0614045e54fef94560ac45164fed965e2cb477e4d239a4611327f5c5610d313fa66c487451c0934ee4ed8d3b13b93f9e4ee89db04f23f966b086a09fc7276c6b0824b0d413f864ed871313b939f673e8f029fbf1a7c24a8fdd8abe367a7edc6ab06ba12946e24fd98d3637443688dc69faf1a7c6ba872f1b3d3f5670b87371c313f4e11c85950d413f465b68bcc9e4728ac7918a2c9f9f1a7447e8d6f1f9b241c48e4fcb871e01bc0d64bf1902a2fc27e4c02b02ea058a67dc1bf19f53f1e01881e3014d3ae615f80991d71328e651869c98f31a74205850b18f13f160148de89f87037406f8d8b18c9358e4918d6311fa241a65eccbd0d313f06102825c97372e6c7858bce9f7f0ccc35b4db581ea058a66aca9d153e34f466a4f6992263da448a4d5d8d4235743848db49f7b2ce459e80a6967f2d9c59f8bcc9f7728dc5518fb9948e2a546148fb79ee62a1a7dac69b025a3e927d9c54d0c922fa26ebc6a906de375a7d8c3350c7a1aa26cdc431085e2f2a6cccd990dc2366a75bc1371d6d30866418d9c9daf3b5c61086a09beb1a8c6f886d71be933a634f8ebf19d13ea65c38b831f521a7a7d7c5611abd3e9e7d386a69f5b010c5f64fa58d360d747d24fab9e6a2f645e64e859d0a1a7a7d4c5491d7e38127d3ce0f0e66369a7d2c0311b053e8e0168cff8d4208c467f4fa1892a1a6a7cfc02d1e953e7607a81e303453e6e35082c71da93e665ff8dc49f2f1a7c27e85491b093e560f381a29f271a8413d82c7005a36d27c8c5550aa200b40534c1f8cba307a7c7c02d17993e367c6869e9d0b157c7424f8d8abe3a1a7c5c5490a9e373a7c4c6a31be637c4033820517912eb60368df297872e845e18bac9f0f271c4f289e71ac226cc73a4f8581522d1c0554f83874e1a7a7c0c8c3118a06140c48bcc9a47113c6914b559b062d546e74b5783462d5c0d34db98d4208246dc4f7f87de36327bec0dd01be1ada7bdc0f3020e37e2769c5651da53026353835318113de65a58b4703412fc66228c471e6620a275ec42b093a0fac75e4e6797ba2f3a660c6570b623c1a6c7c4211b1d38be7178cc09c5738ac7334f039e0638ac5f84c279c5e309a663ce2b198d392e7798e4a9aa73c046a94d2f9de63c046a68d2f13a1310e7808c429c733bcc6a68e39126531067808c409caf3c0472b4c039de6300a624cef31891352e6a68ef31a9539367798e4c9a933bcc7808d4d1a9131467798d4d18a138de7798d4d1c6d38fe6a68f011de638fa6b2cd4d1de63c046b289f49c8335347798e409eef35347798e39125930de7798d4d186d30fe7798d4d187d311e7798d4d188d31167798d4d188938ce7798d4d1c66242261ecc3b187939ce7178e72999f38bc6674d559c5e3552735cf031cd539a67818e68985338ac6144bf79c5629345fb4f759e0629e27b9cf0314f532e62118425179530866108cb90d453dc606d802b01613dbe0898df89edb1a9c5e68d05041a37727b5cd83166e371a605cc0b0d3d31fe34f86e918fd3d7e66f89209a7f1a6c69f83d909c63d7a7b4c5330a622f3a7b3c0af0d9602b27b2c5c70b922f2a7b1cb6917993d8634d8e131ebf1ccc6944e978d3600c40f18e969a83276c6a089dc9ebb0b0401480a89eb7244c0e789149eb31a84133802d1b6d3d5e351806f071e37da7aac84108a620fa7a9cc8308ee06aa676c69f0a0a1a7c67685610e7a14da7a8c5fd1d5236c279ece891e7a2f2a7a7ca9d1e6a2a7a7a6cd4d1de630fc6c08ce09e9702ac36a80ae9e931aac1ae812b1b893d1e01882c719f13c361c78f0c9e8b1a7c6c48d9f0856329a7a1cd711e83273c4d889ba9e7732ac7238cc31e753cfe70a87411abd355e2c8859317953ce631e83370d513cf6353866f0af233f261dcef318763cf44588e8d1e72355a79ecc031aad3a3678a889c9e071aac5398e3114e93bce4318c8310c938be71786aa9e033c043518ef31e061a82715ce2b1d1a1a8279dcafb18ad3ce66248e4c9e6f360444f4e1d86da387279ac6450c862f3a799c84101c220fa798c0271bcd3cbe16280ed0159349634c8bcf07ca3492796c025007e379a795c58b0c653ca63278cf2992f1a6c3268477192d33ce67986a69e4f081c792c21d1bfd3c8e5b882b11799328634c840d19413c8622b84550d713bbe3508c6f1dde2f3a78fc4e108fa307278ec26f1799306634d84e108e630643918e129deb01d477a4bb597622ed46c84d4589c22f3a786c06f1e192e6e489852d122931166228b9b1a8930b660083df015135366a68c0118593c6e4dd89ce9e33230c27888c49e2f2a743228a9e966b02b459a80a89e2b230c0bc88c49e272a0c5494ba597de12245d24f11918613ac4624f0f91d223c2786c10103453c2e489852f12293c260808dda9e0f16943a485a69e0b230c27488c49e0725dc65c89789d1b293c7468a509e0325dc61089789dd30c847744ba5974a136a77fc02b17993bf6420883f1df703940748bcc9df3370c5e54ef7944628da77ac0611bd53bce4bb8ed712f13a6e0248e9a9de331bc5e785830b553bbe2bd8da49ddb) (q (ReplayFast.packedGroup 6 0xd041a18bcc9e3f157c78f50c9953a3cd454f50c789c211d46d750c583c2373a747c04701223a3a607d02917960fac6074de78052379a861d0292183159460587431b1142fe6b889b0a17b3f9c85dce751ced36666cc8698a13f244c84f8914a173159c6d04cab8d3e14147ef4c6780ee2f326fcc0f91bf13b764ed8edd13b9370e2418dc29bbf377c3534c1b98362f3c1f18c669c8b1a6c27183d91a5135364588e411a993bce5a68bcc9a9b338479b909a9e0317dc6d04f0389d213ac5e74f6f81ea3dba6cbc6990aca365a663c913213a24525d1cba3174e13627fdcbdb179d34960128d24a10716dc5e74e479c8e330a84dd09b21063fea850d0a12136420c6634e4da142420c84d8e4d1e063c046a68ef31c8a29027a6d09b21063d3273bd0a11ced34be84d90831c9a34ba71cd083213638e272fd0a11cbd33268508cc89a97420c6a54c51a106426c6284e37a106426c71b4e3fa142426c8418e4d1c7d39068418e409eef420c84d8f76986f420c84d8c36987f420c61f4c45a1063112670d09b19c138ce84d90831c6530f684d8c3c9877426c61d88e711f5428e8518caa9987428c66150b7a14227e285ad09b11c942ce84d88e2a16342844fd50af87b637f2692c03d1bcd365e34c84210be6365c6924d658d420b0476a4d49a13642848418d491cee42946b24f3ba146333c79d50ad99be23f279acfb117b63cd2855cbdf1a8942a648f88e9189d429e337806f0d4538f671e8c529b070d846c1506581f241927e8cb4d167a3f426f2c6a106c23792852cfe1138d428e35290a30d522b943448ae6a1472b947df8ae6a14327c485089f10b8a1a92850c2870d45358e4868d62a13f14a40e5869ca13b073c0e68bcca137236484c88da9ebf1a7447f890b1ebd42660ca869f0a0e064c34e5097874a1ab26efcde30dea377a84ac5651e8933fe0178cfea1273edc54a4fc5858e3f12760c1331d81345e68b908ea12338d46a9508f99f62f3403681aaa11b1a9c31c8fa6a117244c0e48914a1131c4415c5087908220fc23184610d714216167809305712fc6841869910563ccc61f4e2781f2389a698ccfb1a61311e8418c4717e1420e3ff809d10014206479890720bd41fe7ba89d29e131a9c1aa8f08a0fb040481b4f5581fe0692623cc47188a3d544154cfd9906040467e4c7b8d4e2f341068c7aa0f7036c7415079967a3a0a83bc69f0a96361269ac9db1a6a277283acc53123a24c2733c9db1cce27726f6c52b1bd931fe0c68c7ea0e703dc6fd4b499c222d246f84cc79c9a331c7798f011a9a39145224c539c9a314a6a9ce4d1aa531567268c549cab393472a4c139c9a304a6a4ce4d1a9135967268d64a0e31a9c1c781011bc21c646fd4ebb8d4e2f2407b86a71d76341464a506f858e1a8a836c0a1008e379a741c02b1d0538b62418e2c986b1a7c2508c34a0d71aac16f906986aa37126edc6a701fe0c946ed50679ada285a787c9211ac635bc7875065871e068a7d8cfb11e722f32718ce310d55418e46184f711892efe1f78565177d41864ed85bd13b9417e66f891c9f573ce47d54ee19dc215b434c505d86be3ca43504e0d8d5238243a98e0ca0b713e47c6505987ce16f42d14f1d8ada12242914bf593b627745fa8f1ca0af151c2a986b8a0ab0f9c27184d8a0a72f7c5e74fab9f623eaa5a9c069016538763548e1d06da2d4c6ec50518812364a70ece1d0d51413e5c28b89092611bc241903e99a3181c668504d838606f435b4b4580ee2d12825c5450aba367a680c9db1a022772824c0d9180d411e2438dc2a08b40643564e4d927e079c49e4e6b9cd6393482188b89c9b393446850439186231438088b0a0831094762503f9d123be26cecd9d0ea633f281ecd2d0cde37ca81dc45908be2f3a81ccd2d06fa368a7b7c18f05e23dba81bc06f03c640d60d190338e0606826e8c69b1802078c6e84b658d3e157c2528d7496c72d8c5b28deea0632dc45b58dee98bb2f2476c8c5ca05f08646ff502d89fa0e94356502b858e00c46ad4db18d4e383c3a38db0a05310a42158bca9c3f05dc0b986b696831a943a68e00968f2d1c5a78b411c3d409e5118a95146e40147db5025913e38ec34d88cd119e3c544588e42a02f0fbc80b50238842150a810c5cd0d49407e5198a351ada285c73c4cad8bbe32b280ec69b09c211d46d5501b8b161a9280cc5d10d49405e2b68bee99431a642f98ca0a02b06a436d81aaa027244c0e6891498871a8c6f786db1be1393e2b08d749ca7394c7278913122a242c47f870511f93dce04d809d1c0938ae7158f7297ef2fdc7b94e6997ee39a2629cc531885300e60188d09cd739344694f739ee639aa61ccf73151131066208f0118722712808cc4113813dd662089be998f331c7ba4c29949230a27dfc6a50d160e5c34e4f519ea21a9a79ecf3d0d4d349e33a8d269e4f08f41408f269d271a8c1c78e929b1f1a7c2b28d8e9db73b6c34f4e8f84763a3a803c23f200d3ffe0238ffe9ccf16dc69a85bd1ccd34e654e8a9f1a723efa75bc2f11d6d3b1e763869e9d673acc3504e3b9c9638ea6bec69900ee35f2807cbd517913cfe79f869ca01b0bbc1788bc8a01719bc35650098abe1414768500785de3c92802ca471851400e2e186aca00338ac7344fff812204a47984ffd99ee1aa27f3cfe71a761ada7fdcc3f186e) (ReplayFast.packedGroup 6 0x3d7c4868f0e9c1b1aa432e8e0c9c0b079c84c81d11c0946a634d835502023a540958dc6a20b170c3524e33988e392c45c90ed11e638cc8828ce0a34f0bc41778ed8a18b431434d51099d8644228d2caa31e77355479d4d33874a34ca60cc69b092a3062880ce3722013dde47f8f769b8f371c34d4c1582d23052836cbc91d1641b28d1c69910563ccc72051a188523b1a8b7cd7f22dd44c64d89130a33f09cc5f24f819f02360434d519d8d560dcc6bf8d78a3370a0c8224e3d8d02100429150ad8b861a9271cc06f03c640aa87bc8150d3220ac7998e5e99c3311c72588b921da390c67090f711d238dc71c90ad1c79466604e809b1c41465e1ee8f60a32b3afc8a651939d7a2f2a8a7d14f168d3b462b28ed0a32303fc0d0504798e2411a8c7c0ff231b07340d0518b8c9a1a82811c5610a0a408a674d099031a33a288cc1e3223146266648e60981b0d3c1328c0ca30f100c7005185874a1a942e186aca3070e547be518199f609c4826517f82563a540b7517d9a8a137a8bad15522ea311a819c1e7206545ee2718dae990b0e546424ff18d3a3fc47d751799ef6086c5e65177884220528bacce5102945ce6c68baf21c52d1e67d8b47179945c617e82fb19e9389e0c78e26a2df2f246908e26a2db15448b650238aa2408a6ebc6a9022a375a8b6ccb91c0945ae67d8c62a2d305f40bd86b69f2b3fdc86b8a32a06740cc7ca51679db20ae28b2cb590341458e2a884211c4141a60959068a2a304ec8a851618ab6367a5f1c0df17c5457e5558d54a2bb042c6eb515b821605ba70ccd2d1f4d385670a8e190e8a1a727f9cff31539308e6008c22968f01a45a3515996d233ea871c6350c6e438a8abc1e70aa202a27e6c8f11f9a433a8aace3b1b0243b2619c5611865454e0f380a6968b1a6406c8b44a29f06fc8a75151826e2f228a7c0ff19e93a8e0248ea2a29b13f42a49148a297170c3524d7d8d3203646be51499c0a1cc46cf5147923a31528a2d145074a1aaa8a2c6ad0b861a9288ecf752239450e22980b2a28300c416080aaa27f103470b4c1582ca3052602cc050d5544f640a8bf0a27727a48585139a12235bc72f4c9f993e2eec60851359cbe314489a51379ac226ca89acd6f21213f660b88fd8a2671a6c0f18fa4a263271c6b090ba9a033c2c7ad90e897eb2fd45ed8d00a25f32e483b512d86aa04041c7830c98af15346cf50a3a146315a890d1210d3d331634e855f09f23312771c5f31dc537761ae8ddca20338f48808e38a25715942508ec3205241426eec0311bb941061f69040a253024c7705127946630a263fc69f03de31fa6e4c5651b913c1e80889d2998b1a7423e852519893bc66378ef107ce3c1a5f7c55f09460fa45f74ef99d863be27b7c12d1edd44967618bcb07da157c5f74edf96aa2f326b2c6a1046e3592706c6a9091238325d1cba3179d3316662872b1dbd3f3e7e790cea247210481d883ea2433114623882b102a363e2a58d8ea23f3114721511d93a6446e4f490b49a47285473c4f05918623147828f81105635a45ef83ef0be6100c21085651a45441e8838a08a23300c416080a8a22f2104765883e99431a641f7856d194144567a389b0a22734945e45111885e366c7618e2c9c1b1aa4343858b1c1943de47488f1189643da887cf7d1ecd354e46181871189397e4748e37212242b47bb4ee983c23ba2620cf0b21d343a44614fab953a3eac54f504f971a14248274e559caa3102609cc131881395e72a8e56989b304c72b50a3a1463132858d0b11cbd42a68588a0ea16b42c45064c03980642d2735ce6b2169315649b8c54a167233c8594e4f9c9e1a7a877d0ef0d3d430e861869e9a27079c68950f1a1e21a7a860d0c10d3d431e863869a9f8b3f14350505ba0b61a7a793c2e11e4d3af62c98ebc9d63140430084871d6130961f88c24a20b44148544e359c6a354a886c33b067a3192651c69d0a06102c2af8ca29f5b1a6406d8fac9c4b018c71250ff908220fc87f8efc9f5f1a742068fae9bff085c6ff4d0d80ce34327bbcf771aa5432e8658a9ca103247471e5105a20a4202629ca15143d38e671c8c5298ff1a7c0ec8c7e973f2e7c5e54f018ae23c02885cce1189538d66288cdf1c6937261f484d49e7f1a74343840d0ada122479f4dc79b8e1b2c6e45025a04a42ca85bc9e7216d44262af8fd6a20f26ec87d5105a20224726eec2c104b92df65be8b790d6d4396420883f21ca3bf26f1c6a71bc61bc46ee4e4fa052393a881c3e71bf944066b788fea107420c6a950ff97be40ea705c6a90c721614705505fa0be1a72862c173218943f661c8a949f0f276c2dc89dca107330c71a506193b6277483090829fc342dc7f08f86a1f7273c8734feba1f2024c7f550f9813a026c6ba50f7a152337c48e50f5813a07546ba4d838d3600c46c150f3926a31527d8ca9d1f622a7a878c4f90a96381a877c55f1fe23f5a876c8cd216543ae1308db8a1d335a446250e793ca42da872cbdd2075438e60b8ea8a1c3390c67050df83da2f82865d0cb153d43760d286ef034d39de67088f2998733846274d779aee330a733ce751cce39da86dc9bd139d43666279090a1af287c86ac9e5216e28225cdccc717be2e6a869c8c3118a3e045ed8f02a15323cc47e8fcf120e42a2868ca1f1ff1433e4988c52a19b33844798906a197)))) (q (q (ReplayFast.packedGroup 6 0x40949409120a5071aac1ae8dc4a0bf417c8675281899612fc45888c524ff22e48764da79b4e1a9a77ccb8517122e342868ef8a3571a8401882c723562cfa93ec6a104763f1291bc6a3246e3a4a8f0d1e101593016602836f092a13626cecd9d0d4d49ee24a84a520d61a6a93cc3a70d5549de1d38d74a4eb062c273869a9f4302740f18fa1245d336634f856519b149ce4858920a1b3353486c50fb938e358487d517d892a45f2811cebf20453fee8318ffaa4e314146d1526f9a5a429c7085173a2e61a627b4cc811a552ea634c8b9307ca2ea42d14ba397461a6a6b3c0e9014d40e663092009d6b043c75a4dff840637fa90dd21b0d3536ce51582a7145936de1308db69b4f369c39a8db29b2b365434c51cda39a28b27dfcfbf2071360e34d81011b05422e8458d671ed149b62a4806f20c949ae696837f245149a6072806b014d499e35082c700622fea6fbc2ad1bed3ebe34e85051f5d2e8e1ef8da8992f1a6c2a48c969f873f0c19583311ef92efe5df8ba2a4cb2f2c6ab90409ad323144618913122a427c2998d6897532ebc6c68ba9179d498e7738dc2a4c311dc9184e0f9dae083c3538ea90bfa383a92fcdbd212149767a486a89b7b427c6de5195a32a1a7a92dcfdb0d35496616f8d78a34b2a5473791a49b6f08246db4dad8e7a36b2675ce310bfa33aa6e9c89f113a05340a88dd2976333c490891b7965e46da619c6990be630ca7fac55f1fe9386e70d8bb11abd495e8a48698a4ab1a6c1ef8c969b7b35bc7b4869d17b2422c5e64b4396862d2c6de4ffb9e323fec7c04d918d320fbc2f9856d081a3642886d10d1ef9494e6c38bd91dd5494634d812b2265493e353820d0646377a924d2490d5949367ad90132259492e2e186aca4933a243389228a48f0afc8db521199e248427ffc2471ffd49168f891b6a48710942118e88a4830dac1b986b6a47f0b3415d9088a47b1a841ae803116cd3706640840d1b81482e9058bce9b7f2d0c6df523b9fee348e6918a34a4730fb466b5237840e45ba786d09909fa3c3291ac6150c0a184491852338b861a92908c6a7179a341490852318d363afc6d44c7587de197463a4de196d22dc46f0522f83ce074c7104beb8cb22faa916c6a706aa33c28dbcc65236e2f3281fcb8d1712320c080903f0d4d2fae2fd8bea9e1b078c786509b9eca1ab26a6cc471a993d367a6909b0d353efe7df86a90d121a92762c5931d8938ce5cb8b951e66448c34c4f0b99be3c2c34e4c039806230c7358c49113e227437f88c499c31a6c5ff813c9e531a847948364a3fb0c948fe5101a20233828d7cb85235d406e1678e29203632426dccdb90d4130de61b8e32a08f2e14823506da2a241b28e2cc3723894426884869ea4574614355516da2da1a7a895d12b0d3134262f78d089e933d243554b45968a1a628dad1b50d5547062a491c0a0d341a4355514da29a1a7a606c23118193b462108ed0986730cc34c5163a2c61a7a820c4a32081363e6c7869e9bbb08dc6ee4c5798ae1a7a914c6ad0ea2368a7eacfd50d39479e8f3869e98d312846344e2785d2389a7f4cfe90d3d3a6e1218e9aa293452434f4e2583223892775ceeb145545568aa9024a44f2e1c5c68c9d0d5948961d286aaa4472cac5938f80a4432cc45968f80a43f3004054521d83ce152c59a4f9d9a5a19c48538f9ca097412c34f4c29985228cc51a8d6d140239e290dc55123b52fa6325866d17d1480690086a2a37b0a9c8de50e197ba361a6a6cd4d21c130766a28c1c97d315645f452198d46083c6714ee98d4601bc7088df316ae2da45a35095a12a1a7a6eacb35229d3be623d846b1df1341e353838f1a0d44be34f84fd225d341e35382071a0d47b619391ec9bb31aa46ec86f91ba947f61918c6523fa07a47745217874e1a7a90ac24123c9484e5158ff89c3f0ab470f4b9f9c3e2f925ddcbbb173d342671485f31a124222908c20d1bc5483e0f78c3103ea3d1434c520d837e05c46e9512d85be2f34682820d22593bae5168fef1dd5482e23a8f509a571a641f4842b1a55482627e86711b45481e30b8f2a9b731a8c1048db916da310a902c6a3041e3a4a901c0bd016548061028e10a3ff320c81b51fd9d0639fc68251fb829a052405451f98d460afc03291f31ece37cc5a68f62a3ef036473f51f5a0622d8c6ea51f38d460afc0328e10a3e3080c8174bad8d460e241568baca3df101470051ed990632528f5c205200d47a61ae8d5ca3cf36243a18d74a3cb0afc84251e3a132141427e8d150d3947866c980e10899477e76c8f5d179147767a9838f1ab134fe34d8551092a34fa8edc69b092a4072698cd310d3947662e586aca3af3a243564c7388de31ca8eacd2d0706368a679c65119e5474e34f842120ed47468768d812049473e09784a50d3d4386458869b113a360487051cd8bc2179c35c51cb8bfa1a9a8e4cd6d140131a62868c68a38f1a7c27e8e86a38b38cc867515d8d522f34682915ca38728d47fb51c183ce01bc0d151bf841209725a2c1f5168946f61578d1aa377195435c4cff8d420d745938b2919fd46e6135904ca36f01ac7b35073a0e61a9a5f9c0651ecd2d265a48bf2a36b0dd483451b389fa2f2c74484711df146c67948dc49e930dbc7a451af890a3be28d6c1e319f62d1c07d8cf49a0f1a9c0808d06a3570b1c7c24f0f91e2) (q (ReplayFast.packedGroup 6 0x407e80f8d229b6f36dc3504b5b96b64592698cc4f19863fb48744c678d3a319c69851cf97fe473c34d4bbf8d320fbc5df8f7e9d4b1a6c095835d1d494bf654e8641153d3f9664e86ac9a6b34d47f24ec98d4208dc9334ed1884215947688ec90d354bee623928b113d3ace1608eb29eab06fc7aa52f9913a313a8aac8b122a94bde7fd8cc29c2b446c85a90a5139d3eb634c82cf1f59306e2b284951835385e70b84cd1c292e8e34d864d17454bd65c48b8b0a1e45b267cc2bf19f1377e35382df1bbd4bce6ca86a4a51f38c42fe928e96df0e9c3554b7196e22dba623cc4721da42cc8218e4296831a942068b40a5e306740cf80a8a5df13e47c652258bfa48943564eb3805a3aca846c6a70af64232976d0911f02330a975d10b20ea433c974ccdf1d894b9e7fb925314654b9615f8e92a5c743b47468c44a5c3330c7468c4e98ff049c63f5181871e40da6ecc6a906da37628bacc4522ea20aa6e4c4a31b913a4634d864d1d2146e68dc827319f546e68dc918097c744047af4b6f9b162dbc5f152df8d3e128c86052dd8d5617f41d286ac96831a942f98b40a4ab155c92a4e9187ae4982762c8fd1985357e34e855f1abd37b631d84ed1bd945fe1b7917ea1371a7447f8cdf18ef241c8a3525d89fa0e949244c45988a43b48599043223d455696888b921664a2c44f911ea5a738ec73b92c79b02227a944cc3d25114b5662591011ca64b2496a4e59989644047298f5f25a9352e9688d4aa16b27ac85a50a993d642a2858c9eb216140468088e58a24340444ea4f759eea3962966cf7513a9315648f8c54a19f247c86752d7921a2482601cc0311e94b1660188f69877300c61d4e6b9cd623d2880ce6b11ed312e7358c3a9e9b3d346254c4f9e9a313a71dcf4d11e5311e6238e3a9c97311c7254c45988a38ea96dcb9525b52fce5918bf297532e445d4503f970a40fa7facff50d3d30de61b9100a35f2e348d75025a04a1a7a89cd1390d3d4aee30592baa5674acc3555259a4b21aaa878d0f10d3d49b60f3926ca4134824356526f8cde49ba875d0eb0d413ece33c8fb2983f307c35450478a12411a686c09f1a1936361f88c310192363277cc6071df13ad60c78eb4a45f02749174c0d981a1a82820c593208147461f18d94977f2ebc5df52c39252311c7258e6b0d3220ac9618f3323a24b1496b8c1309f243cc9668f4d1f1a227a96cd2d90d5a0e9435552db9a8a11cc25e52d7a58a4b5a812c4251f5145de8bb882aa4c31a6c2a49260a0df0a04837509f9172427c87652d98d564b64812869f25b6125427e8d8f0d32024c11b91211c9639ac4948e871f1a3e5c34e92c7084a108c60990f325a64554945889d1d1e133492e8c7722da2f5c1d2909b0d463434352916f1d89479e71392cea04b4b6434f84fd25b612548908e4b1cd624a440a914d1f1a4b0c96391d125ad4b6e96c869f09fa4b6c8128c45188e20ac8e98814a5b71aac44f8c491cd64b6449492c5182643cc96992cd25b61a7c04e855f0d360d7401884fd23ce3b247488ed917ae3b0c2e786a4a5b74b6c34d92dd0d3e13f48e952dd9e8e42b435152db8d3e157c44f869910563ccc7a688150d3e152c34d81e309fa381c7eb84250846473c6c186a7074a492435252899ca64a2296cc3a70d554b5e60992d321e549767188c7124b94b568798c12a5134a2460952d391ee3d7a968cc451c954b3e3518c6124094b3647b88f31ac54b2e34e88ff19be49ca964c69d11fa35bc939508b81b201ac059509fa13e488c831908a9e3b10343438f1ca58f23fc34e8c3b19be3942962cc3b11ee394a961c69910563ccc6a54dad9b5a1a6a960c6a905be396a95fc1e703ba452263ac4a118e944e62508c0a98eb159463a4e379c6e44e2898d1310d4134361428d0ca57b0e9c7eb52bb890a307a95cc48519a53dde0968e9096931a9c35086a3041e0a0c5a45139a2723dda80fce7b203d449632e9124a3ff47fc34d4dfb9daa1a6a5b5cb6b1bf54ade34f8ec31b1d4ad65c98b8f0abe12248be4edf8d3608241ae8edea5670d540958d789f9703fc67d8fca9a47280473d8d2297e73b645f952b18d320fa42b28d94a55f230c462922309d643227f0cfe121cd49661b79258a55b12946bc4e75a0321ab285bd0e7216e429473a52aba446418c5cd52058d460b1c902506fa0de4802954c0251791304634e856d09063042953c5cf0d594a960319118a5473c5c6c34ce38d46019c6714dad9b5a36ba950cce70d494a7e0f18d14a53b31c4356529b80de343a94cc69b170e2e0c32683d724614a5e04e81d51ae94a5629681c50d394a4e2e186aca34b3edc8d2529184da46e2947d1b50d4d4a36946889f0aa24a3c355528da51a1aac1d286ac9f07036c01580b2a51b4a347c186aa9d8b4924353528587de15b4942528d8d4a170c35185cf0b9a40649469155188a20a43558ec300de0afc04984352112031468983ef0d423b146539290a27f1a0c89f52918aca49dc76185cf0d494a3e1d3869ea51b172c3524b5381b22d4a5b3c6a100620d74160823716cd4a2e4588d8124fd4a2678790f29a9b35346274f0397322e5478150e1a1c23baa8e6d1cd1455396e354821b0646376272cce591cb642944e94f7f9efe1a62943c4831fe1405e32e90169c87311c7215285881a17cc22650f1884e43c2940c89f1892) (ReplayFast.packedGroup 6 0x401477b92531b0e2ca424a8e871c8a159c3298b90a413498435386a924121a62737c6ab074e498435386a9256640b47c6869aa1431aac354902d24c21a9c959869b0d3a0e9c7c652098d5648148318e8f24114d3e35089b1269d39467328a1f2002394473690051ce6424c8518aa31aaa391a71fce3f146a4282859c8b9216530e661c8e6ea68b30e454b4fb79f6e39ba9a5cfb7152d2fce5128a389ccb288c7324e51944628e2625cc4b1ca130f661e8e509ca7312c7294c3b9876394a739cad31ce5333e5698cce9c8f2b4c7234fcb96523f2a60bcc170d3d3f0611a8fc0a37332743564e91993a1ab296dcb9925b5418e83186aaa60f4c1c34c4b8397063a42948d29123714bd697a869e995332a435452c3a5861a7a590cb2117e5498e5c48b8d24c546be5c491ae9d3b0a0474e4cef874a1ab263fcc7f0d3d37b623a8deca5df4bbc34f4f4d9c763d3295dd2bb0d51411e5c490469e773cec99b4e3b988e38ea5c8c69b0d4e0b7c5158a2d1fde438477585e11a0a2e446778d2901fe43b682e8c94a46f0a148f9531990562274622881526313896712923697c305cc0f081ed01c62f826c7cd8f102933be5158a2d1b0e179c6775261a4c21aaa7fbcff7239a28ca6a5cd4b21d94a662f190e4a44b332473153119b0e13b498852618d4a0e9494992610d4a0e9435684fd0ce248a4303860520520e9c2e784fd182d498635283a5254e498435283a50d5a13f43389229244a38c494c86a3057e1a64049934b268a497403790411ecd4a6693086a5074a1ab427e869b0a9211dc94c9338a4c31a941d286ad09fa19c491492250d5218143038e310e221a847a4869b24c240a47695261a4c21c4435283a50d5a13f43389229244a1aa471886a11e921a6c34c8e8f2696024c351806f08ee152415f836f0c0a181c1d3905d19e63e6409b8d9f22da3184712915124024bc460084c71c2549861d286ad0e221a9427e8671245248943548e310d423d2430283a70b9e1a6c27e925d24c22e747d4506b8be63242904c13718c14d1609586a906de35e41ad83510746460c9a252b7913e3114623882b102a173c95b534b8d4a1a7427c83a5074e4cd49a583a50d4a1a743568683241238c494986a3057e4ccc354836f1402406499a8b871522476451f83a7254e2b4c38884f91e66024c8f282b9142a38a48358e31170e2aac494869d09f235bc35292d91e921a6c44e854908ee46547d49025093a31244158b9d102a367c8b08c451c763d846d492350ac6440496b8c771f9e2f1c325860d14fe473454f91a4a0d71a84748812b20d635e48d88e170d4a0e9499a8b87254e46cc3564e179c2e40946ad4e179c2e29fc350859314022a445558c7d0c1e2a7c9408cc518dd4a063508d61138e26c4494869d1ade23f444f8c49189639446268e5d199213e42d485a50bae4a0451691011cc24b247dd4c7d998a31f29a5ccb10d3131f6350859318fa31bc9a54da18cc236826adc06f02aa054c6ad51bf84c246fa9a7c9bb21f62822679ccf31b892f9e7f38be71db94d3699e90e098ef1a7447e8d6f18ed49f6350820f24f94d2e1e98da4a69301048bf53479a72038c7d55345874604ac1b78dd71af20d6c7e14f219c52324260bcec318153eee80090f31cda44747dd52fd9fe64bf460b8f20a23b26c435089c71ac244729a1c81523454bde97b9090a6832a7454f8f17066e43fa829c815187d418e1a99258a2fb11fc8be4ded890237b278ccf1920c6414a923cb2f165a2c9c0499246a34b404499b8cc923494cde4e38f07266d3f864de89cf1fc145862a29160a52b245494a8912a67f2cc45978d34a67b2e3c5c89060972f2e5c5cc9060a6772c9c5948d34a6731ab42e79248a66f446c89b930ea367133c1f691b2a66b1ab427e92a724914ace355836f05be4aca999c6ad0d02309a998c9bb1c7226c2829d0531f013c8654e8a9f1fe63d3c3208f20a65f3b6477a4de58d4200c4163820f24ce1c3c6f2532d86de04ac0b74e178d3a13e420285271c2d4cae71d889f0a9232aa994c9cf26392f860e38be0a217442c63d532789a64c9c35684fd0d56132495e5327874a1aaa992d0b714114b8e45c92e2a647489c75f532189fa1ab25bdc8ff16f61a72759c6a1045e099c759509b9cee426a98fca0122354c7687390a89d3b08cc74e531b98a2420298ccc7b1c76241a988d3111b0d3cee7838f3aa62f28ac1578a2ca61f26ec9874e158d3a26cc83f8e1518f626ea5a4c6a705ca1a841a9823716912dee73b8b7aa62b39dc885531385563e02988c4ef23994c3e8908e14a61b1aac8068f48a6171aac17291b4984f1ab42fe92089aef35dc5558c2699971a6403b80d919953f061ae82bd1f8147a68f486a0a61317c46d053078aca3dfa6efc6a71a0a377a982c69d11fe337c8415303a23e4c062b2882a9e77446c7a190b49f9b337c7e64fbb94463eec79d4b7b920e31ee66f9074a34b288c7318a37200240148d2519791d24baa80fd01f1fed351634d864d203a35148cb8bcea5831aa41b692c09bb7376c63d4b7996f22dec6f152ff8a9240ca6dfcb4b1b7d45967f68f809a474b244748f0ea59b26ec9664eaf97122e1475791aea5cb4b943514c1998321a6a78fc4951e3d30662a48c1896931a8435386a306fe0af45a44d51937a3542654c68119513b6e34f84fd1db5))) (q (ReplayFast.packedGroup 6 0x3f828e1c9c723854b566598a8f1e25497e99f8b9724bd42a698e9137216d399686a9137264934be50090d4a5a723a496992ea986f30dc71b89bd1a5d31c65c38b8b18e13a367258e8d25f54b8e8aa92d125c5457e552915e999f2a8c6674c239546457a615cc2b184530be6178c22a24326f48904e73955639ca717caab1c5d44ee89d8e64a16342c47324cc999923992730d13b1cc1358e8588e609cc742c47314e3b9c76358a73bce771ac542de85b90a8982b42dc50550e7a1ce282a733cc9d0d494b4e9698e66a4870e949215197a5a6465a83bc2ed20ed3f2e5988fcaa33b173c356509fa13e1a728dbcb27236d4b869708d4c97072e1c5c152d39a964b4a793ce551e4d436687992891e4d3fb64748fed1eb6436269bc8c3118a354c69b4e3f942a38fa8c9c5cd232538262e686aca18b08148034d2782a222726a5cd4b25f53b267528bcca32b0cac5f2532993764ca283bc2df26721a9a8cbd1971e2a4baa766d2ad0b0e164476651eda3da18ca9a4cb2b269149ee1b6927aa41b042490652438d5a19c427e83a72452490c83b4b6f8b861ab2803c281200d327e34e85cd193e327273dce3b120d47267fc91c91cf5387e244865d09bd45668488d691c692fce99e8d869fab1a7420285271fa943c634f855f21e1495692a869aa4773ff453f4e7b9cf648ea629cc5317e5483607d920ca1bb43746f991591c2147ce1f88d94a4d73f9c86b51b59d86137a677cf5b19dd4c2e61f9304a6932c9c9a4528f8b9a1a92671c6a3041e338a8b2c8e90d3a23fc66f9164a4570af463082b8a27f44fc34e5165a2ca4242993cfed1e99467e0c0919e9823304434e4ddf8d4e0d4c6ef52eb91d2227462388f10d363d3461f90751eb623a4975907519df3c2c78c534da6764d326f8cf812609378635186a71bc208346f852bd8a0a157c95e4c8f9676372a671c2bd19c532f62018cbc9c070384701510b8b861a9262ace9f136130462848c109d3f1a9c1c78e9e9a0323a497d88f111621a6c44f8e431a014ba68a392e918a93f867f08a08993719742448c9a97732ee42915345950a4d12733cd011cce442c79b8f4c99533edc7388cf715213ff66598ffc98e31aa42c486a918e21aa432e8ca89ccf31ec68051c39ff2470c7f78e671cf1338e351828519c5328e34e86a9091219746518c8e9a0323f4483869d20ea340497552fb9c964bea930c5d30d5949ce2e186ac9ebf4b147af4f8f993a1ab2841ce47214536f65158a2d1fde0aac2f18f811b7a420a603cf4b180e3e3a746ce8d188d427e47f8be3213e49ca8b2ccc322ca4b8294cc2ab253146f651591bd1459425e15182a90d6d4bb650086a31ff2470c5158a2d1fde39e415592ed22613eb634c80931f5946de59691b6a2b73a548ad8bcca143428435285cb212d3a36746927e9a9731147468d4aa12f425c35550a18d4a42842e186ab074a1ab2850d0a10d56498435386a50d460afc67784fd264e0904915869b251e4c2c09583551d3646d41d083a305d20b9c6bf904524d6459c03291f3059632d410682f71b8e387c74a522b8d561a949158cef16de1aac1d292270b9e4652993c6a524c2428491593270d4e1a8c355869b1dc63b22993c6a524561aac67783a70b9e17348ca522ba4564c9c35586990d4648541d29044a64f1a9499392931a4e1a6435592610d4e1a8c862869b02560d547ff83a11c120a148ce82b31829382686292610d4e1a8c355869b1d920afc99386ad21421a9468485cf1c1248e46384e09a4c21a9c35186ab218a1a6c7648d270d320afc04982b925661a9485093270d5a19fc2c5865d2036133c70450c58d321a8c15f8d270126431415986ab0d321a8c15f93270d5a4b5485092610d4e1a947128bd1197e3272862c2870571349e38886aaa64f0e9435552d5a1421a9479f86ab074a1a743529293074e49841d183a10e221a8c34c92d5059e4bbc60a52d58d560e9434e86a525261a8c34c8a1510564b44799809314021ab41d389290e220e841d190a1155628fc9308a810d4e271c2c592d50d561a741d392eea5ab1a6c44f92b31d923ffc6228a8f1ac2440496a8e5d259233248798c151c520acc166932724c21a9c355869b06aa04ac1d2869d0d4a4a4c3518711074213e410780311a4e43148349241070e2de46fa5327a23a19746489327102a491c9958fcf266243ec5048e51153a34f48658cd5221a07847414c158d561a6434d8fff0d4e0d5409580931ad60ba407b90691b8e32541b5910d1829349e3568e3105d235fc91480651a4d41ce147828d20e549667388fb719662a3a9a5ca8326952ffe09c8bff22913c9e4e38e5d226e3dd2850d0a10d461aac35283a52525428635586a924c21a9c959869b214240b42a48b6f092a4522850c6a924c21a9c8508f270d560dbc16f869901260b3c025921507460a141d0915124b20d347c68fad1cb62d145f6918322b93e3635592610d4e1aa4959869b16de40b47c6869ca143428435586a5074a4a4a850c6ab074e498435386ab21421aa4959869b19de12548a650a18d56498435390a114021aa481692b3113a312434d854919662a445558a3f15021a9434c882b1e66311450a83a7074a24a473788ff17c6396487992090d4226c488e8f75199239947289001141239b487d8e731376428c60c93191c8e0f7c6aa8aa32126) (q (ReplayFast.packedGroup 6 0x3f7a5bfd2fb16fe45528afc06901b202b26c7d0491bbd426e04982bf01592fc634c8f3317e220ac96991c5214222c263dce43223e2dfe40a916310554c9e44f93270d3542868ac90a10d3d2dde5bb8b7f18f54ade34f84fd25f6455440a882b19ca4ada945c69b113a3124945869f092a3604458892921362dec4158d8f1c854b5661192d522bd406680c90ba9ac7436c85f50b79e76429488d50bfa63a42fc85b4f439cc23d0c6b150199c7226c2867c6fd1b953f7627c8fdc96932d2486790190d59433e38a8b498d422d2416090cf045e421434c8bc31e7e3a1464486ab219e0db43508b49058208bc74286ad210a1a648f58f9b0d49322635192730d493cfe3548f3f0d493a161d286aa9693456434f8bc30d3a13e45a486ad1d0a32245a4929322b21a7c5a486ad0d42433c355823117861a7482d869b1bca43c493086a6a5271a8c94986a499131a6461a8c8896930e9435550cf8d56433c5a49267215a1ab2933c3a50d552d2635082370d4e456434f8bc30d3a157c3518b4924ce1ab495f869aa19f1aac8678bc30d3a456434f83a52665433e86786a1046e1aaa8e4d1c90d49433e86792d917861a748ac869f0d5613e465883a5266a1a92867c6a722b22f0c355869d25de1a6c93383a50d4649cc35252d98d562a4435489c722b21a7c5e1869d09f235bc47e86a125b226cc85088b112521a644158f33219e4b248798f7520fe4a0c51f82c101260e941d186a5142a422435692ef198a49cc16686830d36227c3518a011faa00c45b38bfb20c21a9c53f911b2276490c8008815222245049238f1b1cda3e0489a8e2ea1e31a84355915920b61a6c1ae86a1058e456434f905b0d3600c42af84f921e23a647038b651f1640aa941c6a50d560e948ec4bc38d561a941d286ad0b862f0a8a0c093153a2a7c19b8c65228207a40f08d3897871aac5e191590d3e4a0c3518b55242a1a642b28fdb09fa4afc34d8de50d4e32dc1d28cb11d221a925e1c3a50d594afe8ac91c696ab1a942e583a50d593f6e35292830d520db435186a123d608c47ed85cb16a93f6e90a86991f360e943564f9ba2b21a7c2b2902d0d42474c8e38cb10d3641dc0188f9b1fb64afa5aac3a50d594a0e3559283074a1ab2941d1592506197435086a3058e08dc5aa92670d3632fc7cb86a51a122f0c72d4b55874a456434f84fd25061a9c2fe867124521a92941d2830d553e2e7c58b55167d4a0e94183a50d592cfe0358b3ea5071a849029282a57f0d7495f8d5c98bf48a4302912aa57f1a6c01891590d3e1594163914921f24afc62f8f8520f23b0476f52838d560e9435086a3058e1a943558d09046e1a9c33891590d3e13f49148e310c0e1814897928322b21a7c85088b10d4e1a9433884fd2452181c302912f102a2de497d8e4b0d421aac50a8a7f1522271c35182c714024b644d989291b0212542a492ef1f2e01bc8a68f7311fe427c6cd91a321e628fc1d18ffb219a4c4c1d08e1520023d1c85e52838d3600c41ae92830692314439f81e316aa373c8d58b3f012602749348f7e98a34564350869b0d46430c71c8698a5071a8435186ab1aca081411b9283025a3b0476c92a4a17b456434f90a125de205497d8d81125222c48d18b7b1e361a64799882b11fe152424a8a150d4a227485e8c5109c6138492f8d8717e6335285ec815142a1a948ac869f214222c4494889d1ec238d4600921f217a2d740574beda1b62d1699290bf21a93cd679a8dd89cb71a942c585a107da32fc64e4eed9dda1a82836c4211dcf1a64229930697e73bdc5f98d2ea2b30e9c355531b98023d8263dcb730d6d35de8708ff8997b1a6497e8cbd1e9d36be34d864709ca36ba5dbc6a508062edc6494e898c0a3a226f4d05d1bd14c9e83a93271aee41d284dc8ff0d3a426c63d4f4d9e560f9c7544d779d8a35dc7a64c518d3220ac7998c509e27308c8af8cf715223c4a876d11f1d8934a6353869b092a361c92983dd09c603fc694832521d9484606d80d9242145ee8bd869a9c5f34bc85d9005182a424c50f8c23239238ba888c81511621a644158f33236e4444874931a9e6f4bec4588e411e6d3ca65ba8f289a6322c469891589aef38cc874510f870e0e2c145828f221d444641591551162468c79bce7b1e6e4332698c8b1223e35347198d30a4c349848884e2f9e2638bc5508d7721453a263268e891dce0f5c863517b87ba45ea883cd61220d497e86a925f2649426e8aa88b10d3622746c0911f219933568028cd4a1af1a846b08a0121ae4bb285ed32518a6287c8028bf71a7a3fe48e4931721793fee72e8f75267e2e5c7fd909aa107424c7db9082a5534aa48364f8d938e3c1c85852f7a1aa4cfc5cb924125ed3a0e86a910da482424266ad0d11a79420e6118ccf210534f687e8e711ce6428c7238e519846457c91d8f12a3a71a7c27e91d2a55741d49558ec4a1f7409c6115331a00a3f3e8498c22a47748ec540532b96f230ea6fad2c518752de674692c4a19f4b8c9624ec5a62a31ec76290cea4834cfc99d8cc6a0d322c472f4c29942a30a2697cef718a635b46974c29a1ce314c50f8c289c4b23fc34e8cdf18952efe34c85f3177d42c64e38d631cc244de89b8f1aa153271c86d90a8a0cf0a545005313999246249878a2b145a3fbc9898b7aa64b35449924e639cc6419c8584fe1938e) (ReplayFast.packedGroup 6 0x4752703d07522b224a281cd0391a41395e0f38dd497df34845a74ea39d464b3a720c69d022a0c546dd4fb58d36078c07a8fb49edb0e3c59a80ad1ef23db261dc89f189133660f381db19b14b7623f863b25ba3caa87dd0fb1ce5437e0de90dea66340049984fcf9cda3f3a998ce6d26613f3e7e78e72a16b42d48c28a00a6634cc47394e259c4a1aac4d98b4911d222c46018c3b0cba39045f792cb1cae128c1f5856509b2372423f8b8708561a942f98a151c0e28fc350823721461a8c15e8a0117a201bc1d389291c4243cc0f38f7524ee42647ed86a714fe33dc76781e7169201bc89286a11a16494c8c4900118f600c41ae84ab1eed31ee494856511622d2447489b30d3622746c08c7b21da405c9878a1f18a6449c7fc8e5a9d9f318476786a300de1a9463685f30b1619743509201040a34b46f78ed50d36415425484a719ce461c7a84ecf9db22f246898ecf1bd5396e7db934b21613f6e5a486a300de1a8483292ce9c830e9c34f4e079c0e1a92858cc231ce534c68508d30969f2d3c708528ba2b2428494552b7a2b2428495b4ccf874a1aaa961d1592585391e7238bbf199d39ce7238bbf1ce52da60f3843b0159480e0489202a4171a9c90586ac9b07360c35552bfa57e1ab25dbc699176e1ab28b2d0a122c94af61d292bd0d5932361d28c8d0d594c262b19308a50f2e1494350a7a14e2da435651398d3e44e435651cb8706472c3564f439e8642c28cbd1971c8144be8ac912f0d59430e8ac90c296e3091c5b84d5f8d3a357c35651d3a2b2474c3564d2f9a5e1a9276dd1591db54b7e8ac92de992f325c5a44fb39f662d22825d1592095471e8ac91c70d5945368ac914d0d59315e8ac8c56a18345648604f97a2b23e5c3564e87a2b23a1a5a2cb451fc1358e6b190a897db2fb47f05255a4aa2d2260ccc1916912e0e5c18b48a5df45649774e25874a1aaa625cc4b1c49428e35583a520061a92969c6a706aa48447b352b587ce4ad2677c8e919dd39064588e4125a5391e72390a296ab0a04690502b851239d2723cbbf1c8d304660886aca24b44943564e0b9c161ab259ecb3d0d593c0678086aca5d34ba435652b7a56e1ab28c9d1930d59327e64f86ac9ccf399c356528fa51e1ab289fd13f0d5931c663886aca217442c3564ca399461ab27c5c5cd0d593b6e76d86aca5eb4bd435652b9a5721ab2786cf0d0d594aee95d86aca4bb49743564ef99df21ab2811d0230d593ebe7d786ac9c1f383c356526fa4de1ab25b2c5cf0d5938b671686aca07f40fc3565233a4661ab25f5cbeb0d59381e2e586ac97d32fa43564c7398e61ab27cecf9d0d59483e90786aca12b425435651e3a3c61ab2634cc690d59411e82386aca15b42b43564e99a15a1ab28a5d14b0d5932ae65586aca14f429c356503da07a1ab2668ccd10d593efe7df86aca09f413c3565021a0421ab2804d0090d5931e663c86ac9ecb3d943564ced99da1ab27a2cf450d593d467a886ac9e7b3cf43564c8b99161ab266eccdd0d59329665286ac99a7334c3564ccd999a1ab265fccbf0d59327664e86ac9927324c3564e2f8b9a1ab28a0c6050d59444630486aca4871d443564bfb8b9e1ab2662c67d0d594a0e33286aca593199c35652d98a1e1ab2999c5fd0d59499e33686aca4c3181c35650f18ce21ab26f2c60b0d59416e28686aca527435460f4be39c962f8c96592fb1cd63e6e85088e8a2fb22746a44c1f983e1a92981c69f260631ea5cccb95173245f280bd325202e4c127b6c38f1ed92efe1d286aa9b7f01a46df80b2a65f4cbc5e44c1f942a35b48684effa2be3bfa608cc112051449663a91249b07473c24a8d82a24b1a74652912497f32fe460f4e0b8d321594354865d0bfa19fc7058bbe9d7712546054b4f96ae2d3a764cec90d353cc624d849d199943b68ba88b112521a7c8768ec51056159463d4b3d8d3e14142af8d749e0319fc32d8f00a0a340a48288bca9ddf3bb47774c67a67e4cec6334ca7994e1ab27cfc0db1f3d440e0ed9102a273143489c4d658d4235945b3835d006208146ae8d2117922cf407a8d16a40704cc01392031e61491667892451d7547ae8f583a50d5947ae2e586a4a26f3ae46908fcaa30304048c04d5f8a0a4ba46af4b71826602647984fa58166114c0544f2d81323cb28a1c2bf0132009c0f1806f22863ae2764c1e302561a8476480fb1f493b263508b671d913c265938b2d165e2d1a5b5c6a706aa04045b58f089bcf1a644158f331a952ce659c8b3d01652da681e8b6924dd3fc633586ac9ec7172c3564bc5978a3e9a5a7cdf3166a2d3c7b15241a61e446c9209080a50f1a745c692869683161c5a04d2b8d321a742068d2b1fe136366c68de699df4c546774d8b9b160b345b853098cc21a149845271a4e21ab285ad11b216a429489b50d99e1e4362938d2e924e1440e0f381e32205472e1c791cb23a94ba634186a4a1db31144588d8121d9440e7ef869a97371a8c10392e4a52b4a547858b9b18de0f74271910299df23a48a38cef25d1322621c8d66a6531a844d88d6126513cb6123813b1e5935be9758ec524423bf2625cc4b1ca635bc4748e6a9d0b024c5a94c8f8d36078c0158c8f1e95359e0158d669e7f125479f4dd18d3e3f5c7f58f46a19f300434d81e3219e374279fc4a52265372e34d835d0062372a5e1c69f0aa6))))) (q (q (q (ReplayFast.packedGroup 6 0xe841d1904b19821a6441592c31a123ccc923923f1cba28546d0855f0ace23fc7af8f3721e6417c99b8f951f6628048ac8929214222c434f855f177e20548d1882b0d323ccc47f8f3720be1aac8f686a91d9a441c7f081e3102a1aac351869910563ccc83d8e372442491c8964e37a14222c471b930525de227a7d9ca1f18a640145fb8d3d1ff247245158a2d262e47342eb85e91a6e15347d985a918de16642cb92db195a44c26d0cf3322b21a7c66793212142412c500881511623e2c95b92c5177e1aac8f686a91d9a2a4449491c71b3e368462b889f03ce473471d907b231243cc6989159125242844588c5b238934c699b8d191dee1a7447f900517ee34f47fc8d31143d38d68f58a3ea0333ccc40a91ed1522333c5df915912522d246b090a11162271c50093371f2a406450f8c53200a2fdc69e8ff9239228ac51685e30556434c71a5019940220548ac89291a6138d671a9018995b227c89a4d31a20e34c47f04c5ba44244b268cd1cd03ce3ccc500881523da2a446678bbf22b224a434f8b491ac2428445889c7266e3bdc8028bf71a7a3fe450f910721aa3f8478d8e37136243a40188d1918b632b429384051c0532ce5df8ccf0d5647b43548ecd05be32cc1aa8a9122b21a7c99089291692358485088b1138e2a048018e751ec62fec7178c9d140228fc6ab92651d864adc1f68cb1057e0e841d18711102a412c9628cc10d3220ac9618f33247e285472e91fd1b7a48442af930925de0e1c62b889f1a6e473471d91c5231243cc99b8ef7248b40049224ecd85be0d548ac869f1692027415f8093056e1a6468483ef21823b348955245a00a42c2590c6ab0e220e8c15f82df06aa491c88780c501960b341598b2116e247f49228c95005641ec0a381431c45484664a80f724222ec46f18b2120f6081c0a19112a21f0afc35582df06aa422414282811d8235e41b4910f17624b4c6929072a3db1aac8ac869f199e2efc3528c6d184e1a9c1aa82bf23da3e5a839d0731ad547b6353858b18da19748ac869f25763794634848505be47b27cbcb491cea327468492389b7b2d246b089c722b224a441592d11cb2397485088b11ebe43cc47f86991e6628045df881523463cdc82f93371f2a40047368e731846424c8028ef71a5e314c86d91071b792efe5df869b1f2e333c8ac869f197e1a6c24a914c997f17ac65f5135a26a38d434e4cbf813a0afc3558cbf1cea422265fc6a522b21a7c04e8b490d361a647148cbf0d520afc24a8c1924aa325c5c1806f180230b405780b90182065c0cc8c631c5a327260cc6a522b21a7c5a4869b21421aac7148cbf0d52285451f88b1113a45dc2a48c190d4e2a0416f8d291eb6400485890051dee400c34d90a122b224a4458889d1892360493f91010d3e45dc73b90f3140240b499b4f5b942a1a6c8509159116222746248d8124fe37d48808e77125243cc793918924e6280265fc69b169232fc91c8ccca1632a0435386a9152232cc7e74fb79f6e42c25a5c6a7071e01bc16f82bf03c63ae47b381011a0e0d545b5922d166a376c77d8b4b1b2206b4690869ca20f271c50086a311d23d1c5a489b1220d3e565008a15199135a63518d691f2a3d6c4588ebb1ad23e547ad88b112521aac35482df0d4645dc44e889f1e1a0d54602843519563f3275dd3031e1a3aec49486a31e1a36142a88439113e3f3488f882b250a1a9275dc8151c86468c75d889ea6071a6c44e8495260530164589177113e125444e809d0d561a8c40a91a30e620fbc8a484ab19f230140a28d789eb73d6c4948fcd1ee210d483892b30d5141c6655869a9ee3027449490a11f9a321c351838f00de1aa43558f71013a1a8c850838f00de0afc83886a3057e10a42158565013a1a94850838f00de1aac35482df25d2321c947840d220632ac5e58c11166a02b424190330a4607146b981af1bae0be46828b4d1ead41c634d91a90202078c8384f718d3244f444e910320fa3dc447e924c9eb724a47ad8fcd1c0e24a47e68c870d563a9c7e490089eb71aac0958fc89c0f1a6c44e8ced22793f2635190a1071e1aa4355907d02020d540f188fd1f924932804d0090d354936772924d20e941c67bc8f669f9b1a7447f8fcc9f2b0e9c35551779c8645dc88f4d698d4a28546b48a811f2a26c435583530d46083c6b486a920e21a6c8ac89291b023b127cac9c720fe3e5447e8ee51c0e3d6c4e3907f0d563e5447e8ee50d3a31048d492ab074e24a2620cee50d5232cc5488a0118823b946c08f1f198649048408cc9202640049298ef7200a420a620c69b22b224a47628c4120e935a66b48f0b22b224a2785c6a90d561a8c762922324423c2c351838f11fa41f46c0869a9e173b9483a8f0b1eb644b478c869a9ad3456499090f11f1624a49148ec524c23604897869b102a35a4993882b19624cd28d4c6a90d561a8c34d91a916562cc48964f95a2b21aa46598a9114021a8c4948ec5244648847759189200239b47ca8eeb0d5232cc5488a011692358488d8ef7200a424c6118e469f2b0e3c83e8d810d354a2e7728e06a05b1a6c355902d25de4a2a6acc6a305022e6a81cc18f20713f2e03781bf16ae3f2c7a98d5897eb2fd49298f94969f079c5a7521d8d3e48747c19256a1472d240f1806f0d420b1c01880931f06422c6888cfb01f6478c35281a12486) (q (ReplayFast.packedGroup 6 0x3ce495d52a79e724a9a77ccf391df1408e79c90229f5f3ce47d74e0f9e72383a937cf3924dd2d9679c8b64a3b33ce48ec503f9e7240fa924cf392491492e79c924aa4673ce49194ceb9e7233ac3564beb9e722faa5f4cf3917d131ce79c8c729f3b3ce47ce52279e72489a907cf39241d425679c9094a3c73ce48f152299e7248a2882cf39220a1ab2634cf3918d1411e79c9046a15b3ce48564e3d9e7238f435651c79e72471a8a6cf392299452e79c914a99573ce4655503d9e7240f2668cf3919a13efe79c8fbea08b3ce4822504f9e72413a810cf39204131e679c8c789ceb3ce473a4f659e723d92676cf3919d93d1679c8f449ea33ce47a84f3d9e723cf28ebcf3923ad322e79c8c8a99bb3ce466e4ca59e723292669cf3919a5333679c8ccc993b3ce464e4c939e72324a653cf39194d38be79c8e2ea2833ce48a051119e72444294ecf392539490e79c924297f73ce45fd4cc59e723312941cf3925054b2679c92c8990f3ce464352d99e724b62728cf3920053fc679c8ff0a6673ce499952679e72499a930cf3924c1402e79c900aa1e33ce48784da39e72368a82dcf3920b54c8679c9320a2a72a447e74d639e3641fc50a8d6323a1486e7ba92cd1cc14a4e94986a2a3a328546974fb99846314c7dc4e639cc63e52945c8e90d3a23fc66f928a997b1a6465e92fd23a147065c791c0a3b71a6c24a8bdd218e476c90d8c651802454a8e0c69b0c9a12545c9917b1a8a320c8e051c989d6138c34d81e31b954d36898901e9feb3b0c7fa4d2f9a5e4d3477b4c15982a472287ed0fd1ce239447394cc9a3123324775930f202641d2886c9c70d4226c46b08f1b23d9358e4748ec51e36358c88691ec9e27407c9a5d34b19523c4c7394ecda68a308a782c9b1264a46145004c07a1a2496279cc3a50d5534e654e8a9f1f6234e419a8f3903be039c6034e838d3240a461952e191d24b848cb8f1b1d062fb25c4c69920523b827cdcf9b1161392e6248e4b25a22e2444f5067a0ce27fa943c6a50d3a1a647709287168240a2894c09d22514bee44f8c490d3622c497d927f22aa3c1440a52d5858200a47d24b7f98020f7c0575301892a22c4971930116fd496654086a72696496496a8e72a56b197495a4b4196821a92876cd8121d944fe34e8561227d3d0e04e8421223148969879224a14b39848528f429cc31a9450a8e60a52727fc949525d80de0b1c0594fd98d3603ec7ec4cb38d364acc353528d988e4a3440a4e6994fe40147348cb297132054672882a99672a3c35486a714fe33dc7e74bbf8d560e945df86a320061a92667cef71c5542c67398f17184538ae8028e2b2161472650f91c8a0a3414434c51eda63a34ba5dfc6a5177e1aac8f686a922b21a7c667932119662e145c484a124ba1a9c76682bf23d6474c61a914d16422d2a8f5c6ab23d645646678cb3171a227c977869f26423a1c618869d0d562e145c4925d0d4e2efc38891ed0d523b341aa9077245a12845ea924f256e1a640358d7d03c6341c686920317914ade5e6915900de078c90e4b8d977e333c35591ed0d52456434f8cb3170a2e2492e86a71d9a285441592d106aa2e3495b932120ee428425089291692358445889c7223e443c8778fd70d3a3964618924f1cba38d45bd88c51f02434c26284c31afa160c7904e35a2b224a485088b1199e32cc5c692b7170a1a7c25090ef1ebe43cc5df86ab23da1aa45c4925d150238d45a48d61138e3c1c73090012162401474f8d2f18aa3c6a887cbbf199e1aac8f686a922b21a7c6598b85171249743538ecd0d321c441d18355264241dc88782cd23fa040464a4e9fa63a3c6c74f89b09cc3398489d8d6d263d44be54090a9225e44ec922512f938e42a486d8d2e99672efc3558e3522b21a7c6679321125242844588b4919661a9c7c592b7225e37d49628815057e3dcc44f8e4318be4b0c4628e7721e63c9c71d859309460fb46588cc120963f746de86991056153498492731e6646dc8e291cd140228548c48d189c77333c64e4c5f9f1643c48ac869f2642024c15b86991a120fbc8618c5f0d594b0e66791590d3e4b0c2518c9ca58742844588ccf169232cc3538f8b225e20547b9889f0d562efc8f583a307420afc95b92c51c6a47b435491590d3e4c844948d61138e412c861869910564b0c79991b71c76397450a90f31fba15346de92e926124cd49398b3d17420fb45008e75198248fc8e691891a3247144618d531f0243a469b92751b16425c7ea8389038632126decbbf199e1aac5a48cb30d4e3e2c15f90a1225e430c34c91b71fba079c83d8fb122b224a47b9889f102a3ccc45892b7258a20ac71d90f3142a35844e392c31cba29fc71a91ed152223fc6de8e7b1ada417c7c68f072002445487dce6d21f53f768ac89291ee6227c66790a116923e2c897881521861a6479988b1256e4b144158e3b21e61aac50a8d61138e4b0c72e869f1c6a3f7434e88ff1cf6417c74c9018a22b4c7488a8f1a9ee72efc66786ab19661a9c7c582bf225e4adc53f8e3523da2a448ac869f264212542a492ef00de45347b98f670d32036c06c8fb1142a3a646de4cb3999e42845a48cb31f1644bc40a91590d3e4c8487892290c224adc5df86ab23da1aa47668a911252358445889c7200639d47b1924317f632745008a3f1aae3b0c1f68cb1057e) (ReplayFast.packedGroup 6 0x24a43528a1525de23a40378e6b1bfa348c87991f7254e39d47288e2f242a280475f90d924321a844d8911d0c9a35846b492bd24e23fc4933926f1dae2dfc34e869f23ee39d48ec82bf257a49c49378ed700de40f4699869901261a9490c90891c5238bc9538bdd1dda34cc34c869f23b2285434e8c8723ee39d490a892910564b4497788e91cd637f469190f3138e48644d8907f11fa3b948099075221a43643528e51140244747ca8a3f200a2fdc3508d611e36435450f8b29165a3ec45ee82bf257a49c49378ed70c9a4a9c54891ed21fa29fc7fc86191b0e31ac9318d5696ff31945bf8caf16d2367c7f4855b0ac610dc64c8f671b4a48c42378d569ddb1a8432686a525d23ac42c58bcb1aae0f5c7768eef254247ba95ec69d0d3e476415f8d330d321a9450a92ef11d237f4494882b25a239ac69190f323ee321c73a921521b248644d88e51140244743508d611ad23e544e3907f254e38bc75f88fd1dca28fc9999261152245b46ab92bd01b603646328cc71f622f7483a8f1b221a43548f69005143e29fc5fb91eb0c263fe47768d86a57b01bc34f86990d3a321c881909a9ad339447ca89c7140239d48ec8a3f16562cc459790a71dd63ec49388ef7266640145488bf723d639b47fc8e73143e308c86a90931e3635a453f52198d3a4bbc4748d331bfa24a441592d11cd61a6434f91d9190e4ba48fb8e75242a436435292a71c5e3afc7288a011a4643cc0378a15057e3ccc51f921914fe4af45958b31165e08248538eeb1f62384462192712312472c5b6926120022a446ee916d1cda205473992eb18464cdc81352bd8d3a1a7c35292a71c5e3afc95e869f23b20afc34e92ef00de34cc34c80930d4a321c8fb8e511cea486453f8a3f11d237f4494882b25a239ac90a90d91a4643cc50088fd1dca4a5406d8cc720ea4cdc7ca900101ba0e8484482d1138e3ccc40a8f47113a313c8488bc31fbe4c242a38be71fe71a9498491d9147e436c7329005142a2fb450f8ff326962a447fc92b51bd94a5634f869d1a664a5434c4ff39e0e28543528bed21b6399450f91ed200a3fcc7fb934aa3ef34cc34c86a723ee41247478c09215a4b3a604cc090d4d412635391f7041e1a74977838f1a6601bc34c869f01260afc64392e90abe12548818fd72092347c6c786a91a8e12248c78e1b1a222f7c60e529580de321c2af9103191a426a8fbc6a11ac223f4699882b25a2312c49489b1189a1a7497788e91cd637f469190f31eea1a9c1c78a811dca01bc34c869f23b2024c50a86a5057e3ccc51f8c871b02157c24a8fdf22063f5c8fb8815166a426c86580e1252a41d4966921b20024c7485a869f092a1a742af86a70d4a34cc34c8f33105624a447e8f052122313c44e92b309561aa465183ed1c3d3c1654091d9147e40044d88a150d4a354478291d1143e40147159259256a35da98ec8b11a9a42446a8931d23a247b48028a8f24b20b7c969917d182937f634f8c871bce20542a88fde972716cc1ee8b93171e01bc24a83e71a7e138c6a28dfd03ce038484d4deda666162c9748a2b145a361c2f085e70c7612046f691bb0c6538063528e011cea3422741c3eb1d0534ce34f8d33057e399c3528f0901264a3c03785f30d3a10342b08c8707de304466c91e09e131a7c5a0c6a5251e3b8634e8c111dc12ef61c791d523ae1a9a699c69d0d3e4ba435186ab190e34cc676842b08521a947d78bbd16822f2a733c69f0d3a15848b1849b093a399a8eec06f038247747844d8983ce076c6c451d9a3b21a928c6c69d22064ba40378d47239646326e1d2e9209e370c8ea91fea3db285473091ed26612d1e7fc934aa4b7125492d508f8d420b1c8478bcd168e320c5ed8d2d1c1e37a47a84bf594fe1a9c50a91d1200a4d2c8498bf51ce242c2766c69b092a2cf473e5191871e01bc8fb8b3523222f3273ec69b1b0223a44949303260939e65a2901f1cf230e473e8ecd1ce542a685f90a89afb3b6487c909920c9445e84c818d1d8d34ee78d892911d243549928d3b2122445c62792b799ca20528c8ccfb232148b6890922d216d493e8c4922da30a280283bd1d3261d3f2e2bb8fca986324a44748fe121aa424499f8b9721ca313c2b28b4b1029479e1a986a324fa479a751d1851d453a1e0798eb6970f2cac5948699170e12741f58f451b2a3bec7c850df83be05fc07390de9bbf2cbc59586a70416377a604c0f905d23022732ce65224242dc6294b8da44e45b25a5c69f0aa212547104b21a63a398a61ad21b2001474e8c989b2a5ef23a497b8bec97c74b2c5f18e6b102a4b44672882aa0073ce4801513f9e7244fa5fccf3902262fe43564c6d9e7231b274ccf391d31382e79c8e0aa1473ce48514f319e723cc43564c119e7230426b4cf391ad1379679c8de49a7b3ce469e52719e7249c2853cf39214d44e679c9138967b3ce459e4d5f9e72357a780cf391e014ba679c92e8a57f3ce495f4bb79e722eda744cf390d363a2435651eb9e7234f2905cf392415464e79c91929c133ce47044c9f9e72327a5b7cf3916dd399e79c8e66a51f3ce4947519d9e724672638cf3918e1442e79c910aa4e73ce49394ca39e72328a7c7cf391f1d4ce679c9338984f3ce46134f8b9e723e2a76dcf391db53f9679c8fe4a3733ce48dc52f59e724bd295ccf3925713c3679c8f0ca577))) (q (ReplayFast.packedGroup 6 0x35248e089b2a47b128482d8fd6a2671a8416080930d3644cc0f1923d006203ec5a98bcc9ae3304435089b31ae235448f65035a06a34ca880cd3322021a7c3558d230d4647946438ec724e244446f290290d321a9468690472056326c8b78bd11939326e8f292711bca326c1f68ccca05740ac5cd51e5a08e348c351869b23022efc73a91d922021a7c35592711bca444469186a3190e09048f286992052305c5b286a4a30346046995271a2021a7c93886a51a664404691904722521a6c69686a3057e1a7c643904525de3b1c8ce809d1d263ce49914e9380de3a4c7eb8d9f196a08340f39033015a2cd407f8ef2a25334cc69686a30d3e1aac643907d177e44a434c86a51e3a14448d7869f190e32c47c750479a4644048238ba4a11b1a9c999864d211a482a823c6a30d4e1a7c35586a525d2321c99991290d32368c8ce8c27244e34b4823869b1d623afc72750479a661a7c643903719063b0c8238e4ea2534764120919b23c92e96880869f174a1a948ce92271d853cae6228495113d2e9635386a51a6647645d2865d09124ccc69186a322021a7c35592e91c1a3cac2c591291d524ad41f3869b09be3dbc5d38bab1b22168c2d38fff1c523f4c6b54ba58cba122499992e9174a3aa479586a49a472dbc3524d6f91d235ba880c3a70d5530468ec8a3e9e4b47745e64ef19dee3bc25a3d005168d301e8028c069e2742ec614ca0121aa30a47894d338d560e9c699506793fe280483382911e4948ee91d8e7897e3197496e4c4ba1b642ec73c4b8b94fe47b2699c69d1a662e2c35291098d3e321c717910897171a7c34e8d331716108c3528ff50d55452e53f934a9a671a9434e869f1a66452c3558815113e410c625892917e23e2c6088ff498971a7c699914b11621aac85088e9208623f444f8c49189624a440a8c472202348c8798e550d3647648089329220a32cc74b8e1b172a3b249598a7f0d4a3e2c6af8ee118223ccc7ff882b227a4a9462789b1147e271c7838f1b1cc640046b08d63200a4d2c94982bf233642226afc69d0d561a947c58ff58d3e157c6439277254e128c7fa4b958d3a44a43524e1b856a1a7c8ec8d33229622c434e86ab1d92386c5488e970d36441465992b314fe35847148929113e312440a8c472202348c87989c71e0e4ca447e8c4b1caa404485088e9208628fc97486a51cc23e2c8008b951abe13447d78d2b105644f47998fff05a20b346279347254a26c29a3cf071cc2400435281e31e36358c802934b252601bc1d091ed268e426a770c6991f163b82952d2a5046e4c325caca150d4a2e545c792331b0e1a8c5008ef71e8e4d3c778d005143e2d1a6afd1050d4a1a746af847d09063bc42c98fe49abf1a7c8a588b11d2e34cc34d910519664acc53f8d611252227c6248815188e440469190f3138e3c1c47e8c4b1caa40443528f8b0d3a157c6af8c7919223b0c45886ab0d36476451f8c8707ce0fb47a78bcb207e49447a091ec992317646484e1b9c52452c8828cb30d3e1a742af8c8725d24ccc244865d1c361a947a68cd69d931a6c3508ec900d2446274bd14b220a32cc34e8e0d0d4932ce4588d330d361a7434f86ab02561a9c659835502023a5c3548c711b8e1a84645817902ce05ac6408ca51b3238a435292391945329632e869d0912157c1f78ca52369441635591050d322d0434f5105a3b24414351919b24294ca634f91d92652271c94382c1045e40ac8428b410d314a1e99489291a66227c6248815188e440469190f313624c3c4ff91d9138e1aac943919b24294a1e34e869f14024ba49435329925234cc44f8c49102a311c8808d2321e63cec4ff8f070d364ca4699869f1252227c6248815188e440469190f31e76280434e92e901264a1a994cf472651452e3558d330d36452c0f1869f0d3a45143518a01057e01bc75c8cf10d3e47648a286a3057e28044948d33113e312440a8c472202348c87988fd18963954721914b1a02404435588e91dca1a6c0f18a3f0d3a39d45b5869910563ccc049907b1c72491c90a86a5142a1a844d88fb1138e4cdc9668cc91ac24b848868d69143e40146638f811c7e2fdc7268c39268a308c7234cf18d4e33c41aa8101071e1aa40d08c951a661a6c080869d0d3e321c8c64c95992a1a6c0f18c87191e3dac8e78fea992b1a9464a86a30d4e0e3c15f869d190e024c15b86991bc2427489f4c95992a35fc8cd91f896d71a7434f856125d239d48a286a300de476415f8d330d561a6c0f186a517f638bc7d7840d16d6327c5dd842b23c2024c61951e1a11238a48f04b6b8d3a1a7c6438e2f0ac230446ba4c958d361a9c080835503c60afc037838f192a323c7b38b5b16d63de45e64d0191d234cc44f8c470d3624a46808f151d8933c6699869b22961a9c08086ab06aa078c47e889f1892312c4948815188e440469190f31caa1a7c8ec8a3f19660b7c680901119e2128425192ad1b060db435089b1138e4cdc9668d611e362c8486a8c531c560c4464a8f650d4533c635386ab05be34cc34d914b02020d540f1869f0d3a321c7f58cf124e61a92678c6a3057e33c40378f6ca2971aac5df91d922961a8c74c8e7524293a6674c8e2f0d493a6634c8e9917f61a9274cc69f0d3a321c60b8c110d4934ce6998e990d4534ce355869f23b20afc699882b25a21a64049869d190e) (q (ReplayFast.packedGroup 6 0xbc468d8d789953304454886a911fe4c2c802934b212632a47398c2326823ec461f8f9b1fde2fb4868530b989239ac6228f0f21e63cec77b8c53145628b45f692992615318e5a985f30d49402e699869f0aca33b4805911718c63da46534c0b9a66304404e8099012e3e8c53f86a70d560e9c49490a111d231fc44e8c491cd61a7c8b58829188a3c3c87992890d364614351806f057e28045a98375048228543528cdf056e33b447f8fcd2022159424a8ce51f42302c89c91a1222e205483b8ee91f2a34b48008df1200a39a49a58115234e3aac60886ab074e24a485088e918fe22746248e6b0d3e45ac4148c451e1e43cc9448b53013a1a6c6768fcd202246143538a0122721a942b291a120ee3e5435184951816339440a8df11cd243148c58d3321423e8c35583a70d3e2d4c2b28fa118fe1a6c8c286a3057e0adc04e91171dd234b424a86a700de09048d390c5043a401c6ff86a11dae33ec0d58f53184245ec6ce8f349d573aac5e4915119063dec6798eeb1ff2287c77f9091189e210441f8e331dfa117c7a891f49be328543528df11dee30fc515929914593e8e35386ab18fe1a6c1d3869f1f46125459d4fa396522c9c3558c7f0d36461435182bf20ba19347d186a09e5b35445fa4b3b8d5629fc3538c7f0d360e9c34f91850d4601bc15f916b105228045a98a150d4a15946728b3b1e5a04dc80e8b351f7a3b6404e86ab074e1a7c5a98565008a31fc34d91850d460afc1ba82410d4a0ad48d0913904be2d7c8c98f589e5b1aac1d38929214223a463f889d189239ac34f916b1052311478790f325122ca45958efd16a61a6c6728815187e35bc80885651e5a01145ec86a7230a1a8c03782bf14020dd450a86a51956320c23a846f1b0e493c87a802d04ce37340748dab182234cc53f90010d4e0e9c494869f03ce48bc7108429205241dc5eb8ef71a4240147348eb7269604546308bc91ff205bc65d8a1f036245248b28efe9b572cd404e83ef1b2943d635583a718fe1a7c5a9869b0d4a1a9c23785650d4243d40f38e210852464a655cc7f0d560e9c34f8b530d36159435386a519561aac1d3869f16a631fc34d8565008a4614351806f057e45ac352802d04ce37340748dab22ae02741f78d949b571aac1d38c7f0d3e2d4c34d85650d4e1a947108dab085613046698c9c99571a8487a81e71c4236ac21484c119a6464a80ecc11074e24a485088e9113a31247358c451e1e43cc9448b2916563bf434d8ce5102a30fc6b790110d3e2f640f3901d1b0e493c6559149200245949168eff1de12cee59d8ead166e3e8405350f58d4231fc35583a70d3e2d4c34d8ce50aca4614351806f057e1a9459a8f8b1d7a329c87a4c7f98fe1a8c72886a498ff1aac69990a123021a9c63f8b531d360e9c76f8e312282498475a90290d4a2d8c69990a118fe3a6c8c086a71dbe45ac3528e311d6a31841208b5322824984814812b19d60e9c03782bf03c637fc805909925b2478c62c8ca71a2e3b0c5e692b1029e425421c926896c72f245b18bd3182d402e5fd8c169dbf34cc850812b06ea4604353806f057e3a6c0f186a51dbe48a4696900b206e03d407d8c610746429c81e926f175a34cc63f8b5308421a9476f83a7244e467460b4bad975a34cc885806f057e31fc5a981e31ace2cd42b2809d21f213246ca4bada1ba2f346908bad17c20a945b08d031af13b7e69983a71dbe26c485086a5221604ac1ba86a100de0afc63f8b531d36078c84c8c8725b2416c8f18c5925222f5c1408ca716462dbc86e8d2d1a66304435490a118fe46045b78a0117ae40a477583a7125223a441492d11cd64b2c87985651d864ac47a28439102a33f48508b6f14023bac1d3892925a223a47358e53189a4b2c8798f75142a462267ece6919fa3f349878a151ded33f66228d4b113e20fc719845f21192c8e6998281164609040f1900d200e47c48d88ed7235a345c6968cfca5231a945b18e2f0d492d8e69990a118fe329c5a9905b20523a6c1d38c5903c6426494d92d922160e841ba8edf0d4201bc15f85651d864ac41f490950872478407a8eb51a2e405473a8e5107462d8c8189291173e0ad41ba824116a6097c75e8d7b02d6433a5cfc3a100de0afc0f18f671e5e0d145cf8ecaa3c334cc8ec806f057e31845e48ed9197632048f04c59a21601bc15f8b5303c638bc82d92d92052329c76192b11912425276fcd332142460435382bf1d3608bc76f9099031e3484630820524de1aac095835d19d648a43524edf9a664284037929f1dbe1aac69990a103c64a6c1d08c5904c609945f083a30d6d3b7e69980311d36078c76f86ab006208bc5a991e91a660afc120803106ba46fc09590a123021a9c67583a71d36078c7e08ddd1dae477474a8db519ca317276fc6ab02563f046ee8fb51d4a3b7c630932e97c32f846994ce99a6634845eb8ce8975b34cc351806f057e2eb45aa8d0ea26b1a7c676842b1fc9467e8cf904c9be3321c50a86a51dee314c5158a2d1fde3bfc1558df0a217476473a9214a3434b648d050a5942a429277fd05b25b2474c992516ba3b21aac8b58e75242945ae3518e510d49426e699806f057e024c84d8b350176030c8b54c65812631947a581e31dfd2d4e5a9910b0d453e6e9828f9b22692d4e8ec86ab0d3239d490a51c1982222747fc901f21c2) (ReplayFast.packedGroup 6 0x3b6c88f8d3303c601bc34f8ec7222e478c792511f913e447c49492e317ae1a947fa8f5f21e623a47e692cd1bea31347ba8a7f1e46429480091ad21322fec60b51ada3b234cc60886ab04820a041778dff253a24a463f88b1242a20a49718f5f21e643144d888e91f9a4b340f186a106da2c7c7448df91a2e46b4591814120ce230c85b93051e593b6e04e929d1d121a7c5a985651bf21a6c24a8edb00de48bc8ee8b5b066e38628eecd33253a1a7c5a98565092a3b6c3558e891bf21a9c5e691dd213249da744cc7f11623a24049882925c64b443558df90d4e4ccc354929d0d3e2d4c8a0926120522a442b2892914fe396494e869f1bf21a9c9308e31094632743524e598d4a3fd472c8f5f21e64a2c69986ab1ede3b62945c69b092a3b6c763928b1c423b349648ca72022154c89092b11ae237e434f8b530d4e1594930869b2342464c3524d719ae2336c97e4e319a66304463f88b11d12024c41492e31bea4a7449486ab1bf21a9c99986a9218a26c462686a11c6208746ec8241056e37fc34f8b53228249848148a910aca29fc71092772182362459e9099194e23a447f8f5f07d201bc7e68cfb21e640449669015034e2d6483386a5179a3c8c85b92f3244a10e4800881517ea3fb46a84e899a661aac6fc86a726661aa494e869f16a6450493090291c620afc12085650d4a45ac74482811bfe08746ec92490d3e128c64e52499c4249dc9248d892132329c9588cfb08723a0468e90149d134a7434f86ab1bf21a9c35292611d12128c64e4e899a6609046fc86a71d1233ac1d0929d0d3e45ac35282bf07462d4c8a0926120524ccc3548e310aca388493b92491b124264653929b17a20fa4958806f087202b48f08e811d9645e45ba8dd89d1334cc94e869f22d61a945a98df90d4e4504930902926661aa415f82410aca12941a38e2124ee49246c492d9194e2f441f492b100de10e405691e11d023dbc6858bcd17be43ac744903aa53b0e9c3555249a2b21a7c99090c1196210a49244df98d5609046fc86a9253a1a8c1d3869f24f62d4c2b292c11fae458c786869aa58334cc94e86a3071e01bc15f8d591bf2090435491590d3e49ec96081e31ede3c348c08eb9226e3b6490e8bc918c247e2960cd331bf24b048ac869f22d620a463f8565125222c440a8e8d0d36227472191c71ade34cc34d929d0d460e3c03782bf1ab237e4354836d05be4b041208cdf074e1a7c2b2927b238e2de484c8d2122924a5c0f3915720662cd40568b3301fe2f345a68d7905fa3d5a5bccd3318fe1a6c34f8565238e23a48b58829234222c440a8b79113a390c7468d811cee43cc9958e5520221a8c15f8a011eaa3bf472f9121216e3e5472b8c1118fe22c45bc889d1c863a3434d8d811cee43cc89090b722d620a450a86a51bf22a44643905b11fe30dc8e88b45200a38ac50f8bf721fa47048c98eb29caf452494b8e56a53b39443524df98d5637e41d3869e9bf31a946fc869b253a460480186a2a53b1a94913929d17f63b0a94ed3210d4a45645a985650d5649dc2158429253a45249148f390a2631a279ccf391d213ee67dc8e729bf31a946fc8e510d4537e66fc86a51ca235626fccdf91ca21a926fccb530aca12543558df9074e45345ea8b5124da38842158c9d0d4945366998b530d5637e41d38ce5057e12542b28ed900de0e3c8a68bef16a631fc63a8b53085632743524bef9c42079c8ab8b3318c22fba8a6cb53092a45326fccd331bf23b6497282bf092a2d4c2b2806f071e41f4699838f00de2d4c95f8cdd229e40a497f8c8318d1453e5a9838f00de12542b28cdd205231a4641903503b63d1283ecedb20fa34cc76d84950d56079c2a88b35229e426493b507d9c42076c0c686a3071e41f434d806f057e1aac6ea83a716954afe5a98565257d37e6699849516a6159435582e9031e45649368df91c4210ac21486a5253a2fe2972c20d1cea4b9263fce7523b234cc3558c7f0d360e9c34f91850d460afc7978e271ab23b641d18ea30d420e3c0378b5306ea090435292e522ce0b2c8b88b4f17fe47646998c7f0d361a94355824106ea2d4c85091850d4601bc797838f1ab24b9471382bf0746459c1659171169e08341d082f705ea33d48cf8cfa97ff35e45ff90211d7a329a5a7cd33074e1a7c84c8191244e45446e282f7233a4bfc75f9148a2e334cc850838f074201bc1d3869f0d4a0d3417e904d25fe45c484c8d2122922f4424d8c9c97ff4284351806f057e0e9c34f8bff1da22d3a797cd3318fe1a6c35583a70d3e1a9c79792b916a61a94780933318c6339424a8565230a1a8c15f8c0b07464284037916b1c5e32748148f4507424ac41f48cb1175e362488b855321c64a0c056929b1f4e117c7658ed7211a3032797c6a50d5238bc7978c0b0d5631fc34d83a70d3e461435182bf16a63394850806f0d4a38bc2b284951e8a079c056921f0aa6490c73a8a9118c620546c08fa314fe1a9c49488e9113a3124735916b1052311478790f325124984669905b08de413c8ea84d1098248a46d788ff1f9a37cc85c8dad1fe240445a690870c9a3ec461f8f9b224235c2797cd330d560e9c34f8b5307de318c63f869b19ca12542b291850d460afc60583a3214201bc8b583750d4a40a48288e211b2a2f4475e81e71e5e1a8405690c501d634848f0929b026e)))) (q (q (ReplayFast.packedGroup 6 0x485c5158a2d17fa1a6c03782bf0c9a2e4c8ed8d86a54743f48498ff925463eda7cdd21718223eb447f8a7f0d4e1a6c6c0889d0d323ccc41586a3267a2e4c69f89b3102a44f478d8f9b1e252f8e6fc92cb17c630ec7354bb3a42e157c974910109122ecc5dc4bb5a42e1a641f7855f220212245da8e3ca42f485c3554cdf99be34ca6fcc8e9177f3a245df4fad938e3a2674483a70d553a266998e891f5a37e4353869f1d8e4c8465893390d493b1e76386a316de1a92763cd331d8e1a6c7448fad21e2027434f85651f42024c37186ab00de1a9462c8d8519120fbc6ca4ec79a663a247d690f1013a44e434f85650d5612548d08ec7233231fc25684af19fe31643524cff9a6633fc7448fad1bf21a8c75e8f3c98ff1a946998c111d1243c47d68c7f19ca1a7c2b28df914fe24a494e88b1258a23a478790f3013a33b47e68cdf012620a447f8b2916563bf440a8d4d2122448499d92892022488c44e8c371642400485491a122721a9c8738d331d123eb463f8ce5102a24a434f8b2916563bf491188b123a5439e61490e718a6401460f934aa1e334cc6088929253a31fc45892c511d23c3c879928919be3a247d6869f0aca2ca45958efd2676488c6fc8a7f0d4e43c43518a01057e01bc352916b1052352424a8ce5234246e440a8b3511fe3f346a681e703c640448489149113a448482d8c371cc242dc80091d318513526699869f21e21a8c8b586a5057e01bc7448fad0aca1a6c01581e319f23e9421083ef1b29474e8e98d48a1e339443524cff8d563a2435082c119fd4a7634f8e89244631fc4589301187649fa744c6a51d1239443514e898d4a34cc744929d0d3e37e43538c7f116243c44748cdf1806450c705869b113a4c0c6c0930121da4c5473b9147237239f48908d3318224a7434f8ecd013a28546fc86a71d1243c44748e0b113a450c63f869b21da24a44588c0326024a2466f93031b0239dc98a914720222d4c2b291a119ca01bc90a82bf14fe477c77590a52002492c94e869f16a63b34215905b1939492e9149149249634b40f39157140242dc77b900526963fe450f9325136626c41278f5d232648dc80751b996a637e4353904f2269477e94e8b532286477c0f38e2f2129477e6998c111bf21a9c94e869f1d1243c40df8ecd142a2d4c21588e91c1622748a18c7f0d3643b449488b118064c049448cdf2606360473b9315228e4044672806f242a29fc68591df20b646e28efd2292292492c6968a012066069c85b8c8303223e548ef90010d4226c4326932522f6314c50f90e1168d3b366998df90d4e4a7434f8e8921e2382c8a1869b16a6339403785651aea362488b8ecd17a202647ae8ca717be3f2c3504ecd9a6637e4353929d0d3e3a248788cdf18fe22c44748c031c164c0c34d93011b0239dc98a9147113a450c8768ecd22422cf447f8b530aca36246ba913912524a2480891a100de47846858bdf1822024c4148eeb253a1a7c5a98c7f0aca339440a90ed1b0224a46fc8a7f0d4e22c450a90a52002442c6ca90bf057e1aac120929d0d3e2d4c0528efb232636da85fc83f186e42fc8e8900526963fe450f8eff1ca228028f0d29d0d3e450c5a985651b12382c34d8ce5242a1aac1f791e097bf4a7434f8b530d36339415f86ab048215946fc86a7015a487c8b5910b1b2a3bec5ef903b218e417432690eaa2170fbc5a94e0ba3b234cc8a18df9253a1a7c74486ab1c1648541208b530aca3dbc8858ed916e234cc76c86a721e201bc15f842b08423ae45e48d2118c23bd494f8bcd214e48a47c58ca696e335d45b89099179235ac6a18e2919020fbc6c95143a53a1a7c25084a319392dc65b8914323e5382e94e869f0d4a382c25084a32371382e6fc86a7253a1a7c74486a521e21aa46368b531c1631a434f8b530856416c64e4e0b98fe37e4353929d0d3e1a94355910b1c1531a69138c692291485635291d9253a31fc3558281242a3a2486290070d522f5c34f8b530aca37e43538c6d233a3b0c7a28c691c15401e34f8df90d4e43c435250c597ae3a243558241253a1a7c5a98df90d4e0db417790c5200e1a8476b8b251bfe32dc61390c30c52473c8d88da69bff34cc59286ab05024a7486286a104820bbc6ff8bd71d1233ec352869f16a631fc2b28df918da46747618f4503ce31a489c8d751796426480a9283190636c4313862b1b9131a60f3806f0a6a40a48e58c69190640d2592cd330d56431410e82ef06da2c9458f8bd7057e4a7434f8b5318fe15946fc8dd91db60e840378c2f23b234cc6fc86a7253a1a7c74486ab1db61a94878806f074208741778dd9218a1a8412082811bfe0db490a8b1f17ae0afc5a981e3207a426496c905b194e478c94d8d17164640a40a083a316a6159476192b11e8a10e47b38efb1d960d441368be516de40c281ed0f103c601bc15f86ab245234b481e903516b62f345a68e7f01663b440a78d78985f1a6c24a8f4522ae30bc615813f06ce33847948d78a1e34c8487892289db74a7434f8b531bf21a9c04e86a51db64c8496f93389db734cc35582ef04820a046ff90c50d42401c76b821d1bb23b6c744929d0d3e01bc0f1911f1c3a2d6c8f18fbea23f47646998c110d560a0490a882918fe22c46fc86a7253a1a7c5a985651d1209041778dff218a1a848038ed7013a26c4548821d1bb2) (q (ReplayFast.packedGroup 6 0xe9c8ec92171aea227c3528e2f254e3afc35182bf0d5648bc73a9089190e01bc8b692171a662efc35292a71c5e321c974922f0d46408c89a8cf9170a05445de9036a2db1a648b68d75209e227a8b6d16d26863d9c8fd88b1017a03049968e0ca3af22741d38ec30d494cb66998115265935d635186ab074e1a94761d217177e34cc2af8c871c5e4a9c76191091aea44f4215902923ae370a623d22f0d4601bc7ae92ce9d072efc6fc92170d4a3a0c6238ec5176a321c50086a30abe4a2490b8df91d123eb460886a300de321c35591030abe436c974922f057e28041d38e4b191a3f7c5e18e6b0152151c5d952898d36227c8c08c490d4e29fc73592a7251230d471792791d8637425d9cf0f21b243cc79d8e651f2a2ecc5df8c11242e3eb450090db1cca3cec7ca900517ee1a8c0378c87220640d415f8e751c223f8c17f8a7f1fe52ece715858b22022ecc7004c47977e485c64386a300de1aac2af9103206a0e9c62384951b3d311e44f8c47102a4a9c8844d9fa42e48bc351806f057e367c8ba8d2722ad3a0e90b8c8725d21a8c74191cb152130d66fc8c110d4235844d88f0f1d8a43cc61a934c9d07476490b8bbf1bf23a247d68c110d4a285497486a3071e1a9c7048a7f071a2ed4643922f057e1aac50092a7239647548eb86a924c239d47418f33074648fc1d38c1710564b447358b3d084a20546a591971e1e436486d8fe121e6399450f8f3b200a3e545fb90fd269a3f3c7fc8fef1a712cf690b86ab0d4a4a9c70483a71d862cf260bd217190e10ac60b4e83a42e3a0c34c4bb58d4a3a246fc8bbf242e321c97486a3057e1aac5da8b8919261a6c8378bd1209e3f92837ce891bf2485c5df8d3318223eb435186ab245e285483783a31a1a324c44e8c491cd61a6c5488c8700de0afc50083a722ea3c3c86c8ec519de3c1c79d8f952612157c24a904f22062f0c7ef8fd7226a151c59a80ad22be43dc06e8fb1116245bc53f90011cda39cc1d08c2317ce424c8f690051e363bdc5fe89b29713324c5c44bb58d4e460434d889d189239ac5da83a722ea3c3c86c8ec519de40cc354858b22022ecc7004bb58d3217cc5da8d910d5144066998515080a4402819cfad1d1230445408a011e763e548008f070d562854353903323222cac6ef8eeb269e44346035033977e34cc35583a70d46460434d838f00de03fc8198fdea323485c6998bbf0d560e9c35191810d36321c91782bf0abe12548818fd7232136465df92170d4e1aac16f86990d46460434d838f190e48bc03782bf1b2232848818e81243e2cd405690351bb6116464180ff20ba36b48558efa9fbf485c6438fdea2df45bc6994b898d363e2c90b904f1711324e90b8bbf1a6641bc3548c870d46324c8ec8d330d563dbc35181e3245e01bc15f8d0d074e3a2c9538e752112480c8068bc923e244246998bbf0d460afc91781e300de3e0c67d86ab07463ccc1d08815015202b463280c51f860434415920d1ba641a2649cf8b171212849308dc2a0df485c643858b20de157c5d99101080a324a5dad217190e2ed2837c6a3057e1aac73a8d08a45f1aac917906f22561a929a6cfad1d12304486d8fe11cca40149a6934aa257485c69980930d3217cc1f7849522561a6c5eb8f6f1db141be3528e8920de1aa40498ee30d3141be35292170d561a8411b86a9245e1a8c15f906f25b237ec90b922f0d5612547da4dfb9db22f5c1028ebf1bf541be90b8c6d245e1aac3519227239641bc76c8fb5233a3afa837c6a300de41ba917d21701261a642b2922ea2df1aac6ac916ea45f024c34c922f0d4e43e4352522f977e485c91786a300de35646be50f9a42e34cc5df85f321f2416c6439099013a026c710922f01260264351806f057e4c1c6628d57178234b49338ff116ae3b747298c891f3a318486e4e539d1230447d6921719be37e4049809d0be64c1c21c881507de20a49688e6b1ca64b2c04d892921e63c9c47f809914021aac34d889d2636468479d89b31fb63e5478d8a7f200232f46148a91217619745cc909121fe313a6abce89242e34cc5df85f321f2416c96c8c872132027404d8e21245e024c04c80970d4601bc15f86ab260e10e46ab8bbf242e3a24049809d0be64c1c21c83ef175e331404b809b0d4601bc3558d931f6a41942a991a114fe3ae465e8a910cba162c9998b9922e62ea42d18bc5179d364e90b8d330d5608dc049809d0be64c1c21c83ef1b26026404d86a300de0afc76c8c61259e2f5c1028a7f1796310c5c38d33177e01bc15f80311f8e34547e88fc0970f1a6c65e91a1170e2a3c54891a7205e389474e8cfb022a0c546e04d578d423b8c7c591a11aae1aa434d8c0f234e3dbc6b38d1518023a2c76c8c6124d247c45e64cbd9bf23eb490b8bbf1d12337c6088cc50be6024c41492d11cd6394c965809b125243cc79388ff013a2804355869b113a4c6c2a991a11e7632f44d98f951e3640046188e6d1f714c6e6fc889d188a3f341d389289e97485c1608f9f092a3ec4864806901b2138c7a58d13263533166628cdaa327485c24a92f524c9468690b85652342464a75ccd33177e08dc03782bf03c63f1c75c8d649d7b304490b8cdf1bf23a248028bf70d423af4414856507de17cc7718a911c5643f47c5901f20a244c477c904f19a6424447f84d1189e41ac2c1912297fb) (ReplayFast.packedGroup 6 0x483c34c93491f3e2e8c2379192a3533eb46fc8cdf1d1230445df8e7515223a0c47f8c3d0d560e9c4948be321e63c9c5008f3b1f2a3c1c50a86a50d461a84886934f200a38ac50f8bf721fa3fe45158a2d1fde17a47d58fcf14fe46048d4889d17fa1a6467288151d792cc66088a150d4a2cac5988b2f1dd63ec487d4d599cea1aa43558d5920c6338c8a84d3da1ae34f27a1cf431dce02ca73ace891bf2337c7d68c111a663a0c47f8c3d0d560e9c4948be321e63c9c5008f3b1f2a285435286a31cea1a844d991e71e361a9c53f91d1200240149a583a307423f6450f8ff91b66404486f933aa0233eb47448df919be304469990110d321aac73a86a11d1e1a8c68691e71d0623fc61e83a712522f8c8798f2714023cec7ca86a513663c6c8e88e690d4e29fc8009005269628547ec8a1f1ff208dc9868f9b21c13f667448df919be30446998bbf1f5a485c35190110d3234343558e750d4208dc74791e71d0623fc61e83a712522f8c8798f2714023cec7ca86a513663c6c8e88e69261a227408a86a71fb207d486a92f7227a125495c8b8d2132319c69986ab201a3a0c35181bf1c823a1c74e8bc89ceb37e466f8e891f5a304469990110d3207d43518d0d1d0623fc61e86ab074e24a45f190f31e4e280479d8f951e0e2854352922f1ac239d43538a8107423564713916f200245449548e8f008e26c4886934f19963c6c8028a1f219647b492c8a8f1ff204541b783a31b664c5c775916902dd2f2e8ce8bca9ceb39d47ec86ab0d4a1a8c15f8d09233a485c7448f8b257248e45e54fd99f5a3a246fc8cdf177e30448ec8d3320221a640fa86a31a1a3a0c47f8c3d0d560e9c4948be321e63c9c5008f3b1f2a48bc03782bf0d36078c8c0812b1f063ffc7ec91331cd20dbc7b7900d0cba3a2c6b58c611792406c8f883f11996456a899c6a1046e44ca808c6ab074e24a47418be321e634cc7d68e891822337c6fc86ab074e24a450a86a51d0623fc61e8a010d46304c79d90111f2a488435089b323ce3c6c3538a7f23a240048028e6926963b5434d889d184a079c0ef81e524561aac8e783a720424252915d22b1a6630440f281df0d560dbc50a86a300de0afc500818f05e23adc74383a31af2066c8de8ff9143e43544ed8fe71a6a09246fb522ba4563a3c41492991f5a2efc7448cdf242e24a474188ff1402435497b8c31267e2e5c21090e520a54a6650f8ff9145628b494c85e923864adc848522ba3b234cc08a86ab0d4208dc3528c6d0b1648bc351806f057e48ac6308f8907462dcc99d8db9069e346c8268b7716fa0abc81c8dc11c0136e690b8d331daa1a6c355836f022a1a8411b8e830d460afc6dc8dc519f60bbc1898d211b764084798920e984b3eb46fc8cdf1a66304491086ab0d42479c1d389291d0623fc61e8c132022280479d8f950d4a26cc78d91d11cd23b5434d86a714fe4004802934b266631b46128bbf1a66304435586a102761a8c09b83471672318415f82371b7228545008d0b1c2208147f18d2121aa3ba450f829324253846699921719f61aac09d86a3026e318435285f3074e3a0c03782bf1c224754704909920b640a4672816d2136402a685c6ab074e48bc351806f057e33940544c259f5a37e466f8c111a66488435586a123ce0e9c4948e8311fe30f4609901114023cec7ca86a513663c6c8e88e691daa1a6c91786a300de0afc6128ce5166930967d68df919be30446998e8924421a844d986ab23ce1a9c1d389291d0623fc61e8c132022280479d8f9514fe40043528f1b23a240149a58e691daa1a6c44e8c250d560e9c91786a300de33947ae4c2586de04542f9858b142a1a8c6128c11177e34cc35586a1046e285435286a300de28040c78d0b05e23bac6bc8ff9143e43544ed933f267a09348474c25984a0e841d18ea1242e1aac3518beb0d4a31b42c582bf13b627747c385bb17e22f7483084031c5e380479885e520ae42525f8c6a518da2fc46a04ea1a1aa287c7fc8db3262e3bac870916902de19740f68ea120b2346c8ca52b7a56e313a99dcc110d561a8411b8a1514021a8c99d90d5143e3fe498b91bd1f261ada7c4cc110d561a8c1d18c61142a0afc5008a2b1f123fe41c4926a96731aac3508237245e1a8c03782bf005a2ce46ae4c25a3b23a2466f8bbf1f5a30443558237142a3a0c47f922f14021a8c91583a10746032c4148c251a9e0b5c7248b811b6634ec8684ed5a42e34cc08a86ab0d4208dc35285f31d0648bc351806f057e078c0958ed516ce00c47a1835d1e9208147d280b31aba0c3c1898b39241a2f346df8b431b1a3482910ce891dc61a927eccfad1d12280479d8f07142a1a948868ef71fb23baa741c6ab1d060e9c4945223874e1aaa741cbbf1bf23a24608922f0d4601bc5008e83118623149119221208645649638c0318924ba48c08f030d4e29fc8eb92af21663c4478790d921e639d43528a15190e3bac9539189152244248009119223a43ea974ce831b021a6a643d2170d4a321c97486a300de0afc355858b2202472c7008ce71be53a0e5df8df9242e3a246088c87245e1a8c03782bf0d56280474191d7071e460434d889d1892157c88184951cd640d407f80f9074e45d47eb8f0f21b244f459a8c4721e61a843528a15223a3b8c7618eeb1f2a333a8ebc6a30d561a9c8eb86a70d56))) (q (q (ReplayFast.packedGroup 6 0x436c73288ff187a3c9c79d8f95200a2fdc34d8d812606304c351806f057e30d47e7903915222f449138c7317953e0e66f8df91f5a3a246088d33177e43b484c8e8311fe30f473a88b118064b2c911892921e63c9c50a86a5245e1a8c03782bf1402078c8c08f830d4e29fc72593011f9a3cec7ca90011dee40148368fad1d1237e466f8bbf18223bdc80286a3230229fc74188ff187a39d44588c032596488c49490f31e4e280472593011f9a3cec7ca90010d4e0afc917806f03c63e0c0188e851f622d9c6998bbf242e48bc0f186a300624974355835d00de446487683a323021a9c15f8f83074242649118d0d0d4a4c5c7758f7d01f6060c81b8f3f02c6372c69692f51d8204cc674922917ae498465c4b679a5e2d9c8ce9152a0db4d3c50f934b1ff23fbc7758fb101f641b4697d33322a53bde6fc8e891f5a28047418e751162300c9659223125243cc35586a31c964c047e68f3b1e0e0afc917806f03c63e0c50a86a5221a3bdc6978031223228ac5168eeb21c23c6c92e85e917ba03ec1f389b301c231bc8e490aea603485c8769099244639d4458930122aa42cc44f882b22ee4a346c250ed9a662efc6088e891f5a37e490b8e831cea22c460192cb244624a48798a150d4a48bc351806f057e280487681e31a2a3e0c7758ffd200a3bdc88e8f3b00623f3474292fa9ffb2efc6998cdf182237e47448ffd14fe280474188ff187a39d44588c032596488c49490f31e4e285435286a300de43b40f18d15057e48bc7c18eeb231240047258ee315221a9c7e7934b255e3ec47fc927f2116287c7e68031269d4bee98092faa1db30447448cdf177e3eb46fc9217140239d434d8495244622748768e831162300c965892921e639f486d8e6511fe30f47938f3b1f2a40145fb8a151fc2287c6c0930322ea3b8c5488ffd14fe1a9c60986a5245e3f3c61a92a31a7e3d2a771cd33177e3ff491186a300de3b8c594929f18361a6a771ce8919be2efc90b8df91f5a30449118ffd0d4e29fc77186a51cea4ccc32e8c6d25ba33dc74188ff187a22c460192cb125243cc7938a151402494c6a09189200246744d9907f22363bdc8028b670d36227473e849521da312a771ccdf1f5a37e474492171a662efc60886a51cea197463692dd1d0623fc61e88b118064b2c49490f31e4e2854351806f14021a844d8911d1dc641fc7ca882b20024b8c7e6910d269e4d348028a1f1cfa4d2c0f18d1525cd2d9e69992170d561a8c5b390a2a33b337c6fc8fad18223a245df921714fe280474188ff187a39d44588c03259624a48798f27142a462480086a50d4e4ccc8ce865d18da48bc351806f1dc63e2c41592e31f9a3cec77b900526963fe450f8fe11cfa44648209265194e3abc24292071b453ff65df8fad1d12337c6fc921718221a8c74188ff187a39d44588c032596488c49490f31e4e28543528a01230245d473e93031f9a436c7328f3b200a3e545fb8be30d4244c486b92591ffa39e65fe8e7897c71a8c8cd92049a7b3a2466f8c111bf2285474188ff1a793e6e86b9258a547304453f92a30d4d306e6fc8cdf177e3eb47448c11242e39d432e8a7f1d0623fc61e88b118064b2c49490f31e4e28049808fcd1e763e5480086a7142a1a9473e90db1fc2399450f900526963fe45158a2d21c217a42f18c1b1f3539d666f8df9177e30447448d331d061aac1d389291cea3f3447f8c3d17c643cc79386a5245e1a8c03782bf140245d40f191810d4e29fc7a386a1223a3e2c7ca90011e8a07d46f38ee3166237e47448d3323b21aac1d38e83125239d47e691751e8a3ffc0fa86a31a1a3d1c350812b0d4a48bc15f8ee30d520dbc7b7900d18c235e4844814b01964cb2598c6a915223a140598115166202fc8bf4de7a42e20ac6f38c451e56205444f90412326329c66884cd24793d166fc92171a662efc35186ab074e3a0c4948e751f9a45d48c086a70d4a3d1c3508f8b245e01bc15f8699105215946228f2b1e8a227c8ab91a102a2416c930906da06e34b49144f479bf2485c35583a71d0624a473a8fcd22ea078c352922f0d4600c47a3906d1a662efc90b86a31a1a1aac74782370d4a48bc0f180311e8e49746b28f8b20824c3495d8bcaa0db497434c85f320d945d634d889d22e939d67448df919be30447d68d331d0623fc61e86ab074e24a45f190f31e4e28543528a010d463cec7ca8e750d522a448d482371ab21a9c53f900116623c5c8028d2f1dee3c6c5158a2d1fde26cc2f18f811d4a3bac5ee8d971a1a3a3c9868bfc9b2f485c7d68df9142a1a94741922f0d4601bc50086991052365c40a9119113a4c2a78bcfad18223a2466f92171bf2280435583a712523a0c5f190f31e7639d454891a91ab21a9c47f8c3d1e4e3e5453f900116621aa450a86a5245e1a8c03790fd1f9e2a7454f8f17066e190c77e92531ff2287c7f0909125f23eb47448df919be30446999217235235643538e75152229fc74188ff187a1aac1d3892917c643cc7938a011e763e548008fcf153a1aa454f83371e2e350450a90fd0d4a494c7fc8a1f21aa3c6c4d98ea51f622f6c321823706de48bc351806f057e343474780d9201a4c34689925b1a894be64148d97102a446497c4ea5a42e34cc8d48d590d4e1a947c586ab1cea1aa408a83a7245e1a8c03782bf1d4a00b424a9157212a) (ReplayFast.packedGroup 5 0x1a6c24a90db03ce38bc84a50db98223a245df8cdf242e37e47d68a011d0639d4458922310524b8c34c86ab0d460e9c4948fcd18064b2c47f8ee5228e3d0c73e90db1cca30f47938f3b1f2a40145fb869b19ca20546c0889d142a1a94917806f057e2cd47ae8d3317aa31d49678ca89a672efc7d68cdf1bf2485c6998e8918221a8c037922f24461a6473a86ab1d060e9c7a1869b19ca3d7489c8a01116220a497189291f9a300c96588ff1dca451c73e90db1cca30f47938f3b1f2a40145fb8a151fc2287c1f785650d4a17cc8d0902913662f5c2c38d21176e3f6c8e1914aa27330447448bbf19be485c6998df91f5a28047418e751162488c41492e30d321aac35183a712523f3460192cb11fe3b948a38f431cfa436c7328c3d1e4e3cec7ca900517ee1a6c67288151b02125444e85650d4a17cc50a922f00de0afc89c93071b12445c8d092d5166a3f6c60d8ca994fe32a27a1d2170d4a488c34c85f3245e1a8c03782bf03c600c47a19118a447337c5df8df91d123eb460892171d0639d44588c032596285435288ff187a48bc351806f057e2804911892921e63c9c87690991f061a6c8ba8e7d092a3f3486d8fe11e76399450f8f95200a2fdc9148bd9164e2ca459580db1f36304c7cf8d111f223f5c7028567086e10cc5f18be91ec229fc9888ff92695304e66f8fad177e37e4744921718223e6c5008e83244624a473a8f8322ea3f344588c03259643cc73e90db1cca23fc61e8f271e763e548028bf70d3636049818c13142a1a9435186a122622ff491d8c349f373eb45df92171d12337c6088df914023a0c91189291cea3e0c8ba8fcd1162300c96590f31cfa436c73288ff187a3c9c79d8f95200a2fdc9818a150d4e2f8c7cd5229a4521a9c5f18fad242e2efc66f8df918223a249148a011d06488c4948e751f0645d47e688b118064b2c8798e7d21b6399447f8c3d1e4e3cec7ca900517ee4c0c50a90d724b148a67448cdf1f5a485c5df8df9182234cc5008e83244624a473a8f8322ea3f344588c03259643cc73e90db1cca23fc61e8f271e763e548028bf7142a3f8450f930321da1a94351806f057e1aac91492171f061a6c91786a3219234fc5c98f4b0d4148a691493331a5e2a4487e8a7f1a7a3fe41c7835320722ff493e522999be3eb490b8bbf1bf23a246088a011d06488c4948e751f0645d47e688b118064b2c8798e7d21b6399447f8c3d1e4e3cec7ca900517ee285435286a3245229fc73c86a32336481273cc6a1226239e2914cc111d12337c7d69217177e37e469990ed21321a9473a92291a5a2804741922312523e0c8ba8fcd1162300c96590f31cfa)) (q (ReplayFast.packedGroup 3 0x17cc1f792e31dca451c7938f430d4e460498d8f071e7608dc6048353041e4b3c1d38fc51cfa358466b912e9e772efc7d68df919be30447448e8311fe30f473a88b118064b2c911882925c63b948a38f2714021aac3518f430d4e460498d8f3b1f2a3c1c34c83ef0d4a17cc50a86a1221a335c7154f438d560e9c7d68e8919be37e490b8bbf18221a9473a92230d320fbc2f98f430d42335c5488e8311fe30f44588c03259620a49718ee5228e3c9c500911d1f2a26c483f8d61142a1a8c4948fcd221a4d3c78d9005143e2fdc87e8ff925da28ac5168fef260617a47d5918117153d0e90b92230d321a9435583a71e86) (ReplayFast.packedGroup 1 0x3528e511bf2337c7d68bbf242e304474486a30d563a0c47f8c3d0d4a285473a88b118064b2c91186991052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040000088000000080000000000008000000084000000020000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040000088000000080000000000008000000084000000020000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040000088000000080000000000008000000084000000020000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 86, 91, 123, 175, 207, 211, 234, 250] 0x400040000088000000080000000000008000000084000000020000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
