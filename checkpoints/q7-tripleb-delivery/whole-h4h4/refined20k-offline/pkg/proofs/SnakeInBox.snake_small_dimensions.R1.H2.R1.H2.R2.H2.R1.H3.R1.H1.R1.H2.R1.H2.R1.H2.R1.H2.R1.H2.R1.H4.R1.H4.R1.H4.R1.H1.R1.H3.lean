import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x12263d272)) (leaf 0x18e31461883)) (.fork (leaf 0x1a214426849) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1696cb29a)) (leaf 0x1e23a473869)) (.fork (leaf 0x1a228448889) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14267d284)) (leaf 0x1b6354698c3)) (.fork (leaf 0x108a0f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x13466127c)) (leaf 0x1b63346588b)) (.fork (leaf 0xba16c2681d) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1568fc)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x15369f28e)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622b448831) (leaf 0x111e1c268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 32 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 52 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 41 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 37 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 46 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13c8c8)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ae17c2b853) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x152874)) (leaf 0x1de3ac7386f)) (.fork (leaf 0x114197) (leaf 0x12c8a8)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x14968b288)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d432835) (leaf 0x12581a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xda19416825)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x13ae6e280)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619431823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x4f01e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x130830)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x15e6b5568)) (leaf 0x1d639c718c3)) (.fork (leaf 0x1922a444809) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1722dc5a899) (leaf 0x118e2a26c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 43 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 39 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 49 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x126e46274)) (leaf 0x1ca354668c5)) (.fork (leaf 0xe615429813) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1706d929e)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e2644b893) (leaf 0x12b826)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x145e84286)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1376674cc)) (leaf 0x1da3446684d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2b3)) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x149862)) (leaf 0x1be33c4f85f)) (.fork (leaf 0x18622c41803) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x114e22442))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 33 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 54 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 42 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 38 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(start h 1 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13065927a)) (leaf 0x1a232462889)) (.fork (leaf 0x1b21642b849) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x154878)) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14d693524)) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3983b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13de74282)) (leaf 0x1c234467891)) (.fork (leaf 0x1d21e434865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x102139) (leaf 0x79072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x14c868)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1822fc5789f) (leaf 0x1388c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 36 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 44 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 40 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13a8c4)) (leaf 0x1aa334628c3)) (.fork (leaf 0xae15429813) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x16ced229c)) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0xeddd4254)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1438d6)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x13f84e)) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1742681d) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1578fe)) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14227c4c821) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1488e0)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043c861) (leaf 0x12789e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc59833) (leaf 0x113e2026a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 33 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 38 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x12de54278)) (leaf 0x19231c62889)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x153876)) (leaf 0x114a27)) (.fork (leaf 0x1b22644b889) (leaf 0xf55e3258)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x14585a)) (leaf 0x1c23646a859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10a13f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc56891) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x13be70280)) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1d432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x6604c)) (.fork (leaf 0x1622a453889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1616bb296)) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de39c678c7)) (.fork (leaf 0x1722dc4c839) (leaf 0x11b62f26e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 35 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(pinD h 58 0 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 39 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 50 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x12964b276)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe615c29843) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x173ee02a0)) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf15db256)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x144858)) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ea1d439865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1386694d0)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x10aa13) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2bb)) (leaf 0x85)) (.fork (leaf 0x16e2bc548a7) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15b6af292)) (leaf 0x1ce394718a3)) (.fork (leaf 0x13224444809) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1368bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 34 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 55 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 38 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(start h 5 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 48 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13e8cc)) (leaf 0x1d236464889)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x15587a)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x15069928c)) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1f61ec3983b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda19426845)) (.fork (leaf 0x1e22c457891) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x142854)) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3284d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b45582b) (leaf 0x1318b2)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x165ec4298)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb155b2b4)) (.fork (leaf 0x17e2dc5789f) (leaf 0x11fe38270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 45 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 51 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x12363f272)) (leaf 0x1aa324628c3)) (.fork (leaf 0xb615c2a853) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x14e8ec)) (leaf 0x1d239c64869)) (.fork (leaf 0x16625449883) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x142e7e284)) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x134e6227c)) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x188f0a2ac)) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822844f899) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1546a128e)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3783f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xea1cc32863)) (.fork (leaf 0x16e2d459893) (leaf 0x13583a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 32 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 41 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 37 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 61 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 46 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x12ce52278)) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ae15c29817) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x17a6ed2a4)) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1422644b889) (leaf 0xf45e1258)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x149e8c288)) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39857) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10413f) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc568a9) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x13b66f280)) (leaf 0x1a233c668c9)) (.fork (leaf 0xda19431825) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x101dfc260)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x15eeb656a)) (leaf 0x1d639c71863)) (.fork (leaf 0x13623445883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ba354668c5)) (.fork (leaf 0x1722dc5a839) (leaf 0x1378be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 35 5 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 57 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 43 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 39 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 49 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13b8c6)) (leaf 0x1ce324638c3)) (.fork (leaf 0xe616c2b853) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1508f0)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf05d9256)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x146685286)) (leaf 0x1b235c63857)) (.fork (leaf 0xea1cc32855) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2c4578a7) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x137e684ce)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2b7)) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16a2b4548a5) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x15a6ad292)) (leaf 0x1d639c728e3)) (.fork (leaf 0x18624c41803) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x115623444))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 42 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 38 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(start h 3 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 48 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x13165b27a)) (leaf 0x1d232462889)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1816fb2a8)) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1468dc)) (leaf 0x1f63746d89b)) (.fork (leaf 0xf61cc3583b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c457891) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13ee76282)) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a432829) (leaf 0x122894))) (.fork (.fork (leaf 0x105139) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b45588b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1656c3298)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc758e3)) (.fork (leaf 0x17e2ec5789f) (leaf 0x11ee36270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 36 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 59 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 40 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 51 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x125e44274)) (leaf 0x1aa334648c5)) (.fork (leaf 0xe616c2a853) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x14f8ee)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x145683286)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x19222424809)) (.fork (leaf 0x1da2c45688d) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x136e6627e)) (leaf 0x1d636c6588b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x18c7112ae)) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16629c51883) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1576a7290)) (leaf 0x1be36c6789f)) (.fork (leaf 0x12622c41803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62dc59893) (leaf 0x114621440))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 33 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 42 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 38 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 62 7 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 47 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13d8ca)) (leaf 0x1b232463889)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x17def42a6)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x12d82a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x14ce9228a)) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43b839) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x141852)) (leaf 0x1e2344678c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x6a054)) (.fork (leaf 0x1d22c454889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x161ebc576)) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2b44680d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x11c63126e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 58 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 44 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 50 6 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x12a64d276)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x176ee62a2)) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e27c4b817) (leaf 0xf25dd256)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x148e8a288)) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1942a835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1408d0)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac32863) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2bf)) (leaf 0x87)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x15deb4294)) (leaf 0x1d6394718a3)) (.fork (leaf 0x15226444809) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45b8b5) (leaf 0x117e2826c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 34 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(inc h 56 6 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 43 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(start h 7 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 49 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x133e6027c)) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1857032aa)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12e8ac)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14785e)) (leaf 0x1c23746d8d5)) (.fork (leaf 0x102a03) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c457831) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x141e7c284)) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45582b) (leaf 0x105e04262)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x14d86a)) (leaf 0x1d239c72869)) (.fork (leaf 0x19e2bc4780f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb255d2b8)) (.fork (leaf 0x17e2dc5783f) (leaf 0x1398c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 37 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 60 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 41 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x122e3e272)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1a214426811) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x14e86c)) (leaf 0x1f23a473869)) (.fork (leaf 0x1a22c448889) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14267d4f8)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x123816))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec578ab) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1346614c0)) (leaf 0x1b633c658c3)) (.fork (leaf 0xba1542681d) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1887092ac)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x153ea028e)) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x20238440861)) (.fork (leaf 0x16e2d4598a3) (leaf 0x111e1c436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 32 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 41 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 37 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 61 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 46 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12c651278)) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ae15c29847) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1528f4)) (leaf 0x1de3ac678af)) (.fork (leaf 0x13225c4a889) (leaf 0xf3de0258)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x14968b514)) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39857) (leaf 0x12589a))) (.fork (.fork (leaf 0x10113f) (leaf 0x15a29416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x13ae6e4da)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd219431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x5602c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1308b0)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x15eeb6294)) (leaf 0x1d639c718a3)) (.fork (leaf 0x11e23445883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x13783e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 35 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 43 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 39 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 49 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13b846)) (leaf 0x1aa33462845)) (.fork (leaf 0xb615c29843) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x150870)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x12b8a6)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x145e84506)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439835) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba1540e815)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x137e6827e)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xbe15c2781f) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2b5)) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xfedf625e)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1498e2)) (leaf 0x2023846f8d1)) (.fork (leaf 0x14624c41803) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x11562326a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 42 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 38 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(start h 2 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(pinD h 48 1 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x130e5a27a)) (leaf 0x1b232462889)) (.fork (leaf 0x1b21642b819) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1548f8)) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x14685c)) (leaf 0x1b23544c859)) (.fork (leaf 0xf61cc3585b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1622bc54831) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13e675282)) (leaf 0x1e234467891)) (.fork (leaf 0x1d21a432849) (leaf 0x122814))) (.fork (.fork (leaf 0x104139) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc568ab) (leaf 0x103e00260)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14c8e8)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x129822))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1d239c728e3)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x11e635270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 36 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 40 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x125643274)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1a615c2a853) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x14f86e)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0xee5d5254)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x144e82286)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x15222414809)) (.fork (leaf 0x1da2b45582d) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x13f8ce)) (leaf 0x1d636c658c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x18bf102ae)) (leaf 0x1f63cc758db)) (.fork (leaf 0x14227c48821) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x156ea6290)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043c841) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x11462126a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 33 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(pinD h 54 0 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 42 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 62 6 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 47 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x13d84a)) (leaf 0x1a232463889)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1538f6)) (leaf 0x1f63cc59873)) (.fork (leaf 0x1422644a889) (leaf 0xf5de4258)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x14c69128a)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x106a0b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x13be704de)) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ca19422825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x6704e)) (.fork (leaf 0x1d22a453889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x161ebc296)) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19a2b44888d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1a233c668cb)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x11be3026e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 44 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 39 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 50 6 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x129e4c276)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe615c29813) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1518f2)) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1448d8)) (leaf 0x1ae31c4b857)) (.fork (leaf 0xea1cc2a835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x140850)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021842f821) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2bd)) (leaf 0x7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xffdf825e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x14a8e4)) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x11762726c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 34 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(start h 6 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x13365f27c)) (leaf 0x19e334658c3)) (.fork (leaf 0x1b616c2581b) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x184f022aa)) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e25c4781f) (leaf 0x12e82c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x150e9a28c)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61ac2d83b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc48831) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14167b284)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62b4558a3) (leaf 0x105603262)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x165ec4586)) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e27c4780f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x139842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 37 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 60 6 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 45 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 41 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 51 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13a844)) (leaf 0x1ca324628c3)) (.fork (leaf 0xe615c2a853) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x16c6d129c)) (leaf 0x1d239c54869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x142e7e4fa)) (leaf 0x1b635469853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12222408809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x134e624c2)) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x15787e)) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1c22844f899) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x148860)) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12781e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023c440871)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1358ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(inc h 53 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 41 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(prev h 37 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x12d653278)) (leaf 0x1131c7)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x17aeee2a4)) (leaf 0x1de39c678af)) (.fork (leaf 0x1722644b889) (leaf 0xf4de2258)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x149e8c516)) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc2b837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10613f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x13b66f4dc)) (leaf 0x1a233c66891)) (.fork (leaf 0xca18c22825) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x5d03a)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1025fd260)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x14b866)) (leaf 0x1e639c718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc54839) (leaf 0x11ae2e26e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 35 6 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 57 7 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 43 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 39 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x128e4a276)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xb615c29813) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1736df2a0)) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16e27c4b893) (leaf 0xf0dda256)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x146685508)) (leaf 0x1ee3646b857)) (.fork (leaf 0xea1cc32835) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc588af) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13866927e)) (leaf 0x19e31c4784f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2b9)) (leaf 0x5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xff5f725e)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x15aeae292)) (leaf 0x1ce394718c3)) (.fork (leaf 0x18628c41803) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x13683c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 34 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 55 6 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 42 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 38 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(start h 4 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 48 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x13e84c)) (leaf 0x1b234464889)) (.fork (leaf 0x1b616c2984b) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x181efc2a8)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x14fe9828c)) (leaf 0x1f636c6985b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12689c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x20230440841)) (.fork (leaf 0x1822c457831) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13f677282)) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x108139) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc568ab) (leaf 0x131832)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1656c3584)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb0d5a2b2)) (.fork (leaf 0x17e2ec5783f) (leaf 0x11f637270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 59 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 45 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 40 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 51 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x126645274)) (leaf 0x1ca354648c5)) (.fork (leaf 0xe615429843) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x16fed829e)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x145683504)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439835) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2c45682d) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x13766727e)) (leaf 0x1d636c6584b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x18ff1862e)) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12f82e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x157ea8290)) (leaf 0x1be35c6789f)) (.fork (leaf 0x14622c41803) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x114e2226a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 33 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 54 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 42 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 38 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 63 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 47 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12fe5827a)) (leaf 0x1d232463889)) (.fork (leaf 0x1b21642b855) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x17e6f52a6)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12d8aa)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x14d69328a)) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3983b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1418d2)) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21c434865) (leaf 0xced96242))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x73066)) (.fork (leaf 0x1d22e454889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1626bd296)) (leaf 0x1d239c638a7)) (.fork (leaf 0x15e27c4888f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1822fc5b8af) (leaf 0x138840))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 36 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 58 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 44 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 50 7 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13c848)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1776e72a2)) (leaf 0x1de3ac738af)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x12c828)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x148e8a512)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ea1d432855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x14227c1081f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x13a66d280)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe619431843) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x63e)) (leaf 0x4e01c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x15e6b5294)) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19226444809) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x11862926c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 56 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(prev h 43 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 39 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(finish h)⟩,(filled h 13 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 49 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x133e604be)) (leaf 0x1d636c668cb)) (.fork (leaf 0xba16c2a81d) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x15687c)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xfadee25c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1478de)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x104a07) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b454831) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x141e7c4f6)) (leaf 0x1ae35469893)) (.fork (leaf 0x1da1b43284d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11620c05803)) (.fork (leaf 0x1d62b45588b) (leaf 0x105e04406)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x168eca29a)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16224447889) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb2d5e2ba)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x121e3c272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 37 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 41 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 52 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x2bee3d881610f652be62068a0e95ef02fc2b04af5892615b255ec4210a4e2af2579c56507f20c5c1e68ac695e305ec2b34aef84e215ea576c4f50bd213da512c913144a2452575c5b102f52ba644c822f11352b9e47888f30a0a141c5074ae5941e10342494ae387f20ff452a4ae1840e0a2256fc3770a1528b60368a2d0ac12b7643b888495b7231c51188c895af24b456b4ad987b21592513ca27126d2b5e513893495ab134412a856a958f2b1c2b24ad3853604bc1444ad185360a22567c3a707412b362fa850a9597248414f8922944f24c4513893295930d942784ac78a820d941e74ac5879a0f2c5054ac38ace050c55b4ac1826e05ea55fc3990bbe0e6a528ca510add2ae62b8812f15712af62b5845b0bd6116255dc17d0acd27fe4ff856c95730a5c1454ab782f2159a55ac1f10ad52ace1438570956307440e68a08955f159c0c4813702fd2ab61b08398955728541a8837b069d2aa60958182954f060c2d9817c954b11742f4845e9547139c2748a0a9543119c2328a0e953b127c54e4a9f898212f42be49ff93fe123c54ec4a3141d2a6e1d185db07392a6629d852d05152a5e1538282952b086c10c8a0893ff15b424589ff091d2a4e2af824300b20292548c211041e2822547c1f303f22832546c94f12bd28ce5198804951728cc4014a8994662002543ca330ffd292e525872a950b292c3944a8394961c9a540ca4b0e4929fe5258722947b28f438e4a7d947a1c6a53dca3d0e3129e651e871694ef28f438a4a2f945e1bfa53aca2f0df929ce51786fa94e328bc37c4a6f945e1bda536ca3b0d3929ae51d869a94d328ec34c4a6794761a5a532ca470cf52906520866a94c729043344a439486197251bca430cb529363268a4d146e18fa530ca4d0c75297e2ae842494bb156c0234a5b8746174c1d04a59842e282252bc35b074126664cc8a0894ab02ec2b04a5390262054528c423038e15aa519c7fb142e1ff2516c31d00de1592517c6f3142a1bd251ec7110e2628e61b3856e946b1c042d1870294631cb43978a3f81fa0de42b14a4b8e3e28743904a458d8e02c43644a4f949e1b6436386c9148a293c5248a3b0db2292c346869d0d5e293c36d86b70d812916350859d0d45292e36486c70d0616543424a4f949e292c51d869f14921a445228681148219c451f8a31146a28e451e8a2f145a25744ad8600945b28b43074a2f945e187251eca3d0c4d28e651c8634946b28d43224a319462195251fca3f0cc5292e51d8a49148e290452186b30d6a1a84351869d0d1a1a3c34186850cfa19ac32e8a4b146e28cc31e863f0c7218b44e9862a949719343238649016a292a527c6b70d8929365268629142218aa526ca330c59292e19c856094771a4c50d86949493291c522867e948f291c5248a3b146e28cc32786510c9218f431f86390c5a27443154a499486197a523ca410cd929165228a43147e1982522ca410cdd290e32b8a190cb129063328a130ccd28fe5188a3b0ca528c651a8a310c8528d651c8a350c6528e651e8a390c4928f651e8a3f12b625642ff4a3f945a183251eca2f0c3528ee5188a370c8128c651a8a310c6128d651c8a350c4528e651c8a3b12b2255c2fe4a3b945a182a51cca2f0c3128de5188a330c5d28c651a8a310c4128d651a8a3712ae25542fd4a37945a182251aca2f0c2d28ce518861f146628d44a989510bed28d65168604946728bc3094a31946228cc4aa89530bf128ce516860694631854517c55b0c2128b62ab8602945700242e6800a945300242e5800a944f00242e4800a944b00242e3800a944700242e1800a944300242db800a943f00142c68006943b00142c58006943700142c48006943300142c38006942f00042c28002942b00042c18002942700042c08002942300042bf8002941f15742ac8578941b156c2ab8576941715642ae85749413155c2ad8572940f134c0054a058872001a501c437000d280621a800693ff10cc00349fd8862001a4fdc42f000d27e6216800693ef10ac00349f58852001a4f9c401000527c61b7800693df0db400349ed86d6001a4f5c369000d27a61a6800293cf0cb400349e58656001a4f1c329000d2786193800693bf0c9400349dd8646001a4edc30500052766181800693af0c0400349d585fe001a4e9c2e5000527461718002939f001c1708004939b001c16f80049397001c16e80049393001c16d8004938f001c16c8004938b000c16b80009387000c16a80009383000c1698000937f000c1688000937b000c16780009377000c166800093730024165800a936f0024164800a936b0b1c00449b3858a00224d8c2c3001126be1568008935b096c00449ab839600124d4c1c90009269e0d68000934b06ac00449a381e600124d0c0f10009267e0778004933b03b4002499b81b600024ccc0d90001265e06b8000932b0354000499380fe00124c8c07d0009263e03d8004931b01e4002498b80ee00124c4c0750009261e0398004930b01c40024983809e00124c0c04d000925fe025800492fb00a4000497b804e00024bcc025000125de0028023000d25d60028021000d25ce002801f000d25c6002801d000d25be002801b000d25b60028019000d25ae0008017000525a600080150005259e00080130005259600080110005258e000800f00052586000800d0005) (q (ReplayFast.packedGroup 6 0x1c143708a6e946328c43984a658d962d3635286b894cf18e45334a2b8c6e299a546ca8d14562d344a24a2b94562532546ca8d14ca2d344a14a659456252a512ca25122229944844a25944a246253dca7b121e29944834a7b944a245a529ca5315aa2312529cadb119d2d465a88ad511852d4656d88cc969f2d3c5a88a5310392d465a88828969f2d3c41a4a83950629ec529881a94f72d444134a83969e20ca5b4cb691506294c40c4a8396a220925b4cb4f106128865108b6914a6205a5b4cb51104528865a7882e946728cc5108b690fd9288651087f895172a2c5418b690fd52a0e51087f695132a245418b690fd12a0e51087f4950f2a1c5418b690fcd2a0e51087f295032a045418a730e1229ea540ca310e692d1e5a38a8114f229c43834b4794621cca533ca67168e2d2c5318a3714c22d4a59bc8b511662cdc459824511692cde261856c96770f742b583e107c60f7c59d8417141e0bc422e8b37167930160c380e902a52d8e44c889b16562d8a601ca17088610742014b41874a2d02509ca1300ae014a600ca1300d2014a590ca1316412af655e856a97ff143428c850a97fb29240d04aa98ace06245544b458126284c0338209026a2d125fdc56715e216a40bf4bf9943602025fbc28b0ae12fd6141857097e70f5c2b24bf187a615925f7c3d50ac92fb61e8856497d7087c2b64be9942e100a5f3c4f30add2f9627c856e97c713d42b74be189e215ba5efc4f70add2f7622c856a945328a41604bdb8152157a5ecca1b065d2f5e248856c97ab12342b64bd3942e06ba5e8ca2d0aba0c7a5e7c48f0ad92f3622a85689797114c2b44aa5954a15aa5e4c4610ad52f1e22e856a978b285406e4bc3843a15b25e0ca1d06e12efe5098052977b028c2af4bbb815a157a5dcc0a50abd2ede053855e976b02ac2af4bb383c615a25d8ca1100552ebe0f08568975b04642b14bab822a158a5d4ca1900a12e9e0888562974b28541a74ba382b615925d0c1ef0ad52e7e0f48568973b07942b44b9b8726158a5ccc0b90ac12e5e05b8560972b0a142b84b9382fe159a5c8c1810acd2a9e5538566971f284c1834b8d867a15825c5c33f0ac12de61a0856096af158c1bb85150725290601d80390ad20bb42b14a7394e6290437386e90dbe1b7435b855f0196158436386cd0d762d5c35083350d45290652086c716f2157c35b86bb16ae1a8404486a29713044c2b14b87813202545044b858ec20eb43b14b83817a15825c0c3a514ad2dfe54d8b2f0752283a5bec4a7095e15f25a9cb530c95290652086d095972b2c4934b7b959624925bcca410da52d2e5a58676968f2d1c3434b778ad200d44c181e496e72dcc2b74b7582a216940aa4b73921614844864b7190b607ec42e4b6f8f620f943d94b6d9132129444d49a98ad2078c4d481e496d70eec0938a0f143e28325b4c7e514921f8a5b3c7bd0f7e1ec43d987a50b6a1e725b2c85b08d221725b1c4a90af92d861e7856496bf079c2b44b5d8abe02942cb80a296b715a40f5858f03cd2cfe5508b3f141d2d66250849d0af929361878a458abe02b42c780a894770dec1bf8a0a94930fdc2b38199033e15941ff8560948f159c0c58af0949f159c0c5817b14d7052c0a48a0894db0d941cc4a2f94220b9a51ec3850702282a4cdc99b134e2822525c4850902282a51ac85b03fe21725aacb55146a292c51e8a750e1e28bc5368a6b149e291c5248a3b0dde1b7437886a10d6e291435086dd0ce602742af4a458cf61a3c52286a30d421b7c36e86830d0a02bc19b8560948b1a74345869b0d621b0452286d494d729ac35586b70d7d29b635b8a6d0d821b5c52786f0946b28c439c4b558e9a1d2c5aa873b146a1cf25aaca750e1629f45428a4394621cda53aca751486290436b8b5514da1b0a521c6ed14821b4436386c90dd61b7c2cf86dc94832d5435b86be96af29a43534b5594d229ac3564a6994d22d545ab8a4114862d4c5264b57969619e25aacb470d112d4e5a985610c920bec3234b538c8e2c1c3244a218fde28843f84b51903e287c4104b4f9056113c4164ad595aa158445f825711792b5645e8ad5117d29964818b0b12092b2e565892305322482565cacb0ae12d3649f8a29128128ae4a38a2b129129b653586b114da2d1c524868c94d729ac5a68b4b14c92d365a3868a969719cc2af80610ce928c63968a310ace0e243974a5394a615ba5a4c1590ac92d1e3418a2d0d092d1602d80529687286c5064b4186b60e7a59fc40d08a92cf6239857c967715ac22c846105e22cdc507846d0af92cde2358b36967323c413788f2966f11c45074b358a22142a599caad141527661ce8b2f13b2283a4f3c56113c6279c19f4b31891215b2597c39913d60e72596c20304022832595c89911362ba4258856c94b3084c52c4b29851215c2593c4db09ba282a592c3910ac528fe51f837d0acd2c8e2b3813f020a0aec0cb8178964304b40294b1f888a11245054b1d8116023c5044b1b88ee11e450749df8ac20d044ef833c9633122c2b64b1782be283258ac05f01492c4e47884fd11e52c4625684b3141d2c3e5478ab4961b053c2c88152961709fc28b856896130e3c08b85a702212c1e02282fd0ad52c1649482a912552b2e4908923159614bc2b64b0386ca15ba580c3a10ba20e7a57fc4e309c2282a57ec7670ef9) (ReplayFast.packedGroup 6 0x305e2b180e9006203e45c44a7f94fa29fc65986c6978715b402f8bc3053a16fc5f54a1d943a283a59bcb37182d2b6e59b8ada98ff31fc56a4a8798fa2a1a5b4cc7d16d128ae63f8a2b14c61f32541cc7d1505301e63e8c06948731fc5214a8198fe2a0251bcc7f146d30be63f8a2b185d2d2e63f8a2b169528c65158c7f146128965158c7f14c61f22537cc7f145629ba53bcc7f145629da53fcc7f145629fa53ecc7f145629f253ccc7f145629e43d34a7394d229ca5b9cb73144929ee5b98a7a9887310c60d4c19988630625a8cb3716a1294e59b88b114a533a662188d499cf310c46b4c3d987a07042b64aa98ace065c5544ce581fe04045044ce395f61ef2670c4470ad5321e20e8c86979f2f542f28bce99bf157c120802f177133762b4802f17392f762b582f90a4e2f7266dc7b102da1eca66cc51f0add335e0e981d714112f0e2b6805f053a2f0a66ac56703122fea669c56701ee291a668c5650a820d945f94ccf832a2e42666c567032e02145c94ccb945631fc53b8b8515f9332661f82410975331e0fa81f70af52ed62af8bb70b222ed2662c0e919892c562af803704862c52647c29d191d331601b827d02352d565b8884f106e20f265fc297026e2c325f6cbed0bc62d82661c09103120adc5fd4a6998fe29a4661874f198232fc5aa4cc394862d52660cc9d0e75310e4688c5311a531fe38080eb0e0528ae515855e98fb31f463f856c966f157c59b8c430ad132fe5408a36997b0cc418b8b8e93fb021407c89fc98ab0ccc17a8c5499772e1439e4cb98ada0c342598b30996f282c51e833305ea28ba65ac41517d132ce36f80cb0db927ee4fd8bde996308fc11e4caf86620ccc5054b258ac60ea41bb8b249557282c57f8363155527f601f802d1761274e4e989d11719280e50189fd17a932b62b5852305f22f72638c06318e127ee4fd8be099570d1c1a2857c99530e941ac8a5a967f15a45508b3e994f07f45064c6f8ace06546374ca5874a283a651c3a707392e2e2028be8991f017c64749e593ca27745c54a678f620f9c3d94a7d8d6e29f2515ca2b1482299a650c83d109d327e3b083bf0ec525fe5ed897f177132763b0811f0ec5326e44c8233113532661ad8bdf13de0e8264bc8dd11d132561f48a0e93ab29b41b289d499271d841dd876299231e1c3c74c8f81d20532646c2970519322e3d883e90f652c4644c8b11113532264f189dd179d321e2048be8990b04fc0a08a08990704cc09a8a0899031d841d9876298ff201c0e08808988722cc62188b498fb201c61e880898f706340c2857a97970d9428f8a6d13ab27541d04b3f941e2cfc20685cf179531e617c856098bb15941ef8c5c98ef15142b74c758dbe1b7406680cf141931ce44888a098e301545df4c6f82062ada561c197158531b628685130af92c965ab85d7164931ae28f8a6c98d30f845074c678f1e1e92632c2f915792b962b084cf0ac20c6c17c8b8c93db159c55b85a7172527c64f889ed17e527fe2b689ff153a0c345724c638ae204dc14d8b9498c30ddc1c38a470ac5317e0cb8b96989b31342b24c5d86ba2fca5d6c563175616845d64ad38ae20a9c5694c5b8a4e29b262cca2d00d62e3262bc24f010e08f2576caed0add27665ee8bc713ee276262ac2e9145d314e272856e98a313542b74b9f842e02345904b9d973a16e45cf4c47970e311a5e4ca0f1542105c5e44c4f89ae13645054b3f967e15a2626c31307c22b642ee8bee9807135c2058c02962b157c0c78b1495a72b4c2b84c4b8ae20a9c5fa8147028a2822624c05f17d5311e127823c964301a402b8b20988b158c0c780df1711310e12384c70ad931060ee81df141130fe61f84c3048a15b261fc4c50ad130f60df84130ad12eee2af8bbb0b262eda61dc87b111d30e643d888a986f217c4384c3590762132510c83b10a12a1e5438a2098671ed43e44c318f6a1f32617ca790f4130b63c587a098571e2c3d34a6f94de1df2614c7410eb128c6518875294e31d043a94a639696298c3db4b4b94f22d2c3d14a7994f229c43c64a7994de29e43bf4a6f94ee29bc3b44a77946229dc3aa4a3194fe28c43a14c2792c62584508803f156200aa5b5c3b302462daa612c529084d308e12c80d298430a040244acb855605d25a6c2bf0349299615f8172968f0af40b84a7d94fa1b345a38a650dc929fe53e8a7f169a1b3a512ca251595307e47788fa983b23bc47c4c1b91b2239260cc8d911c5305e4578a52982b22544534c13912e2292608c8951149303e43b8886981b215c4344c0b90b221a2604c85910d5301e5a7884494671f4c5194b3d8faa28ca5a9c7af0f8129863d687c094eb1ebc3e14a738f0a1e5a5aacb550ee929a65aa877294fb29f453486a894fb1a9435e4a8d92722a32542c939127928de51b875c948728dc3ad4b55946e2d543af4a8195021d1251bca3714862a1453e8a7314ea1c3251bca810e912b565408746951b24ec5464a27925e289a565c91f15952dee48e8b7a944b24045124a7b91fe29ea529c8bb14a52d4645c8b5095b722dc56d8ad511812b6e56d88ca969f20445a74a83901e2a0a5b4c80d16d128864058a2094671f845194a8b8fbe2a2a544c7dd15112a1e3ed8a8694c71e7c5a5c78914e31dec53cc76514df1d4453bca310e7d29fe3718b46946329945188a7f14ee))) (q (q (ReplayFast.packedGroup 6 0x35cc5f28b4a946335cc5184a259ae62f945124a6f9ae62f945374a7d9ae629f257ecbe515f929e65f28d7314f129ce5f28a7294d32f9453487850f312c165828a2695af2c1456b4d959a7e21ca6c9cbe50f0536465f287809b1f34fc43a4c6987be31a2613c031184d2f160708bc49b1b150c6994d8b81d20a5c1364d89899e32b26c3cafb0f352ef601b8bbc9b0b1eec3c38c2c93b30be44ef89d89b070be4291839c986330c468e4d818ac600dc6c04baf8b762eba6c0c56301c22e2613e8b889aaf038c6ab4d7f8822358a6bec8491a12212a582cb050ade24a42a2892a960b2c142b24b678f562d9a65ac16d02d2283263bcc771a6527a609b8a7497cb1ddc6bd877899c715943ce87a919c5276e2b88295041a2e526bdc1390ace0f24098856497eb15c410a82a71ad315c46b48bf494030e541cb89fa93f32e644754d679ace04c42b7851f13f627e45008d7b1662276c5f289e90ada152c2b88d03052e15c41538b2917ee121c10d8d0f142232d45054cf7848633da6bdcd670a9615c409882951a062b826bcc51515bd30662b3819718322e4a6bbcc33150d2f965f2856e9aeb282458e8a9518012f9628f8d2113d227ea502c29702a527e64fc8a0517c92f0e1218bc294ff29fc6b9c6a119da1a8a6b8c7910f4a329a500c9f514022f92570c2a715c135be26684629a9b01ac6a64d6d9a56214a6b5ca0900d2089a6b4c5c51651359e2b7856506ca147c4fd4d65951e05946634b318ada2cc42f78bd49ac715b425f8af498ab110462a4d618bda142a6afc51f09aa142a5a7c2b7169d2f0e2b681bd1785287611884ad14392cb642d8b2d10b9357668e87b90f95349642d8d2510b92a26070826c9a3b34745444a879a3a2a1a545cd1d15152cf668e8b3c946734745194a1d943a283269dc2430ad927062b584cd13b12ace54a8ab2979315941fc836506262fb24c4c22d1312089a552c56b154a0bcc5e449c5938a270417c8d3a974b13745d24d5b827a086c0338a129ab32db44444c918f7a2d9c5b78c909aaf0a740a64d1785e6345a6aac76107821d8a6a9c85b08ea2172653cafb0f712b9657283f90ac12f862b78be10be62f9a679c8f111e6141c6794a3590b6217451a8ca6933b0bcc1d4839c948b287c507498b931629125d1c565032e2e8c4ce8b489aa302142b04d4f85ea29b26a6c1971691352e0c3898c9a930e1c1bb856716d2061c2b14d4794922e4a58dc85b163621726a2c35507be0e945e04d4394920fcc5574a378a9615c268ec7d91a3a1f5a621cc43146e35043ab4a37946e1dba6a0c7610ec616bc3a74d3f90de21b410584870ad933ce4788cf311e526161f983f9130a159a5fcc3490696283a5aec55f048600dc5ae4985813615824c7c98b131e26145fc4d3d8e7a30a42b1876b0eda32743a78a70957729240cb8c7907392bae2b38aeb15752b0e56185669a7728f41cc4d3985f229b269bc56703122c745784d358a3e2afa583c2fb160e1582699c56f06ca147c5f04d3180be0532697c20b090615b25a7c567031202445784a6d87f229b25b4c56715e2166c5c84a758ae20a5c5fb4b5396a629d43d887b30f521e742da879a99cf050c6664a5394a6339a544ca8916d1290e521876e988728dc3b84ce799ce310a63ecce711c12a0e5418c7d169e211a696ca83108534ae54188409a532ba42b68b1107720ed45b14d1d8322157a5e4cbc90ad52c9e5938d1c989f10546274d0d93863432693c5670312320c5c94c99993215ba68cc9c31a3131262b6829d189131561ba8c54998b063c6624c878876321a630c38318c12aae4e28aaa9a4b11bc5968475143933ce13a8cf2956f2adc2b34bcf979e15b25c7c3c506120c445c74b9d973a15a2601c481180530a663f8c289a4729240cb8bed97da1592690c44d0896282a5a8c8ad16a1347e62984df17292ec60208bb09a3b282c51e835f07862e961a98ba49a3727ec5074d19937e11f420f8d0c9a2f0ea41cf4d1588322f2c5074d13826e06240a84d119556282a687c25f04c22822555c9c1137a0f0c5554c198126025c5044ced99da157a59bcb37183129de53b8a6f15fa32743a74985930a261c0a84a458abe01745224adb913a33a667488ab15b5263e4c7899302a1262e4c5899102a132961d48ca497d325d44b98c750abd313e627840717d13436593840b17d1342e2b58b650ad1342642d85bd10b9341e24382070ad92fde2b88b950b822fda682c56b099a2f1e17c8bc69a070ae42aa856697e315842668b8c97df2fbc2ec8bf0970715840cb8b829a0303dc07c8a08935726ac506498d829a26340a94cff8aca1e6c5b78cfd8f4a1ee253fc55f0d6e29fa58bc15d162d33ee1d28359074133e62af808501662eea67bc02f17652d9e3df8b670f361e9255bcb910b322ada5f1ca09163a2ec2533ca671916283a5bbc093177d2bbe47888f316722bba5dfc067177d33ce139856f141a141467949a993522ddc5064b9999ce237a5cbcb970b2e2e625f2c56f17ca176c5f14cf580c2157a50cca1904622832679ca19141d33c620f8be899df063c0a64ced81120cd42b04ceb909215ac430886316ca20e461a4c1b8ac2030c0328b8294c72ee44c58bb699470fc46514a978ae2050c54b4bab8ec21d8c09181271419267e5c4899f175526860a689a102a12b5606380c90af5) (ReplayFast.packedGroup 6 0x33ba5d5cbab170a158a5a5c54106260f6a6e4c567031204ac6664b5d8abe017c0c78b5c95fb29fc63f87571ad629c457e8dc90f0e2d2c5158d871861263e66d898e99df03a46774e1d99ea2f5a6e1c0e71b8533461098cd09bef157c0c78df69acb2b746084e1983e607e470c8d649c3730dc6bb498f962e263c5064e1982d6059c5064a13827a284a4c7c05d131d33f63c78cfd1b61385e6148b851ad52ace1538ab299b705740738b0c996b1ee45454a4587ce291465a49e19af627b2617c8651b1d28965128c2f13c127ee5b2883893c32dbc6bb4ac78ade137c5634b618aca15bc1b289d516c227845f94cd183b22f4a563c5650ade15041b28ac719a227544f0c9e113f5322e6458cdb1b8d38560ea8c569c27271c5884985949226144f64e11852e04dc5ca4c45806e03dc62249f18ad6212c5b88dca96b32a741dc8b5893f72f7c4fd89f1141d2fc66418d3696d3159c0c38c8316d131e663c8bf09c1f0c4c56c4af780ca2bda572cced010a2b92632c56b099e3192706c56b0842133c5ee4c4185f2277a5c3c1dd170e3102705c20718c53826696885295432a842b54ad585262b52703cd7b165138161b289d5074237f45074e03826e2b42700cd5b0ac12a361b289fa960b2c145464ad1840e2b426ffc6df17f21b726fec3af076215f26fdca7d14e137e64328d929bc7378c43e4ccf8ace03d46674df7806e09045dc4ad5851e2b525c8c0f51721303e01e8ba89b931e1c3c78c2b1b912a1644988a095071d840928762944b1e1c5a58d771b0e2892663c5d517ad35966b28163198d371e6e38760989f34045534bc186ae2f025a7c567026e2d3a4e1c9bf1386313a59ecb3d150528ce5198a82980f28cc6034b05960a2a126c7cd8f181d2a1e6c788829b27363c4404a439486364a621cc431b252a2e3e88a8a9b231db46c84cff8ade151415485649aeb32146ba4cb79a4232da6b1cd630ad936b66d6857099ef33dc2b44ce799ce159a686c9bf1a192aee0ca8aba997b121465e4ba587862e926adc0831ab5375e6eb8cfe984f03e46134c3398662a1a61dcce9187622726fac13d18eb015c0a6499b8dbe1b744cd8c749a2b15bc2a18d14954b2a944794d1d852e2e52512ca25150d369e6d388f09b1b36342b74d718f7230c26ebcdd71ae128ae5158d1c9bcf12fc2658de69be70a5c6878b949723159c0c381371721345664c8d149be328f455383191a4537be14a8a911a3d2f9e4f78be69b17343c6c54ded95fa30aa527cd01149d37ae2b38197028627b2619cc2f15f630ca6f4c4cb195e379a6c4c56b088e362268cc44b1a3134ce2b78543083e13846994de78bda12ea5f0c495092e2f826c4c56b084236226f2c5650a860c6c1fc836517d934f669e8d909b2b218c6ca4da1856e36826c0c563031603dc6c04de3907a372a6ebcdd70f7126264c4822c995b15ac2668cac938b0fe44e24993932608a26f0ca8f16b52efe1298bbe9bbf11342258b269ac710342568d629bbb0bcc1cf4c27812e309a6edc5450a82297e2b882151ad130961908a51184a297a6ecca490741375e5b7879c9bab143c5a1c4d51ac1374e6e98a8695cf23c44798ae704ea09cc5a14d5f8a1e357a4cdca1f17f12e5e5cb8560989734045784bf58ae208545fa8c4b028e266a653cca70ac931f663e88ea9b4309340e78da09ba736e46194ae182862b8256bc8390ad215ac4258b711b3937466e8856a9aa7216c42e8d5315ad374651e841d17b9373e50b8a4e99d7159c58e8a469a1336546848cea9b9b159c0488a469b97213c6e24dc999fe2bec3dc49c586be27125c4c563006e2e224f4c9e90ae126ae3e78a8a9307159c681813716d12d365a68bfc940b03a450249899312260c4d54d6b8ed63642584c1231611296652c8d6a977f086c5df4dc796d61d8a65ec30b197937164308d949b8701745474dc194e22bf26dfc13b027a28226deca1b03e62d7a65ec3c519792aa62b3808515512efe03382269b4f369c4794b87970e2efa6ddcafd0f2136e657e8c2c9a7f0934127856b1a72158250ec8991136326c50e4d25986a349469f4db7907e213a50ec4b314392cce51e8b329b6b21846ca887c9b670bbc1cd4d1b93aa346a533cc37143e299a50dc7610ec62eac50d8a2699ff1e4467f4c178ac6061c60b4d8596d60e8267fc79b19fe1e946c24db18f9634726d7cafd0f221e925d1c06b174529765838a5c97a707145e94dad85460a3c5944dab9a1e32326d4c29701d209f4687826c9a37326468d4da784e609d45064da58ae2343c53a4da387e632a2643c4e1190d368610a8241012208f25cbc06b172d367e29b85330af9367661a8d3e99e310246784d9b862a34562b785431a2a34ca505c3c3078a282a6ccc56904822eca6a6cd4d0ac92e2e20a8b8a98af08541208c569b2f2b746cb4b7f9702283c1778b7e98db0fbc1fd8c6c9b2f304459b4a318e9e28c265dc447099a12ea5d2c38106be2e926c6c4211b1928c65188cba945f0bdc5174cbb95fa32ec5f24a199132226c64d8a1916212c662058b18944f0ecc1dd8a0e986f1ec465a87b294ef0d745764d739436283a552c5010a0615f2550caa115492b5e2378a0e96f72dec56b4be597ca35cc53b4ccb97ca35cc6654d3f9a7e30da515cd7317ca28aa607cd3f181d2b7669f8adc985f35cc5f28c2e9697)) (q (ReplayFast.packedGroup 6 0x371a58dcb1b1aa615a45b8856a946b28d45968d0a9ad729fc62c873c9c4709047114a158e9e285264fcc9f1b7135f66fc8d931afa213a603c56903e6301a53fca7f1ad636446a08a709c4700cc5ce49999bda35746d88c5f95f62e7a55ecd6b198229f25f5c04307312d662508dfd16b12df65be8ca4986b29c46dc4bcd882212fc5e64b9f8f3636e24dbc5270842118a4dcc561137226dc5cf4da98aca1e7457d87a5196929f653e8d6b1b2235046fd4a159a121d5c6c88c590e7a37ea539ca73142930ae6158da916a6385c61a4c09985636a45a98ce31869364e4338d92950f219c5434d8f90ce363a696cd2d1811299e69688549a5734ac6044a8b8f762a2a6d8c7bb1b61290e52187929a5f290c3ca4a69948629a2621cc430f2536a662187949857310c5344ccb999630aa616cccb185930a6665879094ff29fc6144c7f94fe31fa53eca7d1851346e68d856e9897312c2b34a2b92d228aa642cab119092d0e28e8b4297a707345e94bc584c22f125dccbb90ac12ec60e88bb095bf09e456f4b03854e2c0a4b2c9651b5133c621e8cf09c2b0acc70a4d058ad6148c6824a1596a6285268bcd170f8e34bc3ca8a331356372470b4c35935628ca50aca15146529862b2879d15f62982684ca7d18fd2f765ee85511a11385e2b2879b16de372a603c1bb16b534266848a8118861f1c6038d2f14fe385a684c5511a1134be534879516a5342653f8c7f188629a439d818b0e7a1f1c6038d0916a61e5462c812b0aa6333a684c79b0aca29a45308b5316de1e1c3c9497b92f62822560c567030e2b0266dc12f19b533de2b481bd19ed36fe4b489611b7e33ba58bc97512da062458b805d02562dd24f8c9f11a123712683cd071a5e15c26cacdc51b2a35f461a4d5592e235545334c498ada090c6244ac78ade147c5634d3b9a762faa63cc56106620c5c63c4da992d206dc6d44b3589aa2cd268bcc4314fe31fa4cec99d0bb2345a5c1c3e702c2159260cc8990952226a5c3cafd0add316e1fc82f918b615ba661ccc30acd32b652881c319c3338465649f78ad6111c4fb4c598e9e2e145564a15992226aa605c54b0ae1312e0c38c4a946328c46164ad395a61e6a5bbc207141229ac5bb4c099812302c6be885295db04dc69e4d398a4e34e2538ca7f14e127be06180650181329e6538db0954304dc2b349f78ad632b429189f71a092ab63ab8d6a97ab098c4784ba39746159257ac56d15ea130c5ea4c6f8ada11ec57a49d3937e15841fc8cb70996274a6e5c7a90f792ebe2878bae9a8b0d646a24b658ad621245b28dca97bf15bc26a851f17bd327e6aa8c9e9a9b15941538d4c93af09442bd4e0b9c1615c25d9cb850ac52ebe70f8b0b0ad22ebc5858e1f17652e262b180e917112de60dc8cd0951b2a342b749df93be2de44eb8a0e97872f0c2b64c859a1e282454a8bd3836e2f4a52cccff0a7e35a254dc2ef07522a6a678c4e119e1349e524819b17952ec6047802f176128ee51d8aff1ac135ce13c851f15bd327e64f8d7317552f762a88566998704dc6614a29831a28a256fc27d16162b7c2b14b238a4626725dcc197172d2c0e2b28cff16062fb25e2c1491789296e1d68a5a97ab2f5467a8bb898cb147c5c04a478ace34045234cb1840a32c24e9c31b13a52aa62b38dc90b562aa25cfcbf901a12f961bb8afc95f315c412e82b513d127762b68af513ba2be2647c18f191d28c653f8a309997332c5f285629a3b34742b8499f8ac600c44cf4a79939a272c6598dff0ac1301614b81371809290e521876118862a0439e873b0b5a1d8a51fc563147e041a5d8c965176129be5378a789be737cc2b84ab3956615c266cc25d18a633646bc49e381f6278a701ce030ae12b4656885709a7b15442b34cf188fa33c26bfcd7f0ad92fbe5f7856498e3086c0a5808b18e129161f48a449c2f385c69e4bc7978e15aa4b8c97112da2eaa4b9c97712e62eaa5fac83908a220da520ca4117712a5e54b854f17e92a5e2b78a97173e07542b481db0ad6077c0ee8235047208dc11d844f18ca2c8c17c84cd17ba294420e8d27149229646428c6f0ad6149c17c84cd17ba10746938a49032e2ab467f84b913be2a841ad839b13de14245764aad8ad613344e08aad195e277a52cca59044e28546578c5896472e7c11d823903be077454b8c85046a08dc2b08b2300d62e1c60c8b83013e157a693cd270abd31962b584c918ca2af42b08b0700d6317a5facb9f03be077411c8bf4952f15442b34b9f973e15a40e981d70472152c5fa4acd8a2a0ddc5664b9f8aa2159c5cf8239046e08ec227854b152e314c4d38aeb0ade147c6bc81870ac5269e4d3897d13312e7e5cf855e97d72fac2b64e218a6214d42be4dc195c21592518ca311b8131262b681bd18912fae0da8bea9c3f14442878563006e15a25bbc05916ed2e365c680cb068537063a785630e762e146e04d3183120a6c09b8d309863340c2a58b9495fb135457e4a7994f236c2674c89f19d12bde2b080c315ed361e5be8b30945706d45588bd294c7157c1218a6293c70e1c57ec51f1ac1375e2b38b1d13da052c6274bb199ca2ec2648c78f19c61eac6484c4f8ace062c6274bbd8abe062c5de4bbb94720d945a44c7b8abe31ec5dd4a7994fe31fc3ab8d6b0f2229e46eb8afc93bb27744f18bce954b2a944784cef80ae) (ReplayFast.packedGroup 6 0x2f5a4decdc913792cae564837716562c446368ca89b1f2cdc6c749bd8ade1e6c0428af91c5a15ac2918ac9088e21242b6854706ee2dbc43c87c70ae222a43a78b3506ca34e42a488db0d92342450a8abd1856385c4d589bd1bba314c66c8d6111ce363441c8d03111235146b28b3713a635745508dd91a81377668189e893a7236c5aa89d2981f00cc0fc8c0e9a8b35146ee4af795ee15825c6cb8d176d30a66dd8c2912e632044cd4a7994f2371a518c74f1bf628c453c8c2c94fb29f46408dae988315842668c409aa30fe46a849ff87f232a251dc3770a3e2e02681cd030a9615c2678c51519e2147c51d4ce999d227fa4e3c9c7155215826eecdfd1bba2c4257bcaf717d6306a6f8c3871be137966f285610aca150c1b28315192a348c4f04c39987215442a585530ae227a409b826104be33ac6eb8b1d1a02292410d8a13145a29ea703cbc9189a33fc7034dd1997a353c57f4c398aa6152c2b185710ad210fc66c89e89a8b351461c4b25964a158a567c3ef159d2cee2b283650ad6148c1fc8d39099a2cec6e88317078a2b62702cbc91a352bbe5528a2315dd350650a874f0ac61cec5c28dfb1b5d29f63638a7d1a8215825b1c89911362cac60c8b63096612b428d8e0492df147c6a74b67909238245b34b1b98662f9a4f8c9f11b6a2c6c4b7896d193d35566ae8d55173d2a2e65e8a8b164d29a65218a689b6334bc5344cc1998234ba55ecabd1a5d260e2a589830ae12e7e6f68b9e958b2b145634b9f9a162e7c6d84b1f8ad60e0458f8dd092db2c6c4b68c369517147c5454d4b826e352a709c87913e222345a98e1318fb2d4463e8a529c2721e47094b67909215ac5b38c2f13f6328271ac8490ad636dc71a4ad395a636ba6cac8db15d222246ca8b4b16a227e464b8c1f15b62dcc4468b051b8a2dec6ce89c91829363e60e8b5113f22dcc60a8b7b1ab3154c5824e29841e38a25f3ca2117cd2f4e12f821917a5304e6098d591b1d33a61538a9893a732846398b51192e27e456d89d3111a2dcc6da8b0512da2dec5738c149c27384c4e58ce894170bdc5054cf399e627324f8c84913e1325e46d8b9897770be455d8bbb073d384e43c856d15b6384c674c84919d215aa53dc137160635a25cccb9913a62dcc5828b7b14f6239c64b4b81968217445c04e2794920fd44f64e359b2627ec6ca4dc59b8a27ec71a4a5394a6389a62fcded18bd389e60f8e26939b30545bd49c7938e2732660cc7f198235aa55eca151a122af253dc8f714f5305647a8a7a94cf20fc5334b7391fa2dca6c7cd8f18292b7656e8c14985f30bc6084b679b1e3042609cd8f182530a66148b669b7736ec5b34d959b2a2a1a71acd9510fd37166e2887e948329042af4dd9871637625b4cb690acd38c67188566930b0fcc4c24d4987063522719cb3d137929ce4d58a7313792da66138d0116d12c662b68539163138c60c38d0113052cb65478b2c96fb0e9c1d58b7c9c1f383c6d98a0e987337f45b183ef07412d2e4448ae918e5351627f8d44939b27341e38b4a9a4b15bc28f8b60951b2a342b74aa39606297a64ac565062a0f845f74b4b86ca0fe45a54b839706325253bc56f09f629da4dfcbe919952e465c885669b670eec6d94beb94922faa545ca3d1a9d30d63a78c349bb30e3c6ec89ec94af2c446fe8a5699171e1c6b5878f0e9e158c39e8a711915317e65a8c5f151530d62b1873b170a30d24f8c9f110f92b26291837713392bce2b7856515e62b244df8aa29593159469c8af3147927662b589d90ac12a8e2b7841d0ade2a8c2b78527159133a656d8ce91936349461c499986ca149c17c83f9157d322e3cd87a50aca357464589989ad731fc6b54b659a5e338a716ce2d0a9615c24f8c9f116c938ae6c08c849c4f23f47134a29852228a2717c0a1175138b62a58d031c5a15442b38e2f011e38aa717c55119a938ae71585669c5b154409b85669c5733540458da497cb14445f24de788f6379a660ccc114fd29ee47e8a7a9c530a5412f8c3099cb339455b4cc199822ab2713cb7311ea2c1453d8b7a93a7239c60f4b9991ba2e624dec8490ad630344fd8d2a97332e644764b539126228a60ac891182929a65348b5296e7246c5b94b7b92362dea5acc49d16b1383e70785649c47388c2b44ac9959215ba4ddc9bb137a274a712c5510acd332e6148cca978b03dc5e24bb192c22ec25aacb551c4930a653f8c28939325b44e44d2995ba304a596c27d16592d962b4883716c929865348a60969731a45a549c993922b9a64fcc9f1aed2d9641e8b64951b147c5464dfd965630646fe8d289c4b21242b58e091c4935063d28c291a8236ea4f8c83f109e27c258dc97712ea28d24e4c9c713922c6a4b7c9cd139e2c6a4b6c96d12de28d25e7c56d153a2f3a712cdf913f635f25e6cbcd0ad1383e1f08e0e9a8325cc4cd4d919ab636925e7c30b08fe2f3a5f3cd9510f92af63ab8abc93d727ac5f34da99b522dbc65a4a2b840e25ac12f8a2a9b5336ec6d44d939b8a2a1a5aace0916a935f641e8d7c9bdb36ec6f64b7984be2de26beca671af92a261308a889ba715943ce8afb1ba52d566fc8b551b2533f657d8cfc9a172bec6ae4b2585d62c925cbc561049e2e5a596c1bd03d92fae5838bea9aa708a42e0822a9b470dcc6d14a21907e2882564c541159130b66168db917d2)))) (q (q (ReplayFast.packedGroup 6 0x8645e24ccd831615c45ff8565028615846818ccc98ff15c45ff87c7187231fc6b58a3d18fe340c54d4d6b8d6e1cf43ce8e2d0e9e35ac5388ca7178e29f251cc571054e050c6b4821914712a6e5ff8c39031215c42b282a7028635a410c821b0f8e38b467386c71a822a6c5e28b1c94732c7454d4c7f83122ffc2b88565028631fc045808f1a0636925e2c377006e09f468080e1178a15bc08d8a390a3e0eb45804c7f8f8e38b46b58bff18fe30243a78cc119c626ac69685710aca0a9c44488db10f215b457c8c391152342c2b5884b16e22f4c5aa8add166e340c2f68a9b0ac6326c41c8cd91571326e6508db51935342e7168af917fe28f435b8d0b0d8e1f1c6b58c7f18121d3c6608ce3135634b42b88565054e222446d81430f3a21e42b688a9088e148c17c8d030a8e15245c98c611ad2292455d8d0704322cbc6fe8a9b1aca158c39d8b37170a328c1d58d1918e62d445cc8571054e35a410d8a111b492e665cc830b0662310465d8ca5097a2a7c6cf84ab14062cc44fa8d6e9733111c46d88a917322b6c446856f05f2148c3a78b3315fe321c5c588391bfe2c6a68cc5711afa20e466c8ab89a1715c42b281431a0633326a0c79d0aca35046854a3d83122ffc2b88565028615846818ccc97ff2ffc2b68a3d1a3232f42b88ac90ac627144dd8b27142e30e46868d81163934362b68a3d159234642b8856317fe27140c58c39006e32f44dd8b270a7234324e2ce2d0ada062c61c803708f6271465e8085184e2e9450b8a6b149a02cc68189ec949b15b45268bb7187e2c625d2c31b09960fe45d28de9195e32dc5938c3f13a22e3268ccd190add34362b6847b08963434205849515e9346657c8bff147a0d942a18561010a2b242b18571031615b468c8df115fa147c23d8539187200dc5f08bdf09d62bd251ecd030ade15c45648a3d15da2dbc3e38d5d1c5a1d3c6e786c7142a1cf46fd8c3917fe15b46c885631516285c35b8a7d0f36312c6c08b1c9897312c2b84b9f973e29e46654a3d947a15ba625cc4b1643086c5904a3d947a2be42a485471c5a1d3c564873d1b9e1b1c6fd8abd142a30e4601856b16e2212c5ff856d1b220fe444488790f8e22a428f8b131baa2f2c41c8a570d6e2f746508c29181a36d44d58d65111a2d545a98adb11ce31f251ec56f1c5a2b246c88bff0ada32f451e8c390ac600dc1c3818b175a2e941c28a4b1bbe343450b85e107f20d944e18db318d22bac6c08b1c95d717846308aeb1af62fcc6268e0f09da289c5e04dcf980615ac2b68d9117fe2b242b185710ade38b465e80851872309c6e78ddf07f22a2c6358a170902343419d8a4f14a22c0c5df4dcf870e373c51e4c039c5a15b45ff8d910ade300c5454d918ac22b2461c8d031b21271618d84cb07f215ac6708523138a0be4572841b1bd232bc61f8b8c97ff340c2b68bff197a38b41fc8ac90ac630e413e8d81006e062c2b8856f0a3e0d9458f8bd3163a2a6c5c48137182e0a5c6d280e9070e2a547038c711b0a2e9a54dc57102860a9c523821b1ad12c7e2b58d39099a2c7a5ffcac90ac230e42b88bc78ac6062c5c48d5b12ca34026c8c56304fa15c409b8c171b21326e473856f11b622a44468b5316a2326c64b4ac995f22b245f2856e959338b4564856d0ac234cc6818c390ae22f1c5e98bff054e050c7168ac90d8e28542b08b850ada2be43e3874f1ad2341c10d8a9b157a36ec6fd8da516fa1cea54dc9ab153615bc65e8377170a1d3c28f8365155628ec6e88d9b160234846b08b8b071e37fc39d8a6e9537236c716874f15921b1c50a8db10ac22be43e38a331a5a22242b68cbd07f2151c1bb8879115215bc28f8aab1332152454d8d211096295c6cb8d169b1f22a46948a851b1d34ce2b78d331b3529be35b8a6e96fb023c5234bff9c5a2b242b6856115f215bc6a7ccbd07f2151c1bb851f06ca2aac6e88d4f0a922a6c6cd8b011a422ffc5258b8b16fa2dfc634830d17920c4c5ec853d1955303e0628c0e9b37147c1bb8cbd1a9e3442564cd031592348e2b785431c5a0d9404283770ae204dc5578a751492348c6298c651b352b265b787c7159235745e3856d1a06349c6e4879a9a4f15bc61c857117a62be47168b850e9e349c6d78d5b16d21cec5384d2786ca147c1bb8b850e9e285455686c915023744580873b071e3582564cd031b92340c61c8571178e2be4716856f17ca2f4c46d851f11ce2b244258889010a2dc41bb88790ada1f1c454874f13d22abc6ad8b6918a62924693873b1ac233ec5888a810a2a316461588391a5e303470b8d651356274a64dc9f915b6307c44c889b19362dcc2598cf31ab1274e59b89d29a2f0ddc2b7851f06ca2b3c5f288e70ada151c43c88a907f215246e88bcb16c635e441c89d29593340c5644a4f810a309c5274ac995f238b45648bc704a6021461c837716de1f1c2b8856f11ce0d9469c86c917a6285468b8ba915ce37243cd8d451aba2a846a08d5b148d35163a783771a721b2455e856d06ca148c2a385491a8a111c59a88db111221e42b888a91c2e26ac6968d65166e30745b98b0516f630544fc8b5118e635f441c8cd913d12ea601981f9007a03145d48ae314b52f1e71683770ada15ac2238523178e340c4de4bc78ac20fe44e28ce113ee133417c89ff178e277c4e089e513ce32bc24089f3096a) (q (ReplayFast.packedGroup 6 0x2854648874f0ac61cec5c28dfb18bd26fe39e89bf0ac536fe14b8dbe96c72d8c50e852513a92a1666985510acd34a66948a85166e2d4460e89f916e630545bd8b059a062c12669cd030aa2334c09b8dea99a7334c2b68a390aca276c63f80911912062c5c98a491c5a3184605856f0a3e376c635836517da0e846e689cb139e317464c89eb078a37442708457184a2f426e6cc7f012232240c58b93149228e42b28deb042a15bc6e68ddb06ca2fb45168a129b9b31fc51c85651c5a302c6f58da10ad202446308c8903162e4c52489db19a615bc6ed836517da28b42b6854b179612fc6e680f9049a291c68781c519a22fdc6a98c3d054232e450784b71ac5334e51c856518fe0244644818b172629246e680f919a638b46308deb18162de42b78b770a3e37bc6ed83651c0a158251ccc7f01223224669854b1471276e7168c7f012232246f58c6103162e4c52489db130a15b42b28c0b1b4215a410a847b097e15bc28f854b1bca29645e583650742346c5518d1f0932126c15089eb13b926162b28985078e2b1a4edcc7f01223224669854b147126162b2898513b615bc629851f1bca34526f5c54b0ae1302e2a88c0b18fe37ac1c38b4e9bd7302c63f8215181604dc7168deb0aca15ac63f854b191226147088c530aca148c52f856f19fe31dc6358b61083a282a6f5cc0b1c5a15ac2918c8918fe02446f581430ac231847138447099a12e44ec4c0b8a9615c2644cc7f0ac63224605843f042a33642a58e109913152c2b8856918fe36846448c651c5a158c2b58da306ee27fc63f80910a9615c42b085230ad233ec0a4814b19ae315a632c5651c5a158c644837718fe15bc28f8a3b18ca2d045248b07172d32266448c7f0ac6302c6d08569087e152c66c89e89817152c2b84c89991204dc6054c898ac615bc6448bef1c5a158c2b7856b18fe111c64489990ac20ddc291899d181638542b48b3f18fe15ac71685630a460ddc69f80911962152c13b8e0a967f15b425f825d167e29d42b684830a9a271a5f7c56b17de38b463f8447042a152c6b48ddb151a314c53a4a8d86ca0ddc291899d0a1631dc54684b7097210745078b8f1a220bdc517838d073d2fbe2a58570991315940958c7f0aca322410a82a70a9635a2644c54b0ae138467088570938f15b42968541078e0f844e38c8917dd31fe2a5855118fd28a6124827b055e28a263fcc7f187215942b882a7040e050c6818d68987330e47168af916ba15c463f8a891786158c67c8b150ade31e4047808b1c5526fe6ae89bf173d31e61fc856b18f22c7a58acbc30ac630e458a8c7e973f2e7c6ae4cf9806e062c121808519f22a4c6278aa7036a0e1c62d856b175e2e1a5aecc3918fe2f0c2b18b5d0ac133ee1bb8cfb0312351a5e1caf915122f942b74a8995122f0c61c4a899c5a2a242b18b6f1a662dbc68185611512348c2b14b6f9512158c63f8571052a2be4716856f16de353c6818ae096df38b457c8a890ac60ddc63f856f06ca147c567874f0a8e2dbc3e38c391152340c2a485ed16ce158c1bb856f0a3e0d942b0808504a62bdc5b8873b15022e145568db11a5e1b246fd8dbb135628cc2b8820715a63574696829515c21e6c65988e715d2222446d86b7144a299c6178b371442364c5a58b5113f2307c5b98d5916f6305447888f31672369c55282710066031401e8a2318f6067452a4a218e7637ec5408563170a2ab42b8820715a63574510883919b2382a5b3c7c71c5a1d3c544873b0ac61b245b78c7f15f2340c2f6856119661adc46d88a911122ba45408b85155a36c46978dfb1b7626ac5198571040e2b4c6ae8d2d16ce2cdc4248e090ad60a54570879b11ce15bc5128db71b2a20e466c8c62951315c461c827d18fe0a540de8a891c5a15bc5a28d030a8e15242f68a39178e28ac59d4bc78ae230e45a28bc70ac128ae5158b1d04fa00dc0c5824314c62a4c7158ab11a02267c5964b4598fe15bc2b88c3904fa0a540de8a8915f238b46818a391a9e15840428137168a25945234c7f95f231fc5ff856317ca15ba5ffce2d0ae2062c5ff85651a06339c2b08c39178a360451c4c7f8ae22ffc2b28c3918fe158c6c0818b04fa25945c48c171a02015c6ba4c7f98fe33346818a9a999b31fc5ff87c71c5a1b246668d4098ff15c45ff8565054e38b45c28c7f02861e7443c8af90f8e30e43a78d6b0e762a045388c591b5e34bc6718c091b5234b46a68d030bda35a4112822104462d542b78e2d17fe159463f856d1a9a340c2b885490bda0a9c0a18d6917d2148c1bb82f91946089410d84cb0a8e30e45c089b7177607ec1d48b5919d228444b18da49423086c265856d08f62a545588a1119ba30fc664833115fe2b7c5ad8c3d198e31ba5aac84b16aa2e8c2b7856d0e760ddc5c28b6d10f215c43a7851f170230cc62a856d0a2a33646788b2515322f3a619c8db115234a459b856b16e2212c41c8ca11b6a2a146198b5115ae30ec64b4ba38ad6086c2b282a7028602140cb8ba3156e2a54558803f13de2c3a55bcab7132e2d22674c56d08f612fc66c8ce897d336242b74c338d6e236c3638c330dbe1b745f480cf1b4e239c6c74d4d8ae22ffc2b282a718fe050c2b080851a9a340c6b48ac30436088410c899712f62ee26b5cbff0aca30e47168ccd1a062f160c58571054e050c6b48a390436) (ReplayFast.packedGroup 6 0x280650085629643022c5904a85950a157a641c569052e334c6418b1719b63782641c18904d209ac0db8c8318ea282260ccc1916552e162a88b850ac6157c6698d030a9615c409b8cef1c4213542b74cef852e33bc56081370abe334c5c2856301d2062414b898d175633bc3b08c81021e26fc0d98d8a95832b040478da49c43152c2b882971c42152c2b88137170a158c3b18761076e0ef467685690abe062466985490a8e379c2b6841101d205344c68cf51b0e2daa710c7630ec20edc1de8ced0ad2143c21f85491bce15b425f8e21179a281c2b78ced0ad210fc2a58571181a04dc5c285630abe062468189e315822fec6834de78a9615c409b8b850ac6157c6698c8e99db157c6768de70a9615440c48d0315e2022c0478da499db379c6408ced0abe06246698d0312e625c43b0854b0ae215445c28563193a2a0c07b810d070e2a546498dad155e32042a5855f1a06022c6d24aaf955e2ecc02b8d5b18e230040aa85611756159450f8cad148a37d45fe8177136626d44d88c21131229745d08d390add2ece6768c811766152c2b88b850ac603dc1c38761021e04342f6855f12e6282457c8993198631442b781c51abe2fc464e87610ec604a4541855f0312334c4ba805d1a96286c0aa82a113ae33fc4c34bf197562a3c5f84de7826e2b2a5d9c0fb1765320607c8bb299db157c6768b851b0133b66768c810abe334c2a58571170a36fc57c4ced970a158a57ccab118f2264a640c55f031232045c28b8899031d84640810f170a158a640cc810abe2be40428561099633b42a58571181a04dc2f6818919a625cc3b08037021a34c42b6847b1bce33244d4805d02aa26445de4c81970a158a57ccaf90a9615c409b85510a92157c0c48cd31a061d8c3b08af1170a324c64083bd076e158c01b810d021e34c42b68a9d08f635fc2a585710abe334c5c28dbf0ac535fe4c98cc31afe0a8471085e7029a12f470e4d7f8ada2e142b18d7f15ea30f42078dbc9597152c2b84bfd97fa05bc56581a6940336fc4c94cff99fe0a9c5008d671a49275e149828f13ad2fc60d88b5a9327158c4b2899293af092c4eb4d519a06354468e496995f215442b34af98a962be24b0c96112d22fc2683cd030116023c25d8d070be215c409b8df297f733b41f68af098f3152c57c8cc38ade157c661856d00be0a6c2a58d030aa204dc2b5851d18f2330c2b6854b1a0615442af813703122fec0428d0498f32f942b18c791a9238c46ea820f1a7615a263cc56118f23702682c56b0ac213345fd8ced09aa111c5f28d0513ee0be42b18b91199e2b44524856519fe29dc4ef4cc38abe334c3c38cc30e7a2a046218a7f192215443e38a73169e340c4d08dc90d8e158435b8c8b10922bec2b78c790f3a158c5188d771b6e26ac7048e351826152c1538e03026e3834630808f1b493836606856b088e38344448d050a3a2c4c4548b431baa2fd42b488e71c2526865a7856f1a0615442af8137031215944d085611306330c2b180f9026e340c2a58da4934315ac63c8d491a712d3e2a8855f0a96340c09b818917f6023c6d24cc397ca15ba4f8c849194235b44b689f11a5125b66be8df912da35c2606c551042a157c6698c0d1986024409b82b718c22abc5248b4f0ac226842b482971c2228146468d1f180a26fc0ab8a170aca15bc4b78ac49a3f158c68f856f0a3e10fc5664a058abe0a5c68f8137169e097c2b789bf0a3e158c21f8acc9c23157c14b8137056e2d3c708825f137e158c21f8cd8937f334c6778d0099171d3c39e8dfb142a1e1c6458afb137d26862af8cd3026e06244d08a05056e157c66b89a119a62d3c68f81370ac6265465f854b1c2237cc629826504ce15bc4bc8d990a3e10fc6bc49958abe268466981370312015c5ba4cd79342157c66981370312335c2af8cd3169e265465f4cd799ae015c5ba49a18abe334c68f81370312024460682b7052e268402b8dab148e097c6184dab856e157c048824119a630340c481371a3e268402b8dab052e158c69f8033176e2604711843f19b2152c5ca4d3f8abe334c15b8091048230340c481371a3e268402b8dab047a0a5c6618c611a7e157c1208091056e287c4bb856319a630340c481371a3e268402b82971316330c2b08b830ac6157c0488137056e330c6308aaf14922c8c6d0856a97072e0c51d856e9a7f263c2b2856f0a3e34fa6d5c55f012204dc15b8cc3155e2d3c6068561039e25f42b58dab1be6055c5794b83955e08f44da89a519862d3c5c18c23052e055c2a58b2898472ff40d481a318462d1c0b789af137236ac4bc8bb493430a5c4c58aaf134a09046618c6114922d3c2b0814d134225fc5ed8a411bee337c0758995141a158c51f8a1f021604246118a651b060e941d48bf913722e0c068816f135a2a5c11e4d839b062e6c5ab856b1616073c6034d1f856e09742a589e89beb015c6fa8155051e05bc5c1c16117061592606cc0d0abd347652483eb155d303610a8137056e303412e854b1a393036606856f19a60a5c10a813701360adc68f8551169e330c5578a4918c2147c5638d5b026e0adc1208215052e30c412f8261134e311a563c569087e35e42b18cef01f237cc2958ac6981b0adc2a88dc897bb15a441c8b7117ba30324c9c1890ac634045c44987930e264a6abc1331aad34263c38d091886))) (q (q (ReplayFast.packedGroup 5 0x2b3c46d88e7166a15ac5e982970f0e1d3c52188a9026e2dc44258c8f03e638640fc82b1054a30dc4c789e91c061e6c629826110f2372c6b08b1d0a2a144c4b28d4310722f745b1873b17962a045738c5918ce32d46b68df91a5236d46508d5d0aa21f1a59acb351a0636fa59ac5510acd36fe09b8dbf06ee111c59a83650a3e157c69c8dbf088e336453a4d398ad229d4130825f0aa22c7466a89651a7232442b04dbf8ac6340c2a88567026e2a142af8dbf197d324666987870e9e290c69c86c9142a32446068549088e157c04288e7115204dc1b28a690a3e236c0c48b85191e158c39d8d09159e37ec59e8ded198a15a441c8a291a56356c5248c531a1e340c6b085511ae6151c6a889831b922e4c60c87c70742269c3cd8193033a35541d68cf71b722bbc43c8d7d13e2363c6078c071c362f9a524c1371a0629d2662c4470aa6336453a496599a60a5c09b818912ca28044df8cc5075a0e8452483f3154d28de2af8a3718f2157c5f2851f1baa15a457e8b0b188a158c51b8a851c3e36fc5584e1f97ca157c28f8dd50ad22bf45858c45146e158c70f8d390ac2356c4fe8c849c3f147c6ea855f15fa387c5858be5146e0d945428a090a3e37542b48a3717a6147c5368b0715fa157c5f28dd50ad22c2c6228563146e2a146df8d0098f315ac63c8d391c0128262b48c450ac604dc0c485611ab6094c04289fd14122bdc0e28ab501ca2c245d383a1073e04844d18a491a862c1c58682b115aa295255ac569151e2ad45af803d036228325f1cbe31c4a157c6df8d3d1a0632fe53a8da504c2097c07c8d369a7b04dc69e4e1994520a5c70c8cbf1b86344a67ec5650f3a33f2647cacb1a06323c2b1855f0ada15442f6856700be04dc0c48d311aae38a469b8e0b19b209942b48a9112fa33da705c5510ace340c705856c966b147459a4a918ada017c2b381891aae2a446244c8f95962a142af856d0aa2159c09b8c8e92c32c8463c4b0981ca2c226b8cd5d1ae21f145c28db899cb159c66a8195011633924b3c96712c2159a680c0371a01260e2a889829c5338a45654d1d9a0634726abccd31aad382e2a58e0a9c07152c70149e98a9627a2689ccd31a2532fe6698cbe9c4b334c7124b1799a62c5a698ccd31a61378e6f18d28983b30745b98c1516f62c12669ccd30abd2dee2a58b7a93e3152c4f84d298a9634a26c7c54b1b1d2dce2a58b729567152c5594da58a9636925f1c54b0ae129d62a58a7497ef152c5fb4b298a962ca26e9cdb517ce32846e98d391095311662285629a032ac46808be2971315a40c48563171236045008dbf04fa03e45588c829bc3157c1c383771711) (ReplayFast.packedGroup 4 0x32fc55888791ae61cec5ad8d7d1bf62f546e98d8e99cb2b2c59a8565025e340c53a4c0d959630342a8856692c32cd456585650abe25842a8856699cf154459a8acb0aca157c2b381891a06339a66acacb052e340c5658b350aca04bc2af85510ace3354672808f12d6097c5594b3595962cd409b85510acd2cd659a85691a0629d621f82970abe29d4130825f19b2154469b8563137e159a59acb350aa2159a59ac55f166a334c681855112cd334e2af8189026e2cd40458cd3023a340c2a88b92966b2cd42b5855f19a62ec409b8d031b49334e669855117c5334e669855f03120a5c59a856b146e074409b85511a0627a46d282610116015c6ad821b1642259c51f8b9316ea2ca408489a5054a2d3251bccd30abe062459a856b0a3e378451b8a011c322f2c28a8b0b180e2d6c5218033173a334c14b81370abe06241b2851f1a0635444f48d350742099c58383ad1c5e0532521cd0319a61e1c3a78a43186e0a5c2af8189026e263c3cd8dcb1c3237841b2851f181a28dc5008acf11b6239c59a856b17a622a45b8884b191e27a462982611ac22c7428a8b0b0a2625946a1883917ba2d6c5b1873b037a2f54540887918b2319c65a8a71186a35b46b8896d1bc52f2e09b8d6118a6340c53a4e1999a6157c0c48de106ca147c6068a371402)) (q (ReplayFast.packedGroup 3 0x25a45428acb166a15940978afb1a0629d257dcb350aca2bec66a874f19ce1b1c50a8b650f3a1e1c6338cb519ca21242b08c0d191e15ac2a887c719fa38242af8acb052e336c2b38b17146a36244b088db03122c8444482f919c2298471988a911ce04bc28f8569107228046f08ca11702364c6098a1918e62cdc5a889f9183a23cc2778abf1a0634740478da499cb33945658b350aca157c2a8856717122f9446d8569052e336c58b8a8f19aa339c2b0851f031237845c087870d8e28543e38cfd170a17b46818afb0e9e2d943ce8c67196a298459e88391a562dc460688e7025e323c1538bf71642380c50c8c5304c2) (ReplayFast.packedGroup 0 0xade)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008000000000080001000000000000060008000000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008000000000080001000000000000060008000000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008000000000080001000000000000060008000000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 87, 101, 102, 156, 175, 219, 235, 251] 0x800080008000000000080001000000000000060008000000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
