import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x144858))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe05b924c)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be35c4f897)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x110e1a432)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4e89b) (leaf 0x150870))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfadee25c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xc4d82302)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12ce52278)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd613425843) (leaf 0xeb5cf252)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb4561234)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1388c0)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c4b81f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x105e04406)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x123896)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x13a66d280)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 35 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da394668ad)) (.fork (leaf 0x14224446889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x109145) (leaf 0x1288a0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec5b8b3)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13683c)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1005f93f0)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x121812)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13466127c)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12c828)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xbd5732e4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x125643274)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x20238440861)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1338b6)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdb5af24a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1428d4)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xe2dbe37a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17e2dc578a7)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x113e2026a)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14620c11803)) (.fork (leaf 0x1b62744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12f82e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc8589310)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x130e5a27a)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2644b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeedd63aa)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb8569236)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12163b272)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x20230440841)) (.fork (leaf 0x1be27c4b81f) (leaf 0x63e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10960b414)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x124898)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x141852)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023c4768d1)) (.fork (leaf 0x16626c49883) (leaf 0x148860))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe7dc8250)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c728e3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13783e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15687c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1035ff260)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x122894)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13766727e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x5b036)) (.fork (leaf 0x1b22644a889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12d8aa)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xc157b2f4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128e4a276)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17a2b44e88d)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10e615266)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdd5b3364)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x1438d6)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2744680d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12781e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f636c5d89b)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x111e1c436)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762744d88b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfbdf03de)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc6d8623e)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13d8ca)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xed5d3254)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb6565234)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11f637270)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1be2844f81f) (leaf 0x2b9))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x132834)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xd5da4246)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x102a03) (leaf 0x13b66f280)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a228448889) (leaf 0x1478de))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xe6dc6250)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c668cb)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11762744c)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2744d895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1025fd260)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xce595242)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13f8ce)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x4e01c)) (.fork (leaf 0x1722644b889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf4de2258)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbf57723a)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x126e46274)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023c440871)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10d613266)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xdc5b1360)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x15623445883) (leaf 0x14267d284)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 8 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239464869)) (.fork (leaf 0x12223c46889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2ec568ab)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x114e2226a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xff5f725e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xca58d240)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x13365f27c)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf0dda256)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xba56d236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x12363f272)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xde1ac2784b)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10a60d418)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd95ab248)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13ee76282)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 37 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 25 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe95cb252)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xb255d2b8)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11b62f26e)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1422741081d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15787e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x131832)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd1d9c336)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x13866927e)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x72064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f86e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf8dea25a)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc357f23c)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13c848)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17a2d44e895)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10fe18268)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdf5b724c)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x145e84286)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 6 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe0dba24c)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x14227c4e89b)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11161b434)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x2402803004003004)) (.fork (leaf 0x1762744d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11f88e)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12de54278)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12a8a4)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb5563234)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11e635270)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14227c4781f) (leaf 0x2b5))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x106e06262)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd4da2246)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x13ae6e280)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224446889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe65c5250)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x116e2626c)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1308b0)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xcd593242)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x134e6227c)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7)) (.fork (leaf 0x13225c4a889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf3de0258)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11d80a)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x125e44274)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xea1cc32863)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10ce12266)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdbdb035e)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x141e7c284)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c54869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee39c5b8a7)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11462126a)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfedf625e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x120890)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x13e84c)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12b8a6)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb956b236)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12263d272)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xbe15c27847)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x109e0c416)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd85a9248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13de74282)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb214424809) (leaf 0x129822)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb155b2b4)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x103e00260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xd159b244)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x6704e)) (.fork (leaf 0x1b22844c889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf7de825a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x11e88c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x129e4c276)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3345688d)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x134838)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12689c)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145683286)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e2444788b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xe25bd24e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da394568a5)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1358ba)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc758730c)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12fe5827a)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee5d5254)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11b806)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x139842)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be27c4b88f) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x108e0a264)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xd65a5348)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13be70280)) (leaf 0x1141df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x114a27)) (.fork (leaf 0x340580a012223846010) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe75c7250)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a8d3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11862926c)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2844e895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x102dfe260)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xcf597242)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x10a175) (leaf 0x136e6627e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x5602c)) (.fork (leaf 0x1422644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf5de4258)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc05792f0)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13b8c6)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023f44087d)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10de14266)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdcdb2362)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x142e7e284)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe45c1380)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1722dc5a8b3)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11562326a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d81b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xffdf825e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xcb58f240)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x133e6027c)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf1ddc256)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xbc5712e0)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13a8c4)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xee1cc2b853)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10ae0e41a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12581a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13f6774ec)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea5cd252)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb355f2bc)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11c63126e)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xda19416825)) (.fork (leaf 0x14227c4d897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x105603262)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd2d9e33a)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x140850)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x7506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12e82c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc3d802fe)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12be50278)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3545a895)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x110619430)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xdfdb824c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x146685286)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 35 3 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe05b9370)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c5b897)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11161b268)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d81b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfb5ef25c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11f80e)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12d653278)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744c895) (leaf 0x14a864))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12a824)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb4d62234)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11de34270)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1be2844f88f) (leaf 0x2b3))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x106605262)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd45a1246)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x13a66d4d8)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 35 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3946686d)) (.fork (leaf 0x16224446889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe5dc4250)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da394668c5)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1368bc)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x130830)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x121892)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1346614c0)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x85)) (.fork (leaf 0x16e27c4b817) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12c8a8)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbdd742e6)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x125643484)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xda1ac32863)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10c611266)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdbdb024a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14167b284)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c64869)) (.fork (leaf 0x15e27c4780f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe35bf24e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de39c578a7)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x113e2043e)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfe5f525e)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x120810)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13165b27a)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12b826)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb8d6a236)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x121e3c272)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xba15426845)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x109e0c264)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd7da8248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1418d2)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a62cc49883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe7dc838e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb0d5a2b2)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1378be)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1035ff3fc)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xd0d9a244)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x5d03a)) (.fork (leaf 0x1722844c889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf75e725a)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12964b276)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3344e88d)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10e615428)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12681c)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x144e82286)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 42 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12789e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17a2d4568a5)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13583a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62744d88b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfc5f13e0)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc758723e)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12f65727a)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2744a815) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xeddd4254)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb6d66234)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11fe38270)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2bb))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1328b4)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xd5da4346)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f4dc)) (leaf 0x3bc3f8700df1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 6 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de39c5786f)) (.fork (leaf 0x1a22c448889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe6dc638a)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2844e895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1025fd3f8)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xced96242)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13666527e)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x4f01e)) (.fork (leaf 0x1b22644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf55e3258)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13b846)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023e440879)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10d613424)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xdcdb224a)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14267d4f8)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239454869)) (.fork (leaf 0x14224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe45c124e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2ec578ab)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x114e22442)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xff5f73ec)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xcad8e240)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x13365f4bc)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf15db256)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbbd702de)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x101163) (leaf 0x13a844)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xb215c2a853)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10ae0e264)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd9dac248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13f677282)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 22 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe9dcc252)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xb2d5e2ba)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11be3026e)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1318b2)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd259d338)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1386694d0)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x73066)) (.fork (leaf 0x13e2744d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf95eb25a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc357f2fc)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13c8c8)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba3544e895)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x110619268)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdf5b736c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x145e84506)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15a2744680d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe0dba372)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be36c4f89b)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x111e1c268)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfbdf025c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc658523e)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13d84a)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xecdd2254)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb5d64234)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11ee36270)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2844f81f) (leaf 0x2b7))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x107607262)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd55a3246)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13ae6e4da)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e23bc738af)) (.fork (leaf 0x16228448889) (leaf 0x14785e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe65c5388)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11762726c)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2744d895) (leaf 0x15587a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x101dfc260)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xcdd94242)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x134e624c2)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x87)) (.fork (leaf 0x1422644b889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf45e1258)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11d88a)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x126645274)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xde1ac33863)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10ce12422)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdc5b124a)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x13623445883) (leaf 0x141e7c4f6)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 8 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x11318f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe3dc024e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1622bc568ab)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x114621440)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d88b) (leaf 0x153876))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfedf63ea)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc9d8c240)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x132e5e27c)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb9d6c236)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x122e3e272)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xde19c27847)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10a60d264)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd8daa248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13e675282)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 37 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13a2644a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1298a2)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xb1d5c2b6)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x11ae2e26e)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x103e003fe)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xd1d9c244)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x137e684ce)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x6a054)) (.fork (leaf 0x1b22e44c889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf85e925a)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc2d7e23c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12a64d276)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2bc4f88f)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1348b8)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdedb624c)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x145683504)) (leaf 0x1ee3bc738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 42 5 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe2dbe24e)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3945a8a5)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11361f26a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d81b) (leaf 0x152874))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfcdf23e2)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xc7d8830e)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13065927a)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e2644b893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xee5d53a8)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb7d68236)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1398c2)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2bf))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10960b264)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x124818)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13be704de)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 7 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023c4778d1)) (.fork (leaf 0x12e25449883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe75c738c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6b8d3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x118e2a26c)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x185703604))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x102dfe3fa)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x122814)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x136e664ca)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x5a034)) (.fork (leaf 0x1722644a889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12d82a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x128649276)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023fc4087f)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10de14426)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdd5b324a)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x142e7e4fa)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a224447889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x115623444)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x154878))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xffdf83ee)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xcbd9031e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x133e604be)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf25dd256)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbcd722e2)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x124e42274)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b23542c855)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x133836)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12589a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x15226444809) (leaf 0x142854)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xeadce252)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11a804)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x138840)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4b88f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x105e04262)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x123816)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1408d0)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x79072)) (.fork (leaf 0x17627c4e89b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12e8ac)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc4581300)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12c651278)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2dc4f897)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x110e1a268)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xdfdb836e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x146685508)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 35 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 13 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a1e71a8b569d0b38d45aa4e839c6a2d4a740ce3516a1381e7038a6c9cff381c5354e7d9c0e29a273dce0714cd39e67038a649c07380c52f4e779c06297273ace0314b539ce7018a589ce3380c52b4e099c122902737ce09147d39b67048a3c9cd7382451d4e699c1228e2733ce291461399670889d89cc738444eb4e619c22275272fce1113a5397670e89b69c2f385c4d34e5b9c2e269270cce191331383670c89969c4726247118e0d12f5396671189769caf219c20a4e5590c2087a729c861026d3946432809c9c9f21ac04b8e4d8662044a725c2971bbd39261c4839110f6391e29485ae9c8b21d41c4822704cd390e27884f31115390643c86b310161f9271fc6b310161b6271ecde908821c8421a4e3b822e21aa71ccb6b16da38de11488749c6b2d346f68b4e9c67290c2908a449c63188431186250c4e37943898715111533f6435811319fa0462717c07b00e938b64d789b11c57112c4374d5b88c6026c4384e09946a37ac51b4e0394a62954702c5350a6e21c40a0887a9c27290c45f8a449c1f29bc5388e0b82ba15544364e0794c237cc5314e15891e033c4394e279442287c4f988b913e9388650480fd141538a67148a1b1412282c70d8e291c3e384450d8e21139227644f58e291c22387450d8e21143a280450189f313ea279c4eb8e27138d386e4ee88b713bd38865058a09137e22ac4e04e299c52388470889db1c3e273470d89bd1c2e26b470a8e071c16383c7098e051c06333c666893c9c07380c4a54e059c0a2562709ce1312c5383e70789709c17382c4c04e079c0e264270ace15133d38867088e1f1c3a385c70c89ef13e227744ef89d91392272c4df89c11372269c4cc8e211c1a38244bc897b12ea25a46ad89669c4326244c1898502063882714ce111c3e38745028a0713e627d471289eb13b2272c713c9b7135e22944d84e2593ea27cc4ee88b313bd388e71189651bce259a711ce0912d13886265886a9c23273c6f889d09c3f387470d89ba9c3b387470f8e111c1a38244c5898d130a25e44bd897512d235644b34e1f9c32266a70ece171351386e70d8e191c2a267270dce17135538664c98def1329385e4d08de9134538567038e11131d381e7058e0712fd382e7078e0b12dd383e7098e0f12c1384e7098e15199a332c49d4e159c062522709ce0512ad38467038e0d12f9381e7058e0712d9382e7078e0b12bd383e7078e111996332449c4e119c06251a707ce0512a938367038e0912d5381e7058e0712b9382e7058e0d1992331c49b4e0d9c062512705ce0512a53826703895b1c12382c6628cc31265382e70189409c1338144a74e079c0e38246638cc51269382670189429c0f2544702c8651299380e430893e9c030024477800a9bff0024476800a9bfb0024475800a9bf70024474800a9bf30024470800a9bef0024468800a9beb001444d80069be7001444c80069be3001444b80069bdf001444a80069bdb000444980029bd7000444880029bd3000444780029bcf000444680029bcb219c43188869bc7219443088849bc3218c43388829bbf218443288809bbb216c0054ddb90b2002a6ecc8510015375e419800a9bab20c40054dd3905e002a6e8c7d10015373e3e7800a9b9b1b5c0034dcb8daa001a6e4c6d3000d371e36880069b8b1b3c0034dc38d9a001a6e0c6cb000d36fe36480069b7b1b1c0034dbb8d8a001a6dcc6a1000536de34f80029b6b1a740014db38d32002a6d8c54b000d36be2a480069b5b151c0034dab8a8a001a6d4c543000d369e2a080069b4b14fc0034da38a7a001a6d0c53b000d367e29c80069b3b14340014d9b8a16000a6ccc5090005365e28380029b2b11dc0034d9388ea001a6c8c473000d363e23880069b1b11bc0034d8b88da001a6c4c46b000d361e23480069b0b119c0034d8388ca001a6c0c433000535fe21880029afb10bc0014d7b8856001a6bcc429000d35de21380069aeb10940034d738846001a6b8c421000d35be20f80069adb10740034d6b8836001a6b4c419000d359e1f980029acb0fc40014d6387de000a6b0c3ed0005357e1f580029abb0fa40014d5b87ce000a6acc3e50005355e00383e30009355600383e10009354e00383df0009354600383dd0009353e00383db0009353600383d90009352e00183d70001352600183d50001351e00183d30001351600183d10001350e00183cf000135061e280089a7f0f0c0044d3d8676002269dc235000934e611980049a6f08c40024d35845e0012699c22d000934c611580049a5f08540004d2d84260002695c211001134a610780089a4f05340024d2582960012691c149000934860a380049a3f05140024d1d8286001268dc1330001346605580049a2f02a40024d15814e0012689c0a50009344605180049a1f02840024d0d80e60002685c0710001342603780009a0f01b40004d0580d60002681c06900093406033800499ff01940024cfd80c6001267dc035000133e6019800099ef00c40004cf5805e0002679c02d000133c6015800099df00a40004ced804e0002675c025000133a60028023000d339e0028021000d3396002801f000d338e002801d000d3386002801b000d337e0028019000d337600080170005336e00080150005336600080130005335e000801100053356000800f0005334e000800d0005) (ReplayFast.packedGroup 6 0x28b451088bb143d385e7dd89ff13fa38947dece6113c53eee7308e6313d139867308fbb1f7a385c70c8fb91c453ef671689b49f773e8c4e24fb99f7221ac4c2841313053ee64c18f4713093ede59f8df716813ed65bc8df516f53ece5c38f6117113ec66138efb18513ebe7d7887918e6208c6384faf98e23d2c6394fad90fe32447c08c8e9cbb32c46ff8cb29c1f32e47008cba9ccb398c4f68e651f46387c4e44e639cc6383c7168e5c9c1f3e8c4e34e2d935e21bc4d88e2d1d7e21a27d5ca6f1f5629bc70788730ab629c27d5c86d14e2058443e4fa9837221c27d3c51f0bf93e9643885330d06186a7d1c9bf1ab627027d0ca1f1442140427d8de49f3f0fe42584f9d8dba1ec41fd87009f3737c46f14f998f62101436d87009f2f0ffc2ba4f958c0621ba7c9ce051ab618440dc4f9188f611f46f04f8f90f21f9449287e69f1b1cac43b4f8b8bf621ba7c4c195111136862d38da10b553e1e0478de29f0b30046018d9b0ee621da725c2931c953e0e0e088709f030e947b888789eff0e7c43f4f7d90d6126c7bdc68709a53de61678d3505a93dde436815b070205e27bac56f10d93dce43a833100b6099a6d3ce0b0ab621ca6cfcd9f1b4e16a27b8c84110dd3dbe43584d71eba3db62718de49ed712dc4344f69817202f46ef4f6786aa0d4c6ef4f6586ea0dfc4444f638e221c5c6f24f6190fa093c43a4f5f90ee1cc449287329ebb21ac26b8d8509a53d6e39688769eb31f8443c4f5789fa13fc4454f55901a2024403880b1bca13dc27c888a9ea731744078c5e9ea31dbc3ba8de49e9f1e74484879e9e9b1dbc3b587751bca170c4454f4b86f621f27a4c8730402053c0ed4f4780c221d27a2c5030a0a222a7a1c43f09613d062e785cd1115340e2f185e11df31b6c6f04ee5992e0f0464c4cef8a6621ea77bc5af11ee16b267fc03b10da00f401c886919fe00fc6f78ceb19da379c77b8cef1e7621fc7718ee51df2340c4374f3f86ae21f2793c86909c23c9c25b4f3d84d621d276bcaa9157d3cee08d886a99df00ec01e8039007e37bc6778ced1bce21b443f8ee310d23b943d88f3b1df63be478a8875066212047948ed710dd3cee435833110e93ce643985510cb93cde1a3887c9e6b1cd443b4f33868e21f2798c8691b2236342574f2f83b221ca796c5150a1d3cae43e88e306e139261c78e489e53360c6c584d89bf732046fd8c829e4f360c6c584de9e4b232c0ec4f1790e607e47734d9b98020b946014ec598ba317c40988151bc93bde01d886d1dee3b8c43f4ef79dee00ec436803910d200f401f8def1bce3b944348d0310dd36666f286b10e693b6e34786931c753c7e143839e9dbb21ac45381169a071ec42218ed69def33b4678803910d200f477b87b1007621b467f8d03007e37bc6778ceb1bce3b7478f8edb10e21a4c43a8ecb04d621ec415887f1dca12c42578ee31ab621ec43885330f623b542438d991bc21b6c762887c9dc73b8c43e4d9990e236646cd861d1e2e3b826adc0991ab621aa791cbdb17d93b6e4398869114e06bc4358edb03b13c866188df918653bfe64d8efe9e3f00e401f803b1da621b278ec86b0402045a78dc61d10e13c6643a838f04d53bde77d8ef69e2f3c347888f129de33bc46524eff9de2328a782c809100e222a77dc33310e93bde01d886d1dee21f4771887e9def3bdc6778ced10fe3c5401f803b007221a477b8d5b021a3bec7828de71bde00f477f8f1710d2362c24084b29e2f3b5c4374f158d1e1a1c34b8ee710e13c4e400887a9e173c2c26c4f119b8e372c37f4ed7887a3b5a787c8690cd611fc2594f0d9b7636f437f4eff895212b477f8f0b91ee136a784c871034e3c1c4374f03843a3c0a783c6230c393c1625384ab09b13c0e35d88789e0336346f24eff895212b426c4ef99df221a277ec47b08693bee77b803b007221a401f886d0f623b64338886e9df31ec47728ed89def22a44354ef58bb6143a777c84d1ddd3bce62e836518bd3bc664f8dfd19413b7676e88689ddb3bb44354eef8a66184a776c4d3120a1352775c86b0d0e11fc2694ed99db221a2774c48709613b9e439819b1d9d3b763d88edd0cd63b0a762c87f10e21c043818dc31dc218746cc8de106823b12772c67110dd3b8e410834110f13b866c88da91bc93b7e2d389170b513b76439886903b638ec76dc6791db312c448284ae9daf21b476a85130a3237846f286db0d4a1c0276ac86d0ada245c2b54ed390d219ac7614ed183b621ca757ceaf10ed3b3e0eb88729d9b1a1c32b4ecb90ea3b2446b826a9d9309bc43a4ec79bfa0f1a762c6ad10f13b0e43487b1091a12c2760c23f0472377a75fc081089a21da753c2451d4d3af643684030b6e15d275dc2e305be378a75cc4b510d13ade3df87c311153ab63b08eac9d6b1eac3d1888a9d670a7414f8dde9d6321ec42286c110221ff2757cdc50e623ab63b28de49d5712e44344ea99d460d1c43d4ea78482377a752c07d0bf93a3e22184471d1e21da751c5b1122616aa750c34710f60d041ab8879107e3a6a74fc1210246378a74ec871077202540dc4e9b8d6a202c3f14e998e361c746f04e9785360a646ef4dc590ee1cb46e287309d2b0e9c2fe4e9390d20c64748c07b01e13a3e4348319010203c2746c291051e377a745c32d066e1c643cd4e899982334271ace3516b1)) (q (ReplayFast.packedGroup 6 0x3a165958e849f6f2c9c7414e81a1ba3a047db8b251fb62cd27dbcfb71685437658790db95f2436657190d7959a3ee655e8e59954e39a65498e719f562a0273cca251f453eae7d78fab1cf239c45238a231cd13eae7d58a729f5f283472ec9e113ed397e4ba8e5e9c1f25cc72f4e899d12383c72e8cb69c1f383c65f4e899d123ebc72e8cb49f5f383c65e4dfb9bf631fc7d78c769bf737ec6434e0d9c1a31f47d78c749c1b37ec6424e5b9cb63ec46174e5b9e4230e2716ce2d1f6230b2716cf21186d39ae7358e2d1c722dda716cfb5170939ae7d98b929ce739cc7358e3916e939ae7da8b829ce73ecc5c84e759cea39cc71c8b729ce73ed45c04e759f662e3a73ece7d1cea38e45b84e759f6a2dfa73ecfb3171938d671a8e7d1fb62cf273ecfb716953a1e7438e7d1fb62cea73ecfb716913a167428e7d1fb62ce273ecfb7168d3a0e7418e7d1fb62cda73ecfb7168939ee73d8e7d1cda292c73a4e7b9f5629da7d1cfa31cf639cc7358a489f473eac53a4e5f9cbe3e8c7168e5b1c1a39647dc50d58a4621ba869c4071ff221a2868c34d10f60d143eb8878a19f31e47e78c7a9e9b1dcc7a64fd79802300c7c28fd6a19b21cc0ad8fc6a19737a421d8434a19321cc3438fd09f2f21b42db8f96a18f37a4057809100e943161a0887e9e5b37ac7964f559bd2025403a4f57900e20247ab8f54a18737a403d828900e93d0e43484851e853bf66f48efc9e13066c7844e3f9bea38fa788c34710fd3ef66e38dcb1f7a3c42860c5c1031e288450f84ef09d23f7c0978868a17f12842ee8e3ca17b343c68b82d2a1770b6445482d2a1731e5c483879ea16f21cc79788c503b942d6437860511fa180a76ecedd1e753ca6794886aa16737c405650b18c3621c2857c61710e142b6300886ea15717fc43750a98c0a21ba853c61910e1429630a8870a14737dc34d50a18aea21b284fc2c310ed42766f686a2a1371f8c43c50998ffa21ea84bc80510f542563ff887a9bfb37f442950939bea1b62848c7fb10f5423e401887aa11b37fc1e5508b896221a2844c4af10d1421e2598868a10b196443950838caa21ca840cdf108f141fe3998876a0fb1cbc43b4e519ab6394283dcdef085941e61608876a0ef0b1443b5075858e21da839c2cb10ed41c66fc833ca0df0b2443b506d9be61532835cde900e941a607a8868a0cf03c4434506581e621a2831cde7006d41866fa8236a0bf05fc436505d82f221b282dc17b10d941660be886ca0af0dc443e50559bd6143a829c1bb10e141460de8870a09f06fc438504d84d221d2825c7e510f141263f38878a08f15c443650458ad621b2821c57310d941062b6886ca07f1fa443c503d9bfe217281dc26710e93806700885ea073196c43950378bfa21ba81ac7df10f140ce08a886aa063044c435502f83ba21ca816c1df10e540ae0ed8872a053136443550279bd210d2812c4dd10d5408e269886aa043136c435501f89aa21aa80ec65d10e5406e26b886aa033195c43950158ca621ca80bce0107993ef649487049c3721e44108f711eb13fe6025840b10d939b67368ff9145228ac5108a1f1c4e386c7fc8a291c4e287c5108a2b09d221ac5058a0f13f23ef44ee8e1513bd386e434812510d6282450789f91f7a385e4ee849f13bd3fe67fc8e171416282470d8e171412405c7fc90151f7a27ec4f08e5f1f4638b472d8e0d1f7239644b9889f12e9405e70b8a091ff221a44fa89f9202a3ef270dc9f313f2386c7de501593ba02dc4ef501390e6195448d8658a02305dc436500f848e09346ef500d8196031c6ef500b90d2199c2248eb8a01321a42028f0ea00f1e54494879aa00b2a8c2dd8aa4a00738041e65001823221aa723c5b31c8d3ffe7518da10b6e37927fec7690ee2222a7dccfb9130d385e70b8a129f5b3eb464a4ffb9f5a324a7fcce17142938b671689b29f473e8c4e14ff790e2025c1048fa89feb21dc35b87b90e593fce43784471fe321bc31286009fdf2ef413d8bbe9fdb2bd43148af69fd721bc31185190c093fa6600876718053f9e57a862b15ed3f96384870710421024436804b10d13f8e7b082490f2d3f86343840f0b613f7e2e481931bca3f766fa8de29fb72ccc7e48b309fb32c0c5828af515ee2ba44678ae09faf1dac4454fd58c2621c27e9c6870ca53f4624d86529f9f0e4443a4fcd8ec61d7c4454fcb87fa1c027e4c68b10e607fc10388710d2a21aa7e3c87303ca3cba7e2c87303ca07647e1c1a50346377a7e0c46109a53efe4368375032a05e2711c5330b4d399e6b88d790dfd388613688749c4b0d0443c4e119bce0fd2714c87d06e233dc7144e1f90de181448786009c3b145c2fe4e299a3634bc6ef4e6390e214ac31186169ccb1c8438f8de09c1321ac71d88a90239380e17082dd1111381e5de8283177d384e3cc892d0f293eee7dd8e131c0e380c7378a511c1239947318e291c3a387c7088a31143e28cc4ee8e251c42277c4ee8a21143e26bc4d880d5094a21a2710c9b7139638844ef89dd1442287c4df89c101f212f44354e2193b2271c4eb89ed1402388450b4e639cc6279c7338e2713f939967338e271cca280450c8e291465384e7d58a7a9f772a3c5468fbb14fa384c53f4fbb9cde293473b8e7f1c333eac53c4e6f9cde386470b8a191f7639945014e19945e385c5098a091416) (q (ReplayFast.packedGroup 6 0x242c8564e2788b63f52737ce6f1c4e3e8a904c1e5241221ba91cce0f1ff2397a91bcb9d176148d662e881b18bd48ce551818d154948c660082f1180536be294908f1b5e16ba917cc4718a548b643580972061483e7118533241d48ae55185c9154948a65658ad2a44f38dc16c522590e2149c8588dad0b5d488e6c38de4a4432bd43178af69ea330047a88c029b1f3cd46c78f5aa43f065c0cc8ddea43b07d4768521b90e607940a78ed0a4332a8c2e08aa4a42f2d6c7818b5ca26730748998c1ea42b2d6c35c8b5ca4272bd43198af6a4233a7c832520f9ada16ba8f4d101225e440c60a91051c5a47a28fec62123f9483635b920b8a3a203481a518f90e2188c8c752098a3e21b2903c4411bc148165108a1f025e04c46f15203a0aa3782900cdab1f2947fe4358201206147f6313888aa3f72fa48fccbf9181147de6bd8d6f0b6147d603b906aa3e721cc10091f182ce3b3a8f7c05d229147b66b88d69203d3b9e0fd8ee6a3d741046b99042a3d3442461f91e323cf31248f2cc5518c1478e7d88e0d1de23fec73f8eff1cd9478643981e51e9146c60cd8871238e240c8d851df8c4a37928eec6252101476e0fd886aa3b3153c2a98de0a3af2b4c57451d5888e1cda8e9c62508b2429a8e8c86908021c0c8d48d7911f23daa8e7c43d204d47367ac8dab207d472e4398ecf118640ba8e4c3f71c21471e43885270c4642c26d2cdb11b4a42c28e2d0251202406a6ccc6b71aeb1c046ba87089d5f21dc7578ead088e36628e1c40109c63daa8e0c86b09c2115c81451b1833646c443851bf90ee1adc41f8f5aa37b10144108700a377117481351b990d21edc20291b790d21124338908aa36b103c2d58d77203546ce43c86b70a3e386a8d8c5271e1146be438853308c221347ea51ad8cd6462289cc843227221da8d5c877088e45928d4cd791aea421a8d3d0371b1a3e528d2c86909c2110c75c51a390f2453c8b051a190f20e04436851f104a41228a9d15310e1467e8bc82ce9feb21dc41f8ff4a33b199479c519b877221c28ccc0bb017e377a8cbc7a70f6a3c128cac8792092453c6b88d772089464e82988c120a146466f0917d1c21463e29590b0a31b356c0499022a31719948c4c5510cbd461e7e79056a30b21b482e88bd20bd460e41f886ea303115427084dea2ff0fec708517d8abe15746f0517b82ae377a8bccd5b012e408a8bbc329016a0bf28bac5590aae37828b9cd931b2a428a8b8c3fd1c2145be6f98ebaa2db21dc220883f22c945ae24d88690cce138422187b11d7144f6806913ca2d3361c6c89028a2cf21e441f86b721353cb62ab8f2ca2cb21dc35b912aa2c721a422284e11d713c1e438852b1e0d458643c903f20921acc8afc51d1bc9371e8248dc71eb145763d287af1e09456e28e90aaa2b31f4c3ea8de0a2af1ab484e515582ce054c43686651b4e40728a9c4550c4a454678d8915214d453e405880d1bc9453622790ca9f0738ac434504f90e2413c4568f82a29707dc1058888a293010405f815120c5451e0d0819f1bbd451633f86612109450e0c281891d7545060c281891bc544fe066913d86520bf289dc1f903ca053c0f051399ee20ea443c5137808605a483151358926409a899c31d0f7221da898c25104a6377a6dccdb91b6e4242897cc091816366c896cbf517be2f92895c8770f523d6a894c8730aa2199481c512790e6157c2519014a24b21a483488a320c9448e5f18bf6a2432f8c5f9511f97822f5288ecfb31759446e5cc8bac9f6b2e645d94fb79f6e3ed288ccafb1621445e57d8b169f73396457250dd959e2b92740cacf15d539a67348abe9f573eac54d4e7d95062a6a741cfab15293f6e5418a949c7338e47ed8bc29c733ecc71c8bae9f673ecc7418e7d1d022d8a7d9cfb317353a0e86d8e8321ba2ca286dd0d921b62c4a86cd0d721b22bf286bce5921ae2b9a72cce591f722b4272cce691cb22b02734ce711cd22aaa738cfab1ce22a5a717cde919b23a347174fab9cf23eac542511599aa334c6f3805b1d8200da889cefb0f9544466f480b900f6066403a4fdf8b82063c7ef4ef58aba1f546f5852f0a2e3bd2887c82d082d3eb619c82209cbb0ce404f4faf86720212730c3c9027139be7378e609f4739bc5078fa31f5e289a73cce6f1cf239745084dfb9bf63eb27d8cfb11f59443662c8c66a217316c632510998b23192883cc41189944166208c4aa207306472d510197fe303a87fcbfd181d43f65ff8c0ca1f72ff460650f997b62fba87bcbdd17d943d65dc8bcca1e72eec5e650f197762f3a877ce6b174938d658e8e34a1db2c7c71a50eb95e62c1a874caf1160d439e5798b08a1cb2b1c56d4fbb9f762ada871cfbb156939865078e789cdf39bc73089e49cdf27844fd4e8999523a22736cca71d1139de6548cac9cff329c65650e1a1c22a7a70cd0e115393eee8708fbb154139ee73d8a86a1c3438470c8e7f1cee39b47378a4ea1c339ec54550df9cf62a22744ccab1d113bc664e8ef09f5b32347d64ffb99163fea6fdcc6f1bf53ec66368dfa9c1b31ac7064e5b984a396a716cc231c593c866108f211f6230aa790cf2118693f6e5d58e399f662e5a735cb691cd539ce5b38e729ceb2d9473a4fb596c239f27d9ce811f663ed45af8e3916dd3ed67da8b7c9f673ecc5c54e35965e38d2743cb2d1d0d) (ReplayFast.packedGroup 6 0x4d6e5748afea57721b420292baa6b321a44fa9132a6af38348f3d2db23cd499e93388769fd721bc3388fea9ddf3bbc43853558e4a1c9c6f053538e4e117c8134fe795ea2bdc7f38631111547de0b78cd3048a010c9104fd9960a3f6456f8ae89b871c0c6e191f71bc94d4681688b11d9d4d3e8a7908ea69b1f14803534b90ea388446a8f3c9e173c2c435534990d219c49a253478192418a910cddf1ed2418a91fd23f244237929a2c8690f62101484353438f5a1e5a9a0c0c526753b367668872a67f2bd49668af6a67b21b40f2905ca1ab4354290886ca677024c8355339815e02c46ef5337862a222299acc0918c2305462a8e2d26674b6c6245331812e4c8a997c669103e40f2996cd5b26454c5698a914ea657234c83a5329894612846f05327a06222bc81953259c6e42ea991c2d511aa0b4a990c87720e6228c83b52278d86489a98fc05f1e314c469888878a63b38dc113931b90f6425c4899094a633025c16a53178cce3e0e224908a9d7f3afc7c1530d90da0e0498653159bde378a893d12710e54c4e79e8ec91f9e38dc8485311a136243481f530f9bde0bac6f1530d80924042985c76f1bc94c26361909ca60f0e3c43a5305891a1ec43cb53038db6455a97fcfc90d064bfc43853018aa23b32894d12910e54bfe04b8fa8a5fb15448214ed390d2101476951278d06449a894c68322514bee43690d520b54be604b9032a1ab04d486a8878a5ef02dc24f886a9b931c246ba8dc91bc946ee24a91baa5474a8c0ce8870a5eb21cc060924ea5e70a14060832724f54bc65518aa5031e064c6f152ef8662025c1674f6d89c23db2976d0111a464172810c86b203623fc81052eb90da0ddc43c851f104a4102974c68723154b9e04a90c2a5cb0d0443f4fb390d2120c75c524b808a485e0ac9010a26739bc73c927d141139a643c86ad1c3541e643b907911b6427a766c49b1d993a0e6f98de4a4cb21dc932907ca47311fc80e4e0f9c1e2a44434923913ea3a0c76b92991cd1433e8679133242e2f2c5ec8bc5249547a68679133242e47a28f1d0cf23c5440e89991029e4344cc79050df9c1e437a7dbd2151f6d397e70792151cbe3ecc5d94e75a42a39d286cce0f1cbe436458b4e73a42a39ca877d21521dd38667078e189cf7383c73d4fab9cbe383c7d550e19c1e438288ece5f1c1e485488e4fb99c1e397c7dc50d79c1e397c86b4e399cbe383c90a8e3917a94b8e72f8e0f1d05436e7078e5f21b54b8672f8e0f21b22c4296fce0f1cbe39a2738ce0f1cbe39c273cce0f1cbe39e2737ce0f1cbe39ba72cce0f1cbe396457550e5a1c643927d8d0cf1f6137ee8678dfa9c1b433c7065107a42e441a882d217220938b68998e2c9cb744cc60d8e5aa5bb485c61e52dba42e30fa96cc48509123782781c6b91e0621da680d0111a02416296bc16302ca377a7e9cfd310e54b566d3886d02b621f2969c16d02de377a968cfd9259f2b245694f7590d635442078f6e9f2f21b47cb83ff0b6e3dd2966c6350c663792965c86f0ba6189470f52c990d60cc48008e3b0126016c6ef52c790da07940ad9010a5874b0c69c8de2a58b21b48508f75921a3dd2933c7ad24cd4b0e17382ed11113afe75f886ea58328842748a1ea47b21dc5f08d9b24794afe4398167257b07e481652bb8ce24102945cc5d2516317a95cce5f1c1e39c48028ed6a56f0e040ad88e720ad4ad613a827711114ace36e87a90f2d4ac65d4887517922f2c957cfef17624ab65ca8b9ca5572f145e38fef172a446a952cef11ff63bfc9524fbba14a24747ea4e278d0a178c71352a38bb221ba954cefb2075438e70790e325522a4471992a31f754aa670c8fba9c6748cc53e521790fa434461d4e0f9486383c5218a45242e38cc4375217826a21b2707c87921aa2912867d0cf10f9397e72f923910d210247075215a42a485c43b5133983e307489992a78f7a21a2952ccaf1d114a8e73d90e0a543125422d9026a43721cc059820124354a7e059815924ed4a7624c841122e14a6e43480bd03ca01048335299a00a29fa94bc1e9241240da94ac15924e94a4e43b844725231dd47c6528f80a633fc831528d97522ec2945c81b10323792944c31306362222943c86b092a116c81251e190e602cc8f052859ab6118416952839df61f1416c4e118932104470852818d4a49fe35f909ca4fb28840928a1e9b833704847527b86120bf293cc495093237828e9d1d310e149de02d92758082418a80fcd6d1aee407a939d0291ad6408a938c8791bca45843598dcb0e1138ae715844920dd49be43484e30802470c936c8f9210d49ae27284e71115470e8e18868a4d321ac27084552049499e2248f5aa4cb23ec79a5263a4ba23e48ad526190d6138422a9028a4bf33fc02890629dfb116c77e515b90de188c8ad525d90de188c28e8f949e97208c7a5525b90da208428f8ed49e973d2c43c4dc38e06370c380525988121014831925782b221b26d4d0371b5242b292ac04520c5368e6d185a8a4a702248fa4dc19b824242928c4ed09d6222a927c87303ca056c768524d840221aa925cbd723d32fac5fc91e8a49309f46f151f190e607e48f852479b0e364480f52458b663792921cd5b1f514906353909c9b07362c6c1901ea47f2bd43168af69f4721bc31284471f4548f65f2923b97ea30127d1c86f2156)))) (q (q (ReplayFast.packedGroup 6 0x199c809546d812e519aa35d33f28d33a1457f8b14a8cf0b3c46d82d0a7db435480853f78f5a4fda7f8cff127d94fde22487369d0f0b9439b4e85a1c23a1271ad0e121d62bbc71a8b0321de2c6487a8e871e464f6487d8bb522062f248848bd927ee478a7dbd0e11f6d51968708e86a1db43848765463a1c238d288ed0e1223938e68708e38a42321a49769210a8c33f7c2d4545f89021ec43d0545d8a3a3db2a2dc08d05ad34767418de29a3f347c68e9058a7ff0e841d193fea8b3011c0c9933ca11b0e8c846545790e21a3c29984551f755156145872310ed340e36e8d029a17341c6858fa8a8a7341c68682ce9a270b6468982cea8a30c1414282fca89f09248f3c38f1e5543de5ce8bb7289a43c45ec90f717d243ec5fc9103181244249d091e723c551365db92b0a89721ac02f91fea89311fc333865ea4532c0c7ec8fed24513826435805f1c11511e868887ca88b10448bf5443a59a21ba8f8c873257e22c48f8544190e21a0c9bb8de10a5a3c6aa1fcaa30ba22a92a1ed21310dd50ee5808ac921b950e643d9091126242628cec5d310e61a0c8948909233950ce3e29432a86f1a3c299861e9c0f2ef45df8e07249150d61a3887ca86749e46f086dd0f39428685088f52085435686a886e9d6f16d42dc8eb6a86321c40fd90511a423ea2a17c45d204550b69e88fc9205950ae5de8f63177d50a628c86230b6641b299bc31f266d476e8ed91caa84f21a490a88f122c5509604b8329059d4a5e0f2886d107e4a5a870cb2327a22c82883d10721c2508c54c50e1a1c22ac2a11caa3154a2324548542197a62f44145872310ed45fe244917ea83f121c71e541d90f2147c35b941ba06a24c47ac53fb8d061a3c9fd88729a7721d411182d91a763b22a0cc4ef09ea37926bfcd7f1b3a3782a0bcfcf0712423aa0ac46124e5504e17e830f06062222748c8691bbe46647485411868e21faa07c6dd239150360af9276a8174ce4717540990f2426c4919048a80f356c71b875b06620b3aa02c5df10dd500e24984971bc1500643a805f065a40ea9ffc18b030e22229fec43f204d4fee066886aa7f3059c0f053f797d231845fc8c5518124e8499953f594fe39f44368aad155e48cc5488fdaa7e721cc06081e51e4b21cc7928ed0a68739949a153f1850e4dac9a18876a7df212c7004ee79dce21ca9f6cda91bc94fae42783b721214fa63558e6521394f9e1438e0305ad4f96342847f20514f8e6028c071fd22fc489053e190da16cc28d90429e8f104c7a3886aa7bf33b46ef53dd8616222290ad21510d139ae3478e22a42b11142708f6a9ceb21cc79788b52059439e41b8dfca1d743ac8738af515ee2bb457088cf15bd41ce8438d8b2115392e66b8cdd1c96089419382cea2df21ac5048e171cdd3dc68d18879229e3dc4487883f2096390435d8de522de41ca96dc8791e0a222c41b909aa33f0ee48cf4e5b9cb64b6a882ce5b22093a167428e749c3338645585107a1c22aca96dd2db220d39ce73992151cd62e9a9edce7317454f667398ba09c5b305c716539581a24e529ebcd9b10ee3d442e385c31fad4f5697b848310d54f4e97b849f10d54f469e8886f0cee07bc43453d190da19cc4375313a5ee12744354ecb9d964c4a9d2d13127494e4e6a79392a6e31afc9b84daf9b5e21ea8d8d2a323614eb63db93aca5d70e04975523990e61a1c91c529d8aa64a727bacd4f1ee949de0589276a56f4adc43e53cf83ca07a49049040a4c7498c43752578cce21cc33b867124ae3b428d0c37723414f368ce8872a28b451443953cb8bba110489a5137848a44da74dce9b10f138be6698e2ea79344e41d5538580b24e128ddc72723754d469a88872a52b02f494a53c78bae10e42289026a78b066406882971ea9389e7138870a7871774227843922693e067c08f7e9c174a8c70586471d9d4f0675f8861010539f686f8e7ca77f1eb4240879aa713175c9c453bd9e0a3d5c3378eb8a7773f240fd8fbb9f7621c29dcc86b1e7622d481953b786920d2c6ef53b5a48a4b129d9c0c520d54ec6341917d0cbd4ebe7b3887ea75b11249d453ab88021c1a9d4c6b7107e1cda9d3c34710f54e967b087a90f394e8e3ce8f4f1da212440618868a7433054716539f907e468a9c9d39310f14e760b2939b80ba418a9ccc38321194e5e29685d527214e560698ddea727453c28e909aa723145c82a509590f6202c3609094a71f37046f2538d907a40f29c5cdbd1bc94d7e437935f206d4a5e43786730a3e4d7c94b538988824d4a9c3c32d05f9385606280c91bbd4bde97b8e1510d14006435900111423cea881d10322094e16058815124e94e0e9b7936d11114e0673892df1dae48cc548537f8f5a1e6a72acf031ca93c8660292dda5ba304c790537d8f523f8a9bdc12709d221aa78ec86b00be3c728c9d19310e14de64348eb911e23daa922c5b724894dde2f185e11bc14dd66738ce51442287c902812710d24b0443553739e06412a9b6cbbd26da2efa9b8d1590d5242729b7cbbf177a09fc43a536d850221d29b5c723050e21da9b4c6e3177d4d9e3768b94a60b4c1477cc6dd1df14d968538911215d44e689c886ea26744cc24889df1cde282c50492c1016627cc73c513390d227d497b89df22654d8e243843d0bae4d4a9b0c15502b2377a9afc91d1f154d764388adf1fda) (ReplayFast.packedGroup 6 0x4fc7fb559f8a56203428e862320d952be56594aea66b2f2487d950522062fa48848bf92669567676b8ad4ab3721ac50492c11cb1566676b90dcab2f3aec7c34d1d9802300c9188d1cab2b433cac9cb9f176134763ba8d1cab234374a61558f97622fd4ac6cbc52a162f92ac5cbbd04fa2efaac4d2ab2a15561e20785a8ab0b453c789558390ea088c1398ec8ab032a8c55292f11be2548aabfcbf115da48a458c946527b22ba457f90f3176a2c545e48e852a0a2e7487c8bb1219d4cd699a91e2a54b4ccc64492a4a497492c4365225a44a21ea7c3c2d905aa088c7c3557d962a3a12abdced715aa2ba2abcc225059d55de04b9430aaeb4e848849333254b31546308e0d254955ce0968888a0e313a483850dba1b63eda9c7cdaf271d4796884933323ca478aab8ce37059d55be2008702a703147c82453e397ce2fd49f19381180955b60f5905caad714c49c85001811a400289bc059016244daab4c0432229559e14a830d01820bf2993c097264d3a7e9768e9eaacb1034a07556388ba4f2aab0c6871fa6247c80c511da23a38e488f955f9fde2e52aaed11b223d556e3559308aab317542eb8de09b8b4a049038dc4aaaf1ad43f54fa790de20fc7d34ee195ea3b8457b4d299d9e34a47974e018d123802920c6bf2481555614a830d22ed554e2999416aaa314b482a4fff9c8e37942078ffeaa9f21cc06691f2aa9b21cca45946eaa971adc7c655499f924d42aa3d54710dd4fc614a93f0aa8f20fcaa2c51f26bd54de43c883f0d6a54dc9fb5543891a1204773886a9dbb098c76e5535952254d2aa0c40f0b4d35c66b88eb8aa7f112470ec83f1c3954f63d6908aaa6b4b8ca9a550188925402a9dcced27d954e67708de2aa6f373481f552f81ba54ba911cc0105d6300a912d2251f4a37049118fd4aa6b3b5c94c8e16a5572ea443a8b9f17624aaaa99c7c91c0154c68e08de4aa5f036c808552d9be24502987cc01180648c49878f509dfb10fc77e552b90f21ad4a635529a1ba4bc476b5291888a4a42a93c6af1eb554962078de4aa4717042e48de4aa433db47ba840f2a3f2404812551d8f8a1e826d1caf515fd367e6cf8f8b1b5a368aa7fd3791ed61024808550faa1e21ca816d02d10e533fe67f94fea05b078c0f8902caa374964845551998020ba4601551789160fec845551588b63c1aa89cdbf1e25544620492faaa1f078c0f9902caa1b175c77e4e5f8b924172933c6af24cd42ae31490aaa43b21cc0f1921ca703366c5ef50f78c1618248484eff9ad235cc2d44ffb9ff63bfa772c7ad0e3252de24087c50f394efe38c87c5277d5366a6c94b6a843508477290f69c2f536470b93809c6b50847728e34a19f508477290ce9c1f385ca6c8e0ea573536470b92b8a3d33b948f451e39dca478a88fd421223d4386a6c8e1721c2397a86cce1729b2436287cd42121f13c8ea108f229f57385c7d5511d9c2e536488e4fb99c2e53647dc50d79c2e536486b52e39c2e4b8a86dce1729b2436a970ce1729b24b8296fce1729b24b7a738ce171ce139be70b8e6e9daf536476b4e59a9b2385c72c50e5a9b24392871d4d921c62b1c56e4ef19dca3bc277fcee51dfd542ea108bd6aa1353645625507a9b22b0aa82d42117b1540e3db8409211554063db91bea9ff013c83154fd88fe3db425d54fb9b8a40daa7cc87b0a522034a3954f7a546066c80951df8c46477aa7ac045222953ce0459032a9e3011406591149c735364a108e17175238e2952cee51bf64a92a77d48b279953b66fb8888a9d7522c97454e9a1ba445e88b8e84a9cf0cbc80b54e58d6e5202772cee529ca21ec64b884f19313b967728870a9cb325c1df8c98a9c72bbc7ec54e18886537e81b9200a63f4c7c43a54dda2fa1a1c32f52019d7223cc7554db19b624802770c629038e21c281bd0371dc242b2a6dc8770d62525aa6ccab925462aea968c87115c22bb496854d7977a1c445df54d58d7e3782a47d48f10fd534e0949032a9a308946ef54cfa6663152a66c34110fd532e6aa8d51229e0d0443c4eb59d6a3cd2a58c86f0bca52c2a64cac9295d531e43c880b207d45ee0af917aa98b1eb439b54c3a2323eda869d0d3009a21b2888c09505124442a60c87303f638548e554bf9bbe3da474b8f54a97b122c3d886dd0f3152ee43c880b262152e616b88ad05b1372e6de8dcb263552de70b900510da4bc49ba9380a96b2bd40e28af6a967071ca58cac915ee52be569935aa95b21cc0fd80cd239552ae0fd815b03ca02cc0f054a99b7e373498d54a79c2e21ac505927d1ce152967a59056a9470d0443e54a19bc24d5484e549f87723fda9acce1710d628249608e709cf3385c73c93589c2f27744ef8e1725ee21aaa02cad515d250ea951d2a3280a21caa4ec3b91e3d526e3d48e65217152669ec8bb4a92f21dc3db84491f19525634488291c01524e586864d1615524604a82cea91f23947bf548d85520b62a45c5db0bba3782a44c8771f1a24b483e5487a8fa21f273cce791cde4b04505548587f61b743d88706a9070d0443e548190ee1ea479a529d8dba4a72a3fd395064e5142a3ec15b28f70e0482b54799d5a1cf43a39272a8ef4f4431b8e74a8eb1b94373908aa8e73c4c493908ea35f21c434791aea7bb0c049ee521790da010490b4d1d85d61dbc68e54719ff20124383546f90e6)) (q (ReplayFast.packedGroup 6 0x3f0c0f281e0ab4321c41dc819f2b4142d62e991df21695a2674095fcad0f14a4a1c4f3b90d602bc79d568590f621c4b03884d0a661d4ca1c56838946128499491590d5e4c22b40c5d323be181a82ac51120a959fe15282ab05a959f69079224acf7483cb3cc6c322f959de6f08de71ecd59d62998dc09cdb03440698f669cff39fc73656739e8e49d2b38cac915a559be43d88710a6621cc41f9609109a51cc435909110ea3854a7a8fc51f8621a473a91cb08921eb49e893bb26be1d0c3ee8736acdb21cc2e98683203959ae3609438acd338b4b0e5667877252428fdcbb522062f248fd961c9b4721ac43d94f90f8a51cca9091c1229d588643587c52c41574eae98da2accb3c6c48191c6acc74d74abe54199442506450f56618b7a16fc445565f90d21edc1fd9316acbb08ec9c3565b90de176c333953eacb339bc73c8a0b13ea595e3339238abef07940a795f6acab39bc7ed565397925422b28c09120d54af6439814f2579593e43785db1c3959362e99448ab2321bc5648fed2b21592e9d496499ab60b949914ff5972a41fa892c2871c060b52834d06920ca449475f8ff49e77024c79d56479c6e50e2a1dcbfb18114a3694695b6a9672a8c0c88aa4a0ff3ed4a858ba9223552063d4948111fa41faae9cae110e2574ca59943aab7356e45515645a6c240aa87ccaa32a462a92739c51d20d94dc65648e38a817336466d940aa7d31b6c6a593e89a93351c6a49370a3ef335c66a91f6a1db43b47395463a8c639ca877d0ed21dd39dea3190ee9de33bc473b4e7f9de239faa82d50521f1590ea828beaaa1354145f44e199c325422883d1072a11519658d9464aa0f2abca835641877e21ec42783c110e153fea7f8868a9bf537c4344f919f2221a2a3fc23b28fd52fe90f94beac7f4c8c43a563d9ece21fab12d62510e55806b008872ab87570c43955f9abf221da7e8cfd110e556a6a2395a8aac355844395517aa2e21a2aa1d3d32a85527ea4f8870a957066ca555503aa0621a2a4ed49d10fd51f6a3e887ca8b3516443654458abe5112b1dc34710f9513ea27887ca7cb4f9443553939aa64e4a9c6c6752719580eb018872a5431c84950556b8faa55aaa86c43d2a1955a60589568aa03540443b5477a54651da7dbd20110d151cea39887aa33b46744394f2d8bc21f542988f2c9ca743547294e579e8e395a9f1d3e3247935fe6b28d7ea9eb0564a7a5611ac223edab1cc3091fe958de43885e308be1a0c7775635881e406a8e4c40d239157ae5108a1f2bd64812b19c8690f6e4c5c1fd948aac6321a47ab914f088a480270ece1d10dd4b869708fb6ac5f2ed45e454f38cda198c7825575a2063024aba538d8f764e329bdc86b26f653cab16cb0b2af958ae9bb8eeeac0f21c442686832c0d58a634196278ba6197a700c8491c01589634185d320293a1657f9116abfb57f4a02560b9d5a453cb058de4aa4321ac6a89520a1b343647425317a62e21a2b11c8710a621754857562190d6118443d884d24c240a4939914f28e6425c29586c11ed93dbe4388fbb204614c46b08de0aa3f21ac7b6951f1edd587e87d8bf9220630249d0961d989e21ec43c8c431ea64792b0dd4f92c333ab49d656179dae3a02b0ac83f27ed584e43981fb0336472ab08cac925c14ef69de8868ac1f10442d3560d90e6066ca56560b8d821ad4849560990e22134230868f2c0f14cc7dd51fbaa0a47ec9d0523ba47638b2a76cf930b4d5466a8c94ed1fad581682c889d20b54fd69fa9506aa172f1ca85560388fe1a14ae1560188fe5582affd14125f557365ce95ccabfb57bc57f4eed9b121cda7c8cf6d1f223daa942d0bb05b24a1477d8eeca557540446f93aca9673b5c6fa94b325e157565108129143d47a6958950510ea2fc48f490cf2a16535cac595d52555571e76b95c7154956c65108a1f2b6248128f4cbf123d157ee19895a6abf31ac43b79480a9eb0324a7a55f7840207829e5c45b279555c6ab88f12aae704acab955f5a2a6463c6f2548f90fe0a54a4755f39aee35ac2d455f19be6381aad9d5b310d557be7f68ae0ab8f29fcae3886c9f3701ec99d4ec598ba317c762836906ce3e6aaf6c83f10f157ae6fa9418a30b461482f90d51eb157a64399351205602f47e155e79c6e4faa993d32710d557969e88f2eabc72bd457b9539838a54e2af0c9f310d229fc436886b14124b0470b515fa2be3e3aaefc2092061577643f819b291d574e5708aff2876574c99f51199f6e4464aedcaf515ee4cfc0e381c51fb93f463428fd0aadb061cab655d9864e08ecab355d783c60782aeacfb72b02566488c54d983365272ab5c5d52ad556f64f98a7f2b7a3b5c6fa94d8aba748ac76b55d19aba422a6b8cd7121153f1e4398f691f8d573e43980c11f8d57365d895b6aaff518c877957eab970ba41778888a2df45bc73c927713e557266f98de2ab8f3b5c70b90c11545571658c9464ab87174c3339084ab833224a1055bf955a541aadec9f310d229fc4368ed71c2e48647d055a78536569aaddcebb05b156e67ef8aa4a9230a6ca4852a188824a82adbcbc52a1556d6024933cab67082472755b19be65062865c451219556be721914eab5b3f6c76b55ab9a22346499155a99a5e0d62950c5d7254138f62eb8e3ca0c309cc83055a781260b3aad2c5e31df9568e6c98736ab43) (q (ReplayFast.packedGroup 6 0x1adc43e8fcf10d235e424695a510de20fca8093ad2556597c8059317051a364c2008ff12cb637341c488749b9b21ec8a78dcd10f64eb4b0d9687217e45626e6c3b91b9a36fc85590bf1ab658fa6e6cde50a52544a7f8c8690f5235e4246886f262e10049d6965f0cce112441f887d1f9e21c42e98ff1215a36fc6e6915710f614cc789909922b2182c85f50aba2b24c0c6f05157871221d2a89c87b288e0d049c99512ad2740349c3566fa2fa55946f05669a20a59a26d5cf4b07020de481f8f591b5637226cfd2a31efd38f66fb888a9a071b74681887aab4b21a46bc848d0f5221f4ad28f4f10de54049d692ab0892199cb2f900b262e100471e88751b2620fc77d8fcf071221ec77a8d9f2ab61cfcb374d9f850e0ee498c932310d6356c34384c3217e367cb498de09c7b1ea47a78869091a597c955950110fa21d443886830ba63bec7e7838910f65a1477a8533050e38f46f0915922ae42ac91356939a923792b37d0bf1bc13b1e299920f0b5e59846f2563190d253ccb1855e594423d1450f53eb976247a28cdc4450eca1cdaaadc7d32ab556964348d79091a1ea443e8fcf0dba1b6c43a838910f621bca8093ad25563bd498b8de1080242fc6ad96872b4a0a1cb2355a5850e21ac99195a523355a1e43d8ead0e861d1cb4355299886313c5d491e92c3a2ec49d08b9f1812530c91892232a5142ae438964121564faaa89d5131bc95a6ea84961ea15738dc7ea967d9ab60b5a733c8690802399c7b54d03ac6e456443d86db10e258dc68186830a6621348be967c9af321f46bc90ab071221d2855d0ab11b221d2855c87b10d221bca80828d25564eb441f887d10da21cc0ad87a90d6e3f3c855886910de112443e969b10da21cc0ad87a9019a579443688692d36122c2438ec710e957961a995e510ea3f3c437838510d254041c5966f0682511cb06828d25563b1cb499646a15721ac240926f288e0d4c1aa83412726586c9ca8f1510ea21cc9ca926f10d2112419382fd056e0ae485594b91e4a4f1413193d12a3535e643e8d7911b221d26bccc11161a29fc73d910721c62a4454c89f31cf23f6ca838ad921d621f44348c690f521adc7e7886d1af229fc73d910721c62a4454c89f31cf23f6ca838ad921d62c3443e886d10d221ccb388aef1fb25714a3192b710f63d4c1a08c4306aa0d4ca238381182231a43d486b71f9e21d45d4838507163fbc87a886f107e540495593932d1e21a4224883f0f521adc36e86db0dd61bb4a9b8f590a2e37847c88de92d1a21aab47d66f10d657842408ee50f3a2fc477d82872d1e0ee40cd94b92646097404a8ddf008a096c15b949c9af32e5473b886f107e54049d692ab288e0d4c473835506820dacb38887b189e310c5778fd91ea64e4cae293d91af22e549ec8341288e20fc35b887b27260d541a9886925565404436887302b61ea436e86db10ea2ea45da90f12d2a2fc4143969710d65784240926f2bce066c1dc93231ab602547b3953b0dd23d64b4891a3283e17a48b155e797521b6c36e883f0d6e21ec7a98c4310e25a3c9508bbf0dc25a426bccd7917e20a1caf38fcf288e0d4c4738355068235e45ca8b0d15de3f64ae293d9182221cc70a961326ba55f45ce8bb721e25a5aaf3c86b2bc21204937879d1df621d45d48bb521e2579c1dc94b905aa0974111808f177a4bc45e4959b2a0a57f4abe8b9d1762322486755e7975221d414395e72d1e59045de825d2505546ea8d8ddea15721ec43895e70a66590416c8f7f1c6e4a8c7899153229d57964398de72a2e3f0caf24ec7868221ec8ac960d10e214cc43980cd02b64874434886f2a020a3422492ab107e1adc7e7838507164e1cb378307056e0bfc4449693075e4c94789909d101e5a446f08ec70fb61754855569390f621a49d686b72d261d7c984881d103e588ab4dc86d10e6056c43487a90d6e3f3c7b086dd0db61e443c08875070a0e241c5948310f621bc41f950125560a34b4d88691ec21b743c8887310ea520c43d886f2a020a3422492ab107e1b6c0ad87a90d6e58340668871270e48742998307060a0bfc444944706a60d54b4a9647075e5a44992881f0dd250e47898f6b10963d5ab4dc86b24de511c1a9835506d64e4cb0d93951e2a0c9c17e82b92d3621ac41f92a124c25a646f0569b90e24f140cd94b91ece098c92c953aad33453c28b9408a6330ee498c4d7990f621a422493ad10e61ea435b875f2d264c24b0d8ee5103a207c200886b0e0e38546bc96131ed6122cb11553b90d21124436887302b6485476c8de527a23a84a9d8f2ead2f2ea443d8f530682310c627835506a62c344398e151592584c4388adf26ba3fb4abe8b9d25622ec4a828c8923d15a5636d86dd10f621a49d688730f521d7cb49961b103a207cb11819b2a865304937886aac4721ec438884d0a664d8ca1c8de10e86588c7dd869123f9591e1988e3d10e20ee49984e3d90f614cc71e8d5b26460b5cb209646ad271adc41f920b10d23e7422487a90eca372475686db0802399cb4884871ed55a466f091590a2e3d62b47cc4f161a21c456f935d1fda55f49ed8bb5179254146448ac9219e43745d894c3173d579e43d945729523792b37c87b06aa0d4ca23887302b63854a7a921d2c263d9c7e188712cde39d429981e70662024c89295e727cd5a36a7a8ddead17) (ReplayFast.packedGroup 6 0x21d443e8d791fb2236485e828d064e49ec05f80bb1ecd42f643e88d907160e1443790bd10f621b46bc8ff11fb24fcc77a883f0f521adc7e7948122da46fc8d58ef91d7e591c3d4887b27e63bd48b68ef9107e3f3caad968322fa3784ab28eaf288e53e2b23c3b9052a0c9ca23835306aa0d041b7836b2726466417e830f2c8e21ac24d86872922379c02092751b8a37848558f47244e3a1c0f595caacdf42fc855538f816a4e1ab07c6872c1d4fce439815b27e53f6643a886f107e42f443d8ff11af21ea435b887d10da0e141c588d91fb20d4c1aa836f06d64e3c77a966f10d65a141dc82872c720a1c436835306aa4e3c1a094470f523be47a790b90f821f1c42a91fb05620aac17082dd293a373444481a11bee07ac7b38f050082519a8fdc3b926464a0c04a8e3723f63d9aa33d3ed281147ee6f390aaacdf0d541a9940d26723d9c0d080911c5d3f66436887d1af23fc485e886f159223641c5838518d21ea47e791bf1d7e3f648b6883f10f61ea47e7944706a60d541b794f91d5e59bc9c74fd986de0dacb2387a910da0d4c1aa938f22da21ec77a8ef91e9e3bec41f91ab288e1adc1a0939328562fc453f8e7b220e2b5c5488a992a0227d473c8fdb2a0e2b4c5778fd929022f7c87190eb182221ac504849b0d0e571c7408ba92bfa519487690f51e4652446f38041215637146f2840f1d0e322462181eb03da0794ae58b0b180255f487d93db23f5591ea06964703423d9ab23c35506a6503499c93c4a9230d54a2383b91ece3a5c04a9491264638dcafc9303215637948be95649d0f404482e90d52a46459ca94c7f30b514e3e439819b1f8d58e622090bf2c921cdab42c7a92ac61f1477c8f4eacdf3bd477c955b2d0659bab1fd3db17693bb66038e2cabe357c4a1550bd90fa0e2443a50c78342431a6d4c4490cce36a27f8cd790f521adc43e8fcf10da21c4437883f1fe242f434185d31dda21f41c488749ddb21ec2998ef51dda58fc14a96851f9e58fc35b87a9107e21c42e9868310f614cc7768875065202d414a887110f63f3c46c938724f658e475f836f22da3bd43419277288e0d047b393c52726024c1cd9323059e57e471b8de52156157c907568590d64f2c7af91591bc242ac6f686db1a9238dc43a88d9064e5a14193887110f61a0c43593ef093614cc3d4886b052a20fc35b8355068246649c982fd1bca0c34af98d75081e409440e881f0b52356c7a682d6ad0b520493d80bf01763d9ab1fc87110f614cc42696070eb650e26e6c1ed2119599643885270c46599285ecff110de20fc4388d790f521adc43e886d10e64bd40ad8fc92b9e4a8c85e838910e942f643d85331dda42f4439815b2b9e06940d191311b9a21d285ec86b2c1221d414a887b0a6606940d19131018221b40f2815b1f9e4bcca80836b07363d9c020906320d241747a38263217a51827f8c87110de3fb456f8a7f1cf6441c5648ad715da2c0c87190e9107e2a4454c87a90d6e21f47e78c111fe221ec6278f530a6631a4b1f86830ba63bd46448eed2d0a2fc49c7887d10de3fc4b1f8d7910da54a443a8fcf0f525a1446c836f1d0e0cc435b87a9107e21c443d85330d06174c7768ef524ee591ca238f67073637a404994671c6e427478990ab265245f4a8d55298f5221bc4388ff110f658fc6448ef518223fb456f8a7f1cf6441c5648ad715da2c0c87190e91af22a4454c887d1f9e21b45ef9501237e27d473c8fdb2a0e2b4c9ae946521da54a443d8d032d0658aaa94c8711fda2b7c43a88d906de2ea443a8bf118d221ec7a9952924ee426405981e51d7e07848ab961aaa532c2cabe93db176a43c49588f232a122fe488083411886440ca94538f90d628249f78f5f279639bc8ac8de11fb61b6c6a495071e9e42e45d490f915a61f0442a8ed726ba4374a32911721da4f6c5da90f1256254149c7864f0c762c2c92e94c3068250ac5cf8f00a71f21ec299920f1d8e211c9c7551ba392453ab23c35306aa3d9c99c80931c5d3a1e143887b1dea20fc3d486b70dba1b6c9948de108823a1cb2356859a065a147a753c586aa3d9c99dce97267542660d28f66a2af0a6c9a0563f9fe221f4608886f159235e454895bb10e221bc7f68adf14fe39ec8838ac915ae2bb45818b0d2b8a2a4454c950113ea39e47ed950715a64d74abe93db17be438c87490ed10da21f47f88c6910f63d4c6088d7910ea2ea446c9483176a310c87892b11e4654246e6886b2c122fc45fc910122063224a944eed90e2111c3128eed1e3556ee4388fed15be29fc73d910715ae2bb458190e321d22c34ae290ed18d221ec7a98c4f153221b443a8ba911b2520c621968710d62824b048e6f1fb6541c569935d2afa4f6c5da90f125625414add8381172a2e745d88c8923d156ee14388d910da21cc0f2815b06a60d547b48fc71f8a0e6c0209063251e4bb413282632b755a1e439815b24ee02cc1a98fc4ac3702cc0f2815b1ece010483180ff20d13736439815b24ee02cc1a98fc49fe321f41c488749e032ec462190cea3ab1d948ea4dad9b9e408a7afc6830abe10447115203a2fa480a9f7c8570f8e4fbab15c8710d0621ec29987a91a062134b158f4f2872157c8e487530d821cec2d790a51ebe36b4780562b90e21a0c43d85330f52340c4268f4f2ab650e43a9962aab4b240c78d4d798f52))))) (q (q (q (ReplayFast.packedGroup 6 0x2bb45818a9921c643a4877871910da2e546348c8927d60d0443f56978f1a1e2c80a513390de21c4341887b0e421c7c8be8e231e8e483c43f8719125a1c8c299886d02b621d4a4188791dea1adc9948e651df2597c6f38f5f1ab237dc4358701066202cc7a5944706a63d9c9128fc32682024c79d884f01c2038c7bc80e52421579e43e886d10fe579c7e488710d1e21ac97a8873226621d4a7a8f66abcf21c47c8887b1056579c711886f10da21cc0ad8da5125a21fca41887906a655ac7328de71bee10447b38fc31e5e03144354df7a7a207946fb95169a7b21c443d8533241e37067ea8dc1216144ce43e8da5191224b438c887511b20e141c5886d10e6056c437887f0e46579c7c8887b105621c42998c69290621e4ab5883f0d6e39946f38ba922663f24347886b25ea3d9a899ce2322661044193886b1416033489f921d1a7a5904b4b8b0d10e221bc7f68adf14fe39ec8838ac915ae2bb458195c5172a4f645488a991cde3f6ca838ad326ba55f45ce944d21c643a48768bb721e254146218bf12a6e2a4453f8e6f1fb621b4b4395bca26721b4439815b22654b56059924eabcf21f4439887f1b4a2c347c88a7f1cf62a4454c8adf10e2441c871886d10de2b247f68ad721d22bb458195c521da3224af38fc90d1e15ec4358a0b154a39bcadf8fdb15a63b5c9ae95912afa2e7c9ed944d176e43c4a8292f525aa21d4a7a8f66a5ab21cc96a93faa5eb21cc0d280c523954fee634871917e224b47e4886f172a41fcb218bf9220244bca41887918864414b0e93a118224fec97a8ed110d24f4422496949a7f545c73253eb90f2310c9f555e7991221bc439887f1b4a1c8c96a8f9110f620ac43885330e3224b4af3877d0f1a34fc736944706820d4c1aa8879107e53c4435915310ea5764a3f886908923dd4931914f1bca3c4c6dd93dc9a7f31a45f8887110de3fb456f8a7f1cf6441c5648ad715da2c0c87190e9161a5714876887310f620ac2998a9115322e549ec8d3f161a21c44378fed15be29fc73d910715922b5c5768b032b8a2e549ec8c6921c643a4876887325aa21ec415853315222a644368329019a487443a838b070a520c124938710f220fc35b8d3d2c822ea4b4b8bb521e238b41248e7922de27cc1a995ce9c5b3f6ca838ad326ba55f45ce92b1176254147169447272538b66218b9517e250acadb964317f2440489791052c3a38b49f1911f2236564476b8aa3154a48ac7ef8f51011a3014b3f912c9a7f21ac50491531cde3f6ca838ad326ba55f45ce944d176e43c4a82887507160e14a418327049221e4621883f0d6e34fcb208ba92a6e520c43c824910f63b5cade95c7245643e497989f5229e536a69fcc4310f22c34438886f1fda2b7c53f8e7b220e2b2456b8aed160657149ec8a91153228247378fdb2a0e2b4c9ae957d173a513487190e921da2edc878950510f621ac8a98bf110e614cc4368fd5231e50e46ad942b1c6e0b5c1678d3f17522ec4adb964317f2440489791052c3a38b49f1911f2236564476b95bd29660304a0955e79b4a1c64644887110de3fb456f8a7f1cf6441c5648ad715da2c0c87190e9161a5714876887f1f2221ec5488a9910da3044af38da50e421c7c38c892d10e621fc39192d51f2221b48998875290653d443c835306aa3d9c7e193411f8e39d475f93d11c3a37846b295d0abcf21ac50491531cde3f6caf388751fde21bca418879107e3e4443d8f5310e23fb456f8a7f1cf6441c5648ad715da2c0c87190e9161a57148768a91153228247378fdb2a0e2b4c9ae957d27b643cc621886b18d2369438c8bf1105614cc62786b717522ed49589505219e2ec45cf95911dae56f4ae3922b21f256ec4fa914f29b5579e5868c69172a520c43c8c4327d54f766df8f8ca9e30d541a9824310e621b4194913f243a21d41c5838529e24f747e18ddf075e3dfc0498d4105a95a5e4388625088e3c6c6ad8d892cfe3e32a9bd59120fe446cb218bf9220244bc882961d1c5a4f8c88f8bbd285609746f995369a7b21cca4188791faa50e46ad8e37280e0b5c69f8d3d1112079c1cd8e74a9b7544ca6d5695aa2e38747325133982231a4644887110de3fb456f8a7f1cf6441c5648ad715da2c0c87190e9161a5714876887315222a644368b9510ea520c46c887918864fac7ed8e79226645bc4f983531f894fae43d8f5310e221bc7f68adf15da2c0cae293d91592313ca838ad326ba55f45ce944d176e43c4a828ba927d537066c38dc0ad1b242481c555584865552a8ccc0305de54626f8ce071be250aa7c8c875071221f2a9bcbbd1c0e0984689568f9b6e3782b38c2b125253c067e493fb2395586e569935ca2af3ab42e38fcc9b4b21f48fd887e9b83423c6e08da51bc9564656f959110e1563e5ce958ea133115478d4e8990d62824ae34ef19de23a22b15c6ab2255340e7e195f6aa3721cc333848d2cd95966b2c88729bef112443451fb9af20d0443c4da99b5221bab1cc8710d06174cb325685a98641faaadc2952ab5573e4398fc32b9d57069ec95c09d0f0fec8ac55efa22e57bc86c4dc5a8ca43b2a48c6671c3d5a0e71b874505b1556e1949318ac8f57cc8a753f39b1e372479a55219a9e54826bcc87d1af20e3c43a4ff1980a38b2afbc0b32bed3c5e43993951e2d42f640e8807207d3f669f18e2c9af3) (ReplayFast.packedGroup 6 0x5bde7819488adeb301c96e4f739c6e3dca941c2df04464a0ab79d09d22f95aa680796a8ade334e46989282addf03b4077905ca3eb021c8fa56ed9b323792a05c09328153e6e99c93851f36377ab75d0d50a3e416283bc8730cc219ec84250c9a19221ca75ac8710d0a3eea864d17d21913f367e68eb49c633f3c1c4852f212136c68d38db11bc94bbe1dc92eead835b043868e309a1f4f440f2908aac8b21cc7b491cb034a591268bcd171a1e0b52760cddf1d824b5e96b939aa65721dc9959076add32b4c9688aef2451591643981e52c893ea670285331f515b9e6728cdf011a3aec16a554590de19c4aa256e590d211243d68eb8a91b0a8ca4650b385c6023409090b2adc743549e88ff90ace4042b70ce7921be2a64adf8ad51cb257f4437556daada21b2b67ce0d2d9d5b7e20288210aed4e3e184938eadbb177481356db9ab6025c7be519b8f6e466a9f2c86b24d64f9271ec76b2b961dcc71e5519aa323002b6cc37520ad481e28b9206adaf0e1c82b56d5a4d6421ab69cf610e0d568e43484452b463ae2b68cd8522a157be86b95eea00321ac0909000a5c32b8497055df90d60244aef5605ac0a21b27a1c8690f6e3d0ab67cdfb1ff639fab66c453204d413643a904d11b23b22b65c34710f945b643b872122d94a9e18892a6a5e34bc4802886cad93356c26790309fef21c409e8ff6a27b0a1489e56c79d764c82b62c40325895b0e437887f06820d1c43d95bbab7621e2b60d1fd0e1e38c2b13c49b2c4d422643487b7080a4222b5fc16720ad517e77c945ea35b1a1c8d6524985064922b5ec7a91df242e2a8ec7192a395ae6b5c931ead770cac1da90029e7b3cf4b5ccd3320755ade71b903aad6b3cb443d56b38162418ab13c6852c4d5ac643c86b52975430e8c690c2ad5f3c8c87d55c7864e0a54ae356ad861a3acc9c756ab82a645040c156a9a81a377ab53c7192259507643f834710f621bc1a08879107e5072b52c2552695410e332851f20855a8e43c851b101a3e3ab50c4472d015a7e8fe90b0ad3b35246f056998e321f14a9b56238e3220d43b194e4a83f3d843d48f4eaa77038c08f55bb907e5072abac4491f4d507643c88212839539e1dd94e69b73406c7ae95aea6f721ac9bd8db8a89b2e74a268bb72a1243c45fc9505220255d27e5c6dd1f95359638c91d4a9b756ac6f1568d82ce5a348aa55c7a3320c3417e538989424e22896c7c50936401ab3fc6db2915447e77c8dc8a7c7126c2e9868522a9573e435805f04124c9a716cc691c1942be7208de4a14b4294857892110e14e1e25184a121554f7643c851b101a412a931cef9237953c689c8f589c4334c469b8e20ad2b0ecc44455af900e2024ad753fb8766539aa3dc15328f55a1e41f9690aa6f1ea49f5cef90f393a7e569935b2af9565673e90052b7d43ce3428fc0a44b34c469b8270a64f21ac19893269c9721ac02f83b92b66025c725900c9af70c9c17e568995922b4cb44886ea107199c2469082a3d32bfca325625a2fa5892ac8d097122a3c4a6b3cd4f0a3a5a0290acbbf28561bbc90a4d7f90d210042719086acbf21a4244965e9b7304a46f15151a2a221c2705d1391efd34fe43487b71a7d5a5e33389f49b3b10048434fcf9f9e21f2a53c86913ea529a899d13310fa0e3c43a54979256525a7c1cbc92a09357ea618fed10dd3e464378fb91fda530aa3bc9f31cf156d6ada886caba324b4ae88e649b4b49ac7855133a26621c46d285d310dd4bde7a583811b031adc3804da590da21f4439815b22664a8c6d28871125a36047e4868f23964d44435886f25ee21a4a3b85d507f639926c0cda5125a360443e91331f2221ec415887110da388c6af8e650baa21ba6afc4111ab2357c7c1886a9b0321b443e887302b636948998d811f2221ec41588710a663674b4b8fc90c1e1a3c7058db910d64bdc4378de1125a3574a3b5697a2663e446d2887f2d2e29fc73d8a91153221b443e892d0e3e35fc43f8d9d1cca35747c18a091cde3f6ca83887115be441c56c8aed2452438c8758b0d2b8a43b4644871910e6056c951887b189e3d4c6b388751fde520c1a9835518863f1caf09405175255f487a93db176a4ac4a828ba910d221f4439815b161a31a456f887110de2b24ac88fed08922e7c8458bb127a247a47978e6d1821359e43d882b10e214cc6b085a91aba359c43f886d10fa21cc0ad92a30d6e1c1c6bd944729060d4c1aa8fc7244a21bab4bd48310f13e0e439815b10de51de43992a31cea51dc0f28f8310d148964348873254637dc2248e752a2e49a42f495e7a29e459a899d13310f9492e86a924aa26744cc7c8887b1056579c6d288751fde21c44378fed15be29fc73d910715922b5c5768b0321c643a46348c890e421c7c8be871917e21a0c627887b15222a649128b0b2d2e546cb2c95c5182221a44fa8fdb21da541c569935d2afa4f6c8799595068221faacac87918863d4c77a8e651ebe2ea44358a0b176a49f496f92b12b225414aca522590da0e04438868310f61c8438f917d1c463d1c907887f0e3224b4391853302b6520c43c94471dea48949948e65109e379c7af8d591ece21ac98b8093066201240f28f791d3e3cea899cda51f2221ec41595e722662c2c5488a7f0e421c7c8be886f2cb23f6c43886832d2e30445ca8fed15be39ec8838ac915ae)) (q (ReplayFast.packedGroup 6 0x51f497583f910d9425e43e835506a63854435979b068e21ec84b887d068e21ecbcf8ef510f1425e489887d1c0a0d541a98f690cce4c4c70a886b234a0d1c43d94472f3e21e484b886b10f61b0c3608de10d0e53e4a8f5097a12e5eb48a75097868e21eca23979f10f2073cac890972c82342c7b38de726aa42aabd6c6872a41547e208951eaf572b24af757a981a6034443f8f6710f95e9e7a591a2a38b4714435545d90f220fca95945d1f1d52de22e91ceaf4b21f4bd2834710fd5e9643e8cfb2f4a03147b3887eaf4b21f4bcf97a5296d445e99f9116a96f21ac43d8f6110f21ec4a5b8ef5288a4d52bd2c24910e934be6978cfb1bbd5e8ea5a95eaaf4352d47ee933eaf3f21f41a0887eaf3b110c7db4d0d8886379295dc86d22ea208428f92baa9a721ac02a94d29a0334048088ebb19da377c6868d0726455e6e21e91baaf33101482050d9a5722b2486e8e792b2a5a24437911721b23b8499f8df525e15e5e2248fb2a8b73c0c10d903ea49321b4332925aa30b2a945518af515ee3b8431a8fdeaa5b10042048de52a5a4612826c3311c6e413414192491d76516ab8dc87700fe5c6abcac9230e0559d6b3a887aaf274764aa857918a3e5d3aa4fc871027e527abc5d78b29855e3e11e8874af1b0e3c82b51e7847a479abc5cee12ee95e2648c9044a89b21dc5f08d9b28995e1e77c8798af0b0d1c43d5783850e3aec16d57818d0e3f243418e4f10e149560af824524a95dfe8588d871fa95df69c98f6caef70c9c43a508990d246e43388449120a4222bbcc34110f95dde436840524b55dd67f6933f10e237bca5a8de2aee7350c77c9170aee310342d65549881e16dc75156bb83fa0e2cb5d4eb59d6a55247dd576fa546066c8d75081888e4202bb6c0d701aa427abb5c0bd00864b5abb4c86b08c21f14342849b20515646ac8887aaecf066cb0dc86f1592586a6fec83f0c4e1db440b8dfcaecb0b7c1694d35a07e4c447a58d3510d93b467e486831da133be4389641076e33bc7dd576390de2b24a745761a6aa5ce2bafc871109a34f26f6c87f093621ac24688691bda5d7ca068874aebf3f0ca0593ae9bdb37b4994975f10f65d8477a886eaec30d0c43c575f868e21faa74c87115be3fb4a74575d9d3258627cac7db1f295d6e1299384aeb337d48a05003866a400a8f1c9230e0d419e1c3838d11114996437844325953ace1aa8eb2abef21fc24d848d10d621a4afb81a510ea50347b3574b98d25d2cb0e4d818f52360283ed07d24ca3afc833570797ca2fec880910322125c1c8f152dda5ba366c602575784925d1a8b8c55922e15d564fa80df13e5492e7b3924b213540ce43583b9012e08247bc90331a2e378aba9d65b1cc95d46b2083b728715d3e436917520815d363db8839103e19b481e574b868e21f2ba4c87d28f65b0c4365747851a4e3aa7dc87710d212343d68667089253ec80557458412017c0c15743a39e3782b8fd71f0e115a561d79694a04f10e42279026ae83067c0d0900eaa6b39e4a9a52b9a572385c436573f9aaa354c93e941910d55cf643584810f8a3c2ab9dcde108224642b70d3d10cce3cba70cce191546441c73d8a7f14fa231c5525513868e544ab8ac3992e293f367e68876abdf57bc43756ad84765ab2ae3c23b2b8d4dee274937aad235a4443c50d9a5be4362900d20110d14b7e96f96e0a5af335c96b56f9a5be5be26fbc7a91bed359e6ab8d66a16b42d443757398fa65bf2b5fd6bf10f95cde1aa887ca83f0924a0f51ad88fe46b2879d0f310d5420e8418872acaf595c439547ba8f621f26e6c31b1b994fbe34693eea17b42f443c520ba41621e2700c8291c015936342964ca9cb539443b5365a6ca21c280ad01510e55c461489710ae1b3d84b8651f5815e47d2859c07f21655cd614d81a50172494aad2c8712b4a42c2b64cfc92d91588eb118876ad6f3becb5b51ef849647baa06c24d2819558e38e9562a7d3351c9f45595ab2a4fd2b99c873033640b2a7fcce319be4bc2672cce919ca4bc2923cf5d248e18fc32490acae5b0254b96906a9d733ae49e894feaa2337bc43c88691da645ac3d8866710da453c76c81892a225022b98cebb29715206a408876ae5f21f41248874ae5b0abc16a572ba29e3794360931aad9b10dcb6654fb9ae253eab94c51128115c5e3359716a47b310c91e572790d219ac6b85669906a20e44455535aa6a5bfa939d2731bc955c6a399570a47b2fc4897923d2cd14f7643c8869104239049a293dd1ed95c962f585e91f6d3dee4358411092e3deab91c15310d9500643a8249071e5002b90d26f1bc95c7e4798704a02b406448f9014ae3b199c8438eb90802110c8a7571b85c641d2b8cc07b268156d643683812b693e5e436866b0aa23e5ab8bc86d0aa24f82b8ac86f22720e547c5863520a15c4e1aa887cae2301ec863570f90d60cc4819570d9c6e40eaaeec87f052a5772b85c23d10e95c2643891fd0ba64542b83cc6118aa4ccc9d08d9b181134d60a9905699bb337466b8e9707720b3a67ecd4d1a9e3d8aa12c86b019a0ca414a887103f65094aad809719fa34d4a188de2ae0b21cc23f946eae0756fc80293f4ae03056c2b08872adff2a444368a7d200a56b2b5ac341068e5ad443c54339a8e350c6a29432adfb1ab498456fb90d21ec493755fdabfa21bab7cd6e12af9) (q (ReplayFast.packedGroup 6 0x21ec9d1884b108e590498986871eea5e7c43c914f21c643ac60894471f525ea40ea81d3039e072c75c886910d621ecb2086871eea21e48a7887f2116379443795030a3a21dca0482871f013ae65ca90ef1d7221a443594672d1e178c77e4eb990ee0a1c7bf886f1a5e44e477a836b2812468cb4790d5103e207421e926b1d71382e43f88792a06147443b9409050e382a845c87b1b76422c437578d95462a942e285cb1115422e43487b110fe21e433395031dea21dcb478287087a3dfc84591390dfa40fa9bbc8751f5221fc1a3887b06aa0d4c70a8f6910d24e8c42387f710965e7c43c8f2d26ee075411e978d10fe0d1c43d835306aa3da44348e15262621ac3438f752f3e21e48a794471f523d2c1c097171b76412c28f886ea6ef1544299886b0d0e3d7c2d78fff0b721afc9bb8de1235a116c42a93e4a747511c43f834710f614cc1a983551ed221a470a931310d61a1c7ba979f10f2453c8478fcf10ea4e8c5ca97bd1a4d4e8e9d1944710fe0d1c43d853306a60d547b488691c2a4c4c43586871eea5e7c43c914f211e3f3c43a8a091cde437c88390e3258227cc7d5970315b243ac9ca8c111f525ea40ea81d3039e072ca33968f1bd2116c71385e3201e3df482b85a51e9654d456a94e321de3bf443b93811a5d3bf66a18e651df9519e43d88791dea21ba9d1c87f039e0d1c43d853306a60d547b488691c2a21acbcf8879272a3ea40ea81cb0772389cb478ef510dd5a3e3d88ef9288a5a3c9d14eeb90f245b4b4854ed90d61a1ca768eeaae2f21b46f288212e2d33b619282dd29713a7633d865eae630a14b9850239f3a4562bdcc7ad1a3f112425d4fa99f5221ec43f834710f93ea643e8fa9017a02e47b3887e9f535e7c43a8fa9172a347c434887f10fa0d4c1aa9395068e511cbdc886b0d0e4c4c7ba979f10f2073c0e98d8b229e3ea40ea81cb1f9e0dacbda8f1310e23814297852920463a746f284111ece1acc67694670cce21baa33d46710d21ec473293a32a6e4d9c7a1546790ee527489c931128cd347ebde8d269f534c4c0e781d32f3e5ea45f894472f7221e443e886910fe0d1c1a98355272a21ac3438f7518d2362c8a78ba910ea4b044f98a091f523f3c1c797b51e262a44a9a8529204637942c28aa51cde437c88390e313e621a49608fab2e062b6487592d121de535c87a8ae1280a51949ec8bb5179254146088c4f10f23d4c6218c89219e2ec45ce97ab14fe347c438887910424e0268fc8772d6220fc4374fa990d25ee44359313039e074c0ea979f2f522fc4a23887910fa21fc1a3835306aa4e543438f751b16453c7d4931b2c8221d40e58d1f047a415c7a5886f2342517489c8f1f10ed347e989886910f2304468f886f1dea416268fc87d068e511c4358687262621a47ba8879229e4c6cb208875141239bc86f910721c627cc9608fab2e062b6487595e115aa538c8778d2e9a4f21a4436866b10f25ddc437574d90aa5d32697cc8910f2453c43e8347189e0d4c1aa8c691ea6511c5f88c43262621bcb44950328ca21dc5f093d91b360a1ca108f7f2ec644e4a0497a721aa415c6808d2f1a4e347c68381c29f534c6cb208c11189e21d45048e6f21be441c87189f310d621a49608fab2e062b64875868718d221e47a98c431e16406c6ad8fa91e263f3c2d2858b152254d45528ad529c61ec4804886d14fe566cafe946521da3224bde8b9527b221bc56486672dca57bc43b8be11b365082bded7bd10f9362e434886b26261384bce886ea7bb21a433388790a3e3b4c41093dd087a1ab46c58de0a7db5904afa550390d21eb443c866722d61124937883f229e540ca0497a727d95eeebdd887ca15f2fe491e504f9a4e347c82750559eda5e726c5c8690f6221e476991750cd6402428a8d8b20aa35fc85757bd847a521abddc38f047a51eabdcc87d019203147b3887eaf6f08f4a3e57b5a4c25ece8a79590a70321e4a4e886f22724e026dccdb910d53e4e75d821920c1408e29988711eba408c8a78f932c824c6aa7dc34710fd5d4e43b886f10d25d4ca7d563590d6453cad79634a93f074ca4f8e14af63356c7bd57af8e423bf2708c6dd1c21416633387b10aa2147c2028ed32dbe41cc21e92450d66498a6e5c87b0d8252a46e58e3e9a4f34946939058af3b199cbce5799af3221b2bb4c86b08c21a14bb44d0b8cce4992939cde523be116430f5769aed21f146c89272af5b14a4b0750558a4a4152b8bd71710d95d866f08ef92ec1374e3598de4a60f49146f292eb8a365b7aa8fc5a50b3e51caa5ec10901f6282c50f92b8af535ea443750978e964c6abd4d7a910f9537681f890f20954e463cc892f0f2d5ea6bd4887f0bba176c326931306aa0d4c9ca8e151ed221ac43487c52f0d5e9628f8576af0f1ec4bc357a9af5221a405e80b910fa3d9c43f57a9a626199cbd4887d10fe0d541a98e1510d65e6cbd2864f27221c94a6e53918c9e44b443557a590fa21fc1aa83531c2a21acbcd8f69068e5ea4bd294472f3e21e40ea931327221ec484b5391a72252f4a8f886b0f8a190c8e0885710aa21ec43e866710f21de49aa878525d621ac7e793072c1d4bae82b92eb1e9647441fd914f2f4e421c3819473106e374c935551f90d621ec43c951f0f6250caa8fcde10d864c0aa5ec87927225e6c3e2945f297a4d52975c87d20ae) (ReplayFast.packedGroup 6 0x38dc98492ee9a7721f402d887b235e21cc69d8d2d09362b7c66986831e06511c53f886d06825aa48bd887910d245bcb8f93ef21ee38dc8c0959109a21f0440394f3202621547f39709295d460643488730d0621ec53f886d2b22202cac08ed71fb62a448c0840f0b2e48fca8d94aeade75434b7952c3849a21f287bcd3b2076344c1c792f12b5b2a44ad6571f94fe21b47e7934b20ae0e047a5971f19fa1c4491f958115fe3b5c5748fdb15a62a4456585992a354606434887b2b22202c4068f6d10e6126c8c084df229e43dc57b8aff15d22b4cb7d8acaa8ab4d745648ad2a92b451cb0d521b86da21f2903c87b207a21b49fa8e6f1cf2282c4fa89f3240e486ca4a8d2d1a3639e44f981a528aa21f2a4ac8751a5a21bc1cd839d1a364a8cb2b970510fa157c2ae83412d5221e46f48d090f8a1deca4a521ba7ea39bc50584d11a5a346c73c89f326721a3c299839b073a29fc73d886d254621cc90d96132c8a5dbc54891511faa07d4085820510de0b5454c86210c4e212cadf8aa3154a53fc67281950b964b0c6ff87c11115481e69693f51cf227cc436920710fa4fd473c89f3207a21b47ca940d10e93e561a0887927ea39e44fa8e6f141611fc6968d1b0d1e21ec781839b073a511c53f8e7b10da4a8c6ef8fc3228e21bc6f48d092e0a59648a991af0cce3bd47bc855f22fa569c71b8875213a1de4732885710aa21dcb7392f12b7e2a6454885970b325eecac895af229e137c6ba90f70fb23e52903c8731f8621d4a06887ca92b0b3cbb2ce3721555156b548874a07b40f47378a09066221d2925ca992b7d4d6e4388ae103564d6a81ed3f529d240f49fa8ac91a3634b44378ad3249651541ce976510fa0d1c1a0887b10f23bd443b8ddf1bce3bec73287a91e9e466417c82f71af621d281ed5e1066221d2a76ca0910d62034405914f28323dd4a76549186da4042a76c9f52571340621e8ec2a30721a443788771cca5402bb2d765230634044368d1b1a5a21bc9fa8ac915a6492c6ef94e928aa0e6c1cc839d288e0d7c43e8f4b068e45ec43a900f29d9460e43c834110f95d9643d834710f954beae294652ece2c2aa76c87d1dea21b40208de71df629fc82b94ed252a49d4b598b0b05f621ac504957d26ba45a4a978fcf1bea5d9443a94f926aa0e3ca0c8f4f0f62383aa97d52f1fb62a441c78874aa5f21b476b8e892b024bc44fa97552a5e5c6c86a91831d3545a60da81ad15c24d6e57a935aa9db099443a4d0190da346c696886f27ea2b24569924b1bbe53a4a2a8efb1e060e6c1ce9447254621f41a390c510f621e48bd94dd10163404405880d10de3bec53f890910ae2154a76824d10e953b6a76933910d628243439419257258d48b489f51e525242680cd0110f220ec33487af207934066808e01292a212c4388ae103362ba4585957d15fe2bd477081ad2eca5dd2680c86d218a21e41a3887b1a363bec53f8d012d5221d2680c80b101a4a8c4358a090d0e126ca0c92b92c6a454cb4b94f6aecb34c4bb254ed9df621b493a8f4710ea49dc4358f151b715376a6e8878a49706940d0935d2c5953a64378ac92d1255f4a74819b1615515668d886d10e62c34abe976727ea39bc73c8a0b141227cc0889644aaef55dc438504fa88e0d1c98d5301a60221ca83ed72f22ed462634191889e6b21dc79a87b920f94a1603d906aa1771c8c14a90b89f2733a46718f92a2f30b64169917921764a1443551799df645e44384d879b0e3644785553daa7a21a29bbc1f103fa2222a0dd41b10f136f67e7947c9e7321cc3438f389c1721dc38c8f349f530cfc43f568f8d7a1aa4a5053a395da2c0aa14c5272851484e4fa8e7921be2a4454c970310d22bfcafe9213296a57ac7074d1990f621fc1a3887c9f8321ac3478fc09a23344468c82d4a76f362cbd4887b276e0edc43f53b79df621ec43a822728a64edc43e4e4599e640ea9dbc87506964edc8078cf31c89490e92190249b1721f443f835506a638547b48d8b10fe0d541a98e151ed221a443593130d0e3dd4bcf8879068e21eca2381d503a6072c8a793a310e20ee4b478fa91bca382c4374fa990fe0d541a98e15141239bc86f910721c63da4434886b258227cc7d5970315b243ac9d192d115c25a3caf0940528ca43b443697a910e20d1c43d93130d0e3dd4bcf8879229e31a49ca8c11288e3ea45f881d503a6072c6df86bf1b7636f46018bbf175243d49bb8381209e45f4a2a8de92495413e43f835506a638547b4886910d64e8cb478fa9068e21ec43a8dbb0d7e36fc43697a910e20ee498986871eea5e7c43c914f288e07540e981cf03960e04bdd97bd209e3f3ca76841128aa426c86a8d0110ee5224903886ea6ef21ec6448c43172a4f645da8bc92a0a43ec881961d274230245fc950917c2540c43754559b7636fc43f83b910d221e489c8f7f293a515443b961510dd5a3e43f93a310e20d541a98e151ed221a4435834710f64c4c3438f752f3e21e48a79395288e3ea40ea81d3039e072cb474f8fa7023e3c43b568f90d221e47698821270221dc21f8f8f0a2a5a3a9d1c87f06a60d547b488691c2a4c4c43586871eea3ea4bcf88790f624e8c2a884050cd620849bb8f0d260d4e8e43a887f06aa0d4c70a8a091cde437c8838f6910d221ac96089f31f565c0c56c95e115aa538c9ca87b1068e)))) (q (q (ReplayFast.packedGroup 6 0xd0443e55bd90fa21acade8e2910da503443a4e9f90e22b840cd8ac916163a7a7c3d5d32af956f6714887d2b7a093443a55bd941639bc9fa886b14fe21b4a7489f31c2e21a450f8a210a0221bc7148de72ece3bd4a238d1b2b7a3f6c54884fb10fa0d048a78f871bc210f443a88690cce39bc53f95bd1fb62a4402c886d02a227cc1c790571d863d2c20494dd20c61acca5e96b9270940f68a78df51bca14a4a7c8f1305be4c927c3d14f02a2334c7c3838f10e93e1e43a900f20ae3d2c35694dc9c5338a47c38e7913e627d47378a09141621bc81e8d2d07360e641ce944714fe39ec43692a308fe199c43e834706820d4c7b3887b10f23f0c8a394951bd23414684887124ca59b48d7856122fa3c5492b95bf15322a44afd9591229e21d4bdd932327d21ec4356840110ee427c38091431e965bba7c3c873034a3d9c43e4e29a7ea52541a9887cabf738dcafd8874a4af21ec91590f9229e1afcac84f158b3215fc5488aa5249540f6437887d068e0d041a98f6710f621e47e18de910e63bd477c4d2d9a3634b481e887d068e0d0443d88791e2a21f481e8f6110da057c92b916f10e9495e81e8f0327ea53a4bb39257161655f44368e2900823c0c92b93f510fa057c1a08879068e21ec7b09447254621bc5648ef515a63e1c43d8ef514fe21b495186db1df221d4994805b00ba21ac5488fdb2b513e1e93a96b3262621ac3438a0910d621e443e8f611e0629fc77c88751f0e3f6c548838f20ae38847a594dd10162034ad892b913ea51bcb2b8f6d0efe165c80d4f159bbe3f0c4378de910e63bd477c4f8790d621b4ad4ced71d1246144fa8aff28de2ba43c2950d15c138a6781925710fa0d041a3887b288e4a8c43788690cce21e477a8e289a034d745648ad29c5338a477c86e91a0138a643487b1091a21e4a3794dd10aa215cb16cf572e39495e43e834110f20d1c43d886f1dea074c436815f039a3d8492b887d10da057c7b08a7f00824a54b16929f10e958b643e834110f20d1c43d886f03a6066c43881c91da2334c7b0839b073a511c951886b2ede454c43a92d715223f6c76b922b21f2453c6fa94dd2c5a3d2c1328e28a4af21a4af0925710ea016c9a384091a023be2965ce8f25955d9e4398b0d2ece55f281ed03d068e21f281ed03d1a5a3c0c1cd839d1a36511c53f886d254621ecad4886b141239bc9fa94e92bc2525466980411f0e066c9b0976f03ca3da443788711e2a34e48a98cf7252a21f41a0920715223f6cb168ed69f0f34b4ad48a091cde4fd4a4a94e914fe21ac81e8f0307360e744368873161655f47c394551a6234dc43a92c300ba09c41c7887ca8ab282473793f528aa2b24569916910de21b40a8935b10de21b40a888732bc20104435887b07360e74a2392a3036606c4b78887508c22134961939b286e4c4c31187c521e65da42d29674ade321b40a8886b1412379c53f82cf05aa38dcb7888731e06511c9ba82e3257221dc4fa96570aba3994b7956f1a28221f4b78838f10e95bc60c1805d10e94d6e570935b15d22bfc57a8ee1296a06a48a08de300a2060c43e838f10e95156a2a886e9f0f2a447ed8ed71d122a8c55294ff19ca27d47c3886b08fe1a1c6738d391fbe5bc48e04f87ab024bc443a88731bce21ec1cd839d288e4a8c43e834110f2202c7c392a30d8221bc77a979b29413e1e6898e371f0e21c443795910afe595a903d39b10e958b643c887b24564bc48a78d1329ba38dc7a595911f9e38a27c3c39b073a565c7c3886f10ee0bc477a8e652c2952567e194952c5956a66968d1b10da56a443d903d1a5a0e6c1ce8d1b14fe21b4951920729d234ec0cd81a51f864d8470a97672afa2c3434181c9039a486c6fa8d39235e3bbc5058d5b08b239bc81890f900b256b290dcd2d1c2a21ec2998f03288e33dc90d91af109a21f45058341270a425443c521b8d0621bc43d944710da21f41a0887924360e047a594dd10164e1450591530936453c6ba96fb0f661ec402092750202419290dc86f10f63bd467f8de710da486c022804119d621a492c87b123061234333870720e65b9c82b91a9229e378c7e795911be64e2a69dd20729d240f4585957d1a76282c69694951a36511c43e834110f248941268874a44b21d44368cd310f621f48bd8e6f1e0629fc02d96a910d227ccade8e171fb6288450f9375152213ec280838f229e48948a0971f03665d12b8fcadf2e3e3dccac855a990e20684ad488711a5a451c81e8d311a6e21d4961805b1d9156a673093f51cf227cc43e96a910e93986438819b161655f4564886f228e2b844368ad315d24d6cae98aff15ea3b84a5a81a91bc6013c53f886d1cc23f6c54881510312060c43e838f10e9395643d944714fe21b499c886913e621f473c8e1706823f6c50588791522595c40585930b323c4a7d6d2c310e9398673c89f310ea503443e521ba0c6016c43a4cf79a5a21b46788cf724364044976835d1ca604ec7308fad06b6395492a95a89a7334c469c82d8a70b39bc53f886d2b023b5c7ed8a91270a21a44f98e1726ea5754ae48fa09a7734b4a4a8de719a621cc43d8f0307360e7468d944710da4a8c43a805b258634ec0d981b1036a21bc43e83412d5245ec43c886922de3bd4a8d93091cca21dc9aa8a7f10da3de4b7392f11dae3f6c548838f2d554c26a8696f322fa) (q (ReplayFast.packedGroup 6 0x4edc43d968928ca4f6c5da8bc9182231a4644944717e207540e5950510425a6ca81886ead37310cb4d55e1a5825eaa787c68714fa29fc2b285690aa23a8c2618f0ea9e72b2486b549fa93e21bab18c8692c6253cc6bf549fa93e29fc73d910710fe21f41a983551ed227cc73c93f515b23854af08ad529c6438c875886b272a30441c7886d1912511cbcf8879276e21ec7a98c4f18865ea45f881d503a6072c0e793132a0621dc5f08d9b2d1251948768c692f762e549ec94211a5e5d8aa4fc87d2f3e21e4a4f93b710f63cb443f94471b164c4c1a983551ed23854434886b0cd64d14261977310de174c9ee549f90fe527c5048e6f21be441c871938127ea2b6487592d110da21acbd488712f3e4edc43d81d503a6072c0e7887d2f760e3c1a98355172a4e547b490ef182257844378d2f90fe0ee4989916b2df634ba9c0c87f293e21ac43894472f3e21e49db887b03a64c4c43e835306aa5b0c4108f6910ee21a49c0866b101a202c7b69344a8a70ee4a294e4587264fea688c871011e3444828549f90e25ea466e949ea8a70a1cacb569b90ee2f846cd969aaedb3854435979f10f21adc81f952b1b164c4c7b488692eda1f043e394f2aedb21a443c87b70d6e458c6bf91cd1bc94ede6c58efb2f52089c9db976d06c6514c43f8e4506a233eabb6c361276d39161a7887e99f73bec6ef8cfb1c89470666e9146a9431b0ca5054ed941621ac434927d1c1d3eb60f383832119346e1438ddf1f865c62878d0f117522ed2a74d1fd29d2222a7efcac92dd159ae43d884d2cd649ca677cebb066233baa74c8471f4933be299931919de356c16a94e905ad33be8a88cef0c4a5b9c7ef54e99c6e5d42a5ec7c12e1156f6143936b2a0155e66ef8e972af133761988097044a3372b2cce791fb5359e3338449107e359aae1c48d2b853c5653f8e7b27ea3c54b2c52cfa59e38d299ad3d921ea2ed479193349c5338a443d834710f934b643b8e652a0138a67148d2d07320e74a238a7f10da4a8cade94bd141239bc9fa94e92ece5784343849b008221bc68d976f0f8a21f41a3834102be21e47d694ed141239bc53f8fcf10ea0e3c5488fdb1d123b5c4fa8aa51b4615e4b2b54eda0ae3d2c843887529da47047ed8a9127365db450f8e1713ea5d546c34d1b90de56f4a5e8a091cde4fd4bb3868729d238a46968399073a4a8c68d819b03a6454c9618cd710da334c9b0887d06da21b4af08041141239bca238a7f06823d2c84390f91dae3f6c9038a90a5874b0caf08cd710da334c9b08041267a28247378de714fe4a540c08a911fb63b5c87c8df510fa0d0443c8ef52ad9346e437886d1c5252f45048e6f27ea53a4af080412b7a5d9c24d8a7f1bce334c696839b07320e7468d944725462c2c43e957d0682057c43c8ef51a022b2456991692eea21e477a849b2bc237d47bc8efb2d8e3994a7691fb274a415abbad2c32ada0dac1bf838106ea3d2c84395812b623b5c70b8fdb13ea2a4433397050f625dd441f8e6529da1adc22493f7241642b43bf9066aeeb057c020887726420b8c17082dd2eea452c74f81b32d5633cc9034d01941239bc9fa8d009b0f036484f51c19d123b5c4fa91c121f1419e6ca8dc8aadb415c53f886d1af221dc9908dcd05c60b8416e92f11dae3f6cab68a90a5874b0c43a556daada419a6bcce651af153b643c883f0d0e282453f886d1e961adca6e939329da50646c38f291c2e5a5c85656c799d2338cb638876a10f21e4359880b29b952f671494bd019221cc058887d068221e443495bd020a04249e98cd71a3640346f3839b073a4a8c3d8886f1dea5c1484384d10f8a1dec16791cf2ec9421e84393552f364faa843ce29297a02c443490870802032443989f31cf24fd4a74887d068221e4ade8cf9021204141a3957110de45ac8a792a30cce3bd43d880fd143e33ec66b839b073a346c16782d51ef238dc730843d22da3eccb738ebb25e237cc76b8e551ed939861a08879068e38a466b8de7288e378473086ad2b225ae4a6e5087ab7a38a4a5e80c90162042408289f31cf24fd4a74887310fa0d1c1a088792ae221a43d8908710de56f471494bd019221cc34393d3016221a43d895e31e4e511c43e834110f2335c68d900d19f233ec6f38ef524de199c8a78ed9087a3be46f0879d0d5a36dca6e96b9207955c64f98e7910d221cc1cd839d288e29fc9518def29fe3b5c7ed8a9110de45acb2b914f0b32164cab856b99e96461aa5ece2910da52f4b5c9477073a38a4ade96b9297a379c4368687093621f41a0815f10f24454831927510d21ec420488752bc6421c79396d510de3bd49378667262e3b6443b843d1df23784bca86bf0d8637946f9904cadab56f424d8e29297a21b4a23887d02be33fcb5c927510d21ec4831840913e639e49fa95e30d0e0d04a748a7f1e4e40f47e788271052415c7a5817115463b5c7ed8a910b1e5b54271907b0e2e4d2ab6ac86910f221bc8d18667106e20ecb6a547790e65d9c94a947727e9421e434849b0992421c333886eabc721a426290870cce21ba81ed5bd10fa0d0443c89f31cf24fd443487b1068e126c3438f27207a49bc437503d87360e74a23886f229e4c5cac8887710e23a7c81e95e2af2b5e547f256b980b621d288ac15f008a445443a54bd9c52334c68d8875201e21f2aded5bd10f2) (ReplayFast.packedGroup 6 0x4b169628d691d454b8637386f31e9d357e6af92e09fbb4dd4aea8fdd1f4141f6184907caf0733a4bc155b390d6017cad94cfb90e645f4b2b554b907e552a9c0c7c51e9d4d1624d8f38a22f3fe40249040af470d1c43f5039a072242480e543da87a5e8aa79c86b08221a1c8e24e9d8ba6198474e554790de111caa34cfd90d21014839558b90e2174c3429152a69f4d3c43d5553a39a4fcaa00c86b10ea500402f95b3044a40329b5d36b10fd57869e9848d1d9d564643f82951efd5e4e6f085132f25446e66a8cd91ece21faa85d50b1752446a722c20b1c894e6618f81ed273136ee1989578a8931574a2451b5a86a21ea6d7c86b1b5e46d46f24f8f90d61f147e054919bbe0114760516f90da45bc9fa4cf190da057c6789490af135e24823538d8d66424c3b782e510ed4c4643c85152622375e3568de0ae532034b944da19a4e35eaa10c86908863b4a787c533274d3dae434848d262d54a63f79528a4db49b47b5579790d2139433797969cd74a8cb2b886ea8bb092443a53bd90f2145c8b350978e9a425ab89d6c32e263a3443b574f90da351c6a1882107fa5d3a817d3d10cca40ba9eec32d019a0a3417e54439aae510abb6cc010ed6300a90fd21f2ca15a6e5d4887521e243d4aaf93d8af07338c1119782aa671a1c42b88492a655b661c296d8aa6720a4a995431816621c40fd819b25de025c1dc8331044650c4688969b1bc558be43b962f23f5405e1069016ad37048c02b811eaa07540c53f867110dd4b5e6ef900f00824b5a697ca911a5d58be7818f5a9a5f2a6497895be9e331b74a224d3390ea5004124832d00be34cc78c5503aa0621fa81dc875044a40eab34c15b1e49540eaca95032cd221d2bb1d17b20ad40267e190ccacd321f41a9886d1cf227cc43e8e6f14125034437866710e602cc7e190cca077091c81d55038ce221bab18ca91200a492abcfd6e92b89362e56496e8a89b21a4246953caf675ecc43d53b7a34e453aa4fc1f52bad54d6a9a90dc9a4f21fc693887f10fa0d4c1aa949f0f5a4edc43d944d104e3da470a886b1b161f043e394472f3e21e40ea81cb26265d34b18950310f21adc98896692011540e43d950310dd349e43480bd01723d9c43e566989ca59a2a4fd49f15223864871887f10fa0d4c1aa8f6913e639e486f8e15141221ac9608fab2e062b64875953515aa538c9ca8ba9182231a464493b72f522fc4bcf8be12d1251948768d272f3e5ea45f893b7191231a443f887d06a60d549ca8c111c2a21aca4f8a911c323da44f98e7921be28249608fab2e062b64a9a8ad529c65a24a3290e321d643b4958944d1f9e21ec43c81d503a6072c0e793131fde2e544378ef52ec641646974d279a4e43d45ca8f2327b258bcb4d4d2790fe21f41a98355289a3f3c7b4979f047a51f469352b197c22ea4958544da93e2a4470c90e310fe21f41a983551ed227cc73c90df1c2a282443592c11f565c0c56c90eb2a6a2b54a718d8b272a2ea43438c1118d23224a2393b72f522fc4bcf9313289a193c32088550eee1decbb68d8b10fe21f41a98355289a1ddc42a86410c9e527c7b48e15141221aca2393b710f65e7c98993dd10de1f043e392c113e62a4443c84492dca35c49de84c328ba39ac7878ae121b14f7643f887d06a60d546c5944d0efe1934a4f8a911ed227cc73c90df1c2a282443592c11f565c0ca9a9447276e21ec77d97a92f3e4c4c43b9689288a21bcbb193dd14fe5084a7f8ce528a55db6bb687c10f8e21ec43c916310de1124b728d71277a130ca2e8ea31b42375c6f2926b0d6a1db4b0a576d97c25a24a3290ed25634f6c8788bb51e464ac4b4d544d8f6221bc333931303a65e7c9db9447293e21fc43e835306aa3da470a886b1412362c3e387c12f5221e44f992c12a6a39e486f8fab2e065a24a26976d271a21dc5488efb234a3e3c33391a510f621e4b7d914e9f1f53747c794ff19ca43e4a298dbb2b213e3ea108a7f0aa2147cb268f8f10e1508656495eeab235644438538d90f621e43d6886f0cce4e3422496e5277a5172bb6d49f15223864871887f10fa0d4c1aa8f6913e639e486f8e15141221ac9608fab2e062b64875953515aa538cbd4979f10f24edc43d93952d1251948768ba9182231a4644944717e24f6c8788bb525625414b4d976d107e21baa26d49f15223864871887f10fa0d4c1aa8f6913e639e486f8e15141221ac9608fab2e062b64875953515aa538c98997a92f3e21e49db887b272a5a24a3290ed175230446348c89288e3d4c6278c4317e207540e5944d10fa3d2ca4f8a9110fe0d4c1aa8f6913e639e486f8e15141221ac9608fab2e0654d498997a92f3e21e49db887b2d12362c3e087c7288e3bec0ea81cb047a415ca108821103a207c53f95e110f6540c43755e190ee57845518aa529fe33942e294531e0a222c43888472aa551365ca882127b243c4a268b9527b22ed453f886d13e621ecac5950310dd5136a26950310dd562e6448be11e465a6c5e48bbd177e535cac58cfd2b0221bca799116a843527c5488e1921c621fc43e835306aa3da44f98e7921be3854504886b25823eacb818ad921d654d456a94e32d12519487693db21e23fbc43f887d06a60d549ca8e1510d62ea4a4f8a911c323da44f98e7921be28249608fab2e062b64a9a8ad529c64c4cbd4979f10f2))) (q (ReplayFast.packedGroup 6 0x5c74434568fad1e378296fd2df2f555d7ebaf887a9b07360c923568d82d65a32bb1d76310f951262ed9448a43f334c90f5793aab25e4a988d311281153bea778872a807500cb9d55efa5be57baabad57510dd5a267b3887eaa97552c43b5345a68a21ca979c24925e55bfe124887cae531f54b9456d9adb221f2735c19b1cd5383e1a0887caf6f5edc43e55fb8d8657eaae1d5c310e541f6142907caf3b5e744345003840a400a997c83b265d5dae11f976aaee73514bb9571985125c6296ad2d510e539b6736887c9b8b0324122816f19fd55b643f83b903420a6c7bf501b9e8e3f24087901aa22f3f246ad810b204949b693688689f5b0c5c7d64f9384463e4aa21cd4f288542b68568d2710e942b6856886d14fa39ec88391172c6255b456c8dc5215a445c70786412dfe21f41a0887eadff21b453e8e7b2c6221e4bbb89f51cf25bfcb444dc59b8a2b24b74511790fa059c88b91e710e9445e8568e0f10fa059c43686410c9e21fc43c851f1042445ca0e887d10ea08f49cd9712a83b21d44368879104221f40b3864d0c82193c11e8f37283a0e3c9cd94471ece21ec43b9057213e44e4437851f23d64edc824509f863201ec12b909ea15b42b40f280491c1e1934320864f0c8621fc43e93f51dc621f411e88749dc74adca3e8ee310f6511c1a08fcf1c8e421c43c95bb0a3e21dc965819b295621ac7ff8e8f1d2a5272965c87b10e2483c9658de4a7eb21f48568a911c3221fc53f8e7b15324fd47378a0929564d846c5887f10fa39bcb85887d141252ac50592b710f60d541a9958b10ea56e4b9a96a89b1756fc56c8d8b2c3637129face0f10fa056c0f2930d21aa29fc8568a911c320124326864f0c8621fc9fa8fdb2ada2b645648ad32dd243b46e2952f2c365a24a558ed71d1221ac8c289f51e322bfc5748ae12e164adca3e887b288e0d541a083531f9e554443c8e231a5a3d1c9739220ab2b5e6cbb050adaf7621d2707ce0f215a5eec43a50ada15a27d473c90df220e29f4aca956d22d242b44fa8e7921be441c53e959515b255b443686652e06383c43f96c72546174c2ee85db0c8e192c4388ae125a23714a589041294650128b4c86b141649f495c91692d123712a02c9f51cf229f4aca8ae1280a21c40fc886d0cca3be443a879927221e5c77d936b077250c46888a092572288450f8ebd02625e84a6450418df61be482054a390fa52c40fc92a30182528c9fc8ac910f23b8c79993cf15a621ec37a8ae928362bfc2f38af6ad8f21b4343849b23155c0e85689f52e0642b44fa8e792d8e4fd433285511d995b1e58590ad13ea39e486f91072ada2b64a3195c515925ba2b81cb0b1cf2437c883886b1416481c93e97032ada5b1ca3185d32b8a45a495c912914fd383e85689f51cf2437c8838a9115325c0cab68ad91c1e42b44fa8e7921be441c5488a992e0655b443f921310d653b48b48ad51b8a4d74afe9229295621f2707cb0b28c6571456496e8a4532a444368a7d200a48a2909d0ad13ea39e486f910715222a64b818ad92ada2b2456996e91b8a586cb4496ff242621fca55887ca42728249098e0f15d24dd4b9f8ae12b725decae98ed6aef719942a89626aba729fc7ed522990d6282c93e8e58a15b21fc43e90ad10da1014924834110f142b624690ad10fe21f433392292ba648a424686672ef6174c8c4577b90fe42b443e977b091a21d46939567141239bc86f9107245221c45708d01033644ecb1892e91e322b6496885dd0bb6522c6e294471df24c146da94b12686520c43b8e1b2939574e43594ab10e2174c8c4522990fa42b443f8a7f1cf6441c91488751a4e559c5048e6f27ea55b456c95d310fe42b443e9229091a21d46939567141239bc9fa815b068e21ec11e804903ca3ddc53f83810ba61a148689187068221e4b108d2f033644ec1dc81e11ebe34ac0fe81b7289234b4b6c8dcd050e5552697ce7b220e2b64ab6943f2c363712ae9c87115c24b440cd913b1b8a2a447ed95d315d22b24569512da6aa44b2aaace032645559e0ad834710f608f41c094ab2ad221c42e98685230e0d041a98f6710f25a2c6818fc302163d7c71794491a5948a653f8e7b220e21f4856887f10d6282ca558e6f10e22b7c9b093f52452586c6e2577ba15a21f443f82432ef6559a8a5c551248a5e92833c6db0e4a5ce2856c48d161621fc8569067141639bc86f91072ada2b64a3195c515925ba2833cb0b2c065b1c8838e7b20ce29fab63d56d2d8d42b633390ad0cce580c438906710da29fc9fa8e7b2c02404c737855d0abe1774504887d229621f4aaa8efb260a4dac9aa8e65263221dc43a82e305be5eec697514baf0e452ca2f50ad941639bc86f93f52c621544b1490ad10e1452e18682a1048645da833c5512c015e4643686652f215e7e875979ead8f518cb6395c4acd30794b3450adab9e21d29d2d5c528c55e7ebcf9462ad8f2b6496857759cde437a8b4cad915aa538aa1fc87115be3fb49d14ee19dc253fca1f97a09a03438c8758ac915ad5cf66ad84e92e7955b68718ad921d548a656c8aed2451481e4358a0b24fa3eaa9b0cadf10e2438c87490eb1fda2b2c56b5789af1221b2b91d6c32e45357e3db83fb1a1d435e86b8d5ea5871ec42469390a1434284436576387025d8a6c3c88b23fa428abaac40f1d45385e99486c3270d) (q (ReplayFast.packedGroup 6 0x21dc14387b1071e168c8aa887b068221e41dc86670336511cb0d8d0d227635fc8d294a1229e3d2c4108923294a426c9c98355201e43546f28f551bea01e468291410812416a686c8790cce21b420288210a3e52ec69c8d6d1a1a53f2a1bc8750b46199cad98d270b2e40e2a5ec4cd29795bc6a858be4a6b72a64b984d3790da4aec28f8e689a6321c4426918ea943421ca6f8443234541566aa9054ad1b47f4ad256fd8db61c94b7e53ab9ade4eaa811c8790f6255bc6f286b32046421aab7cd6f2add474e43d884d0ba6168c8c791d310fa21e4333968d10ea52841c787b1294a511c8438de51ade10043818ef51df15ea60cd97a92275515642a88570f621234b164cf7ae225aa269ccd4f1aa6468a710c58d0b2e473aa50d7bb2576511c6a58d470d5a1b6ca505313a62611fcad952e995c24ba299accef2736571499a5749ae9221f2ad4ce6f1cf22824b8889f2addf116c8a85257ab9a3fb48f45385ac82586a97ec86d0b1a4bf2ae6d59d2b995d76acc91189b53596c6d4975c9fcb1bf498b534bab6e590ab43c8790d6e5a1a83dc7b1091a21e49f586b7107e1c649d6904d9d5a511c9c956d5abe255727d9d5b72b12535c7d951159f723a12ae6cae115d25734a325477860a08ecb49503dac7e5422770d4691dc23f6a793cb9d2e0d4ba6ace92e8abc75674b0b56b99a165eca6b6cd6d1ad2411272ad3931d595d261c797489f673e847c85707a3ce528a68fc7b71a3d37266c98dc8a1e343c4b8355cd95925662b83c87717c25c1abccd79910d949963338ac924ca2b4ca1596632b9939861a3887caf33147cbcc5571868221f267cd36b0f3a0a5443f57b98f5a123433397b91ed54fae6b58d691a3d513602490d328995d961979596aadb21fcab68f66a39f147cb6f4d9d9ad63672ba5d0fd1812440c9d0974aad2f4d8cafe4f29868e21fa679d4471e255aaea238d34a8bf10f470f4d2b961a349c58552d9941639bc5648ad315d221bc43590d91d0a5754aed4d459a8a351c96c4d2fae264b8e5488a0910d227cc96092e3218156161a083472b0a21e2b2ec28d060a5972868c5b71fc15ee609297b89b6b17ac2f6912aaa13594c9579508a5d32ba47ed56c5a96a381a9f0c86d10424f8492296c51bc934067f48bf117e9559e439849b2ac1574e7e4868320a15deea1f8acb2dd148a65ce973a9a3f199c68f4e959e8e3a52685cd0b10dd57f66f093550d864c0a9aec86d248a37942019788a9db0b4446e82d6a4273f243418ecea25321ac1008e089a230694969542590e2066c435942503f60ca46885055a0aa21a2682c8691d7e3414b708ed8a7f32e7c7da54c9860a44f2bd0c7b3060a1e7275ed6c323de21b2857cbe117e23ed483f9509215d5c0686e959926ea56e26d3cda72e0221b2860d59d154a2a8c4358a0921824292703ce0710e950c68209504a80b39e4b188a7ea8db089c1de833128d95c4e5489712a9475424820cba9176152c686e94c2ad8f5dac6ef4e4f90d6016c7275703868221fa8b4cef925cf49046f05551a7a219947974e899f921a1c767542387720a5416a55dd90fe0ee4aee550782de4a3a852d59d253239f2853d0a70b3a4292712c51f1c495e6643688212f3159f681291c52cf939e673c95bf2a0e508cb2c4ed7ae7e435a7edcac910de51a4abe8fed15c25662b0dd1391efd555e6f2914f2aad52ee43c86b32975362e4358a0925824b8ab98d5bf1c6639ba671c32719c6088cb9853618f821e943d04d23ab3238cc86e52f990d6082497c55b5ab6a348c9864e9580be169a747cef92585455e3b1966122ad583e2af960e9f3f111c6c487a92a955e4643688212f214b6696c866b1f3d410e821886c99df5eac9684f1590e6157cab052cb8ce25dda723c3fd24b53656b2c9598a02f0cd480b4d8d9b1a3654a44579187fa5e42726c05f1c99507635b87a90e114ff624393fc9fab21c43418fd4a76f21bc224883f2a894fd657491e8a15b42b443f8b0b10ea21f49fa8a9121c64edca0e8a7f1cf62a6472397132b7e541c5058a0915462a94a7f8ce5243248ac8c29659281a27d49658f190d0e21f4a1a887b0ba614cca8d8f150aba383c1aa88792cd634b47468ceea5972b8487494632b8a4e8c56491069c8f42b49fa8a911616491c564979e9dc73bd4696541da7ea2a4487190ad16164674a0e93f5215a4674438866510fe21d443e8a91276e58c4b8990df141628244fa9345281a176c7718f191a5a5c447b34ee39c1e21e2a0ed24728394ede585886d14fa46748028e7b24964e6a9fac875215a5eec43693f510fa21fc43a97bb14fa4edc7378a09226e08f41c7974910ee5c447b353f5a33a21c2737ce6f2b7e541ca119654a76f21d4bdd8a7d1cf642b458597ab15925e7a84fc0bb1ecd5c4ebba8a992a0e58c453f9654a92f21dc35b883f292e5402bcfd0e52f3d4e9674097ab21d650fc9d2539b9d025eaca0ed0eb25a24e92a96d52d10d95ed6bda887a9f575dd47d5550997965422b21cbcb2c8554165e59504a1e32f24b2153dba7b643c28f3d3db176d4f669ec90f0ae774f645db546596025192abecb012af9386670c8ad6a48f386456c50e39c32438a883d10715ad5eae8838ad89d03441c87152b9a5723a0286ed2b921b939f695c8ad49cf339e473e50df9cf2437a737ce6f1cf9416682c8868ae3b) (ReplayFast.packedGroup 6 0x2b7c8748d6110ee45844348a7f1cf25eaca1f835306aa57f41a08c43288e21dc1438d9b175221d443885d318222f8443d958b0d0a5ee449197bb270a2e54a6b90ef21ea3c8c87d910310ea5eec5ca8c6910ee366c5d488711fda2b7c5f08c892c3a4e846048bf92ca652648f48ae915922b4aafec86b1c2f502cb544f2d90e2174c8b0887b1e5a0d541a9887510ee21a470b91612c1221ea70bc86b28165aa2796c86d0cca208428f8f2d1ada5d3c9aa8e172bf9429e43885d308b2189485355fd90e2213497294472dfa421cafe93c71bca4d4c6be8e629ba744e4a0d925d234e374ab32c8710b46167c2d296652cd5512e56f887121ba467453f509f8492427c6bd515da2ba4cbc78253c7a6aa4f1abdcc8712b16174c3428d0cae6b21d412483271af6446c81d91989ac321a443b828d10ea09241c783091e8e0c9c6bd903b2e6e46628b0d4fb10f93ef66f28fbd22c1408e330867b0c42428aba6ce79233a29fa9f5c83f0d6e47343d487191b324754938538f84924e3a6d8d4091b8e36c2b0cc7192c314526a1b834710f941eea1b834710f950de246887f286e21d443e838f20f621ec8a4958b0f6e4fac70788790d6e20fc8a7974d04925aaaba6c87b20f64524ac594370f6e4fac438887510fa5b0c43685a30ba6455470788791ace37946fa914f1cae5eec1c784490cce5ebcba68ef920463d2c40e94a5297a511c1aa8ea10f3a45a480790d51a7e3584b0290392e6a45028a4c87f10ea21ac198907b10e2174ca1b87b727d621ec2d186671e8e21f48aa96c3071e21b481d94012f7621e46b391492f7242fc6ad85972072349ca2557b990f221f443583311e8e37948a78e571df2408ca52944706aa09346ef91691ab2597cbdc8f3aa293342c43851699cca45a2898cf672262452272bc8790faa4ef283dc875286e1edc224887b0cce3d1c43e96c32e460e3c83d95cf1cae0c9c124944f294a3cf443c9447210e1adc41f939329fa54b406e80ef1af60a5443f4e57a0f621d4ae78e571ac6511272bd437280216343db93eb10f6168c72b88792e9a20fc35b86670bb61774a458ef91cca45649209343275a4e4c85e8de510ae45ca72bc87f10ea50dc43e97232d8621b483d939f0b46199c2cb901ca2e745cc7fe539f83f20794693819b03c15006707887ea0f750dc43a887d071e5c8c3db93eb10f6199c83d8249289e5004a52887922c6511c9cf507ba86e1edc805965f10ea21f41c793eb089221ec333907b22c6130c25f90bf10fe383c43c86b7107e453c8ac8d35277a34fca0f507b90ea50dcb2f907b0f6e402c9f584490b46199c7a3886b2b66395c1988d27221e4be43e685050b2e40e480a85db0bba215c69f91132a6d41eea1b887b20f6383c43f5401a2365002a1bd43710fd34dea8690aaaf3b0c248cc82491af55b4643885d32da14f1e9e38de0ada31894b68979ca627585c7ed543790ea50dc2e98871262621eca1b85dd10ee4a8c2e9887110fa533414383b91efe34dc43a97bb06aa0d4ca23866710f25e6489c838f0bb63be4ab7832704925004a528d39204645ac8cc927aaadf21eca1b85dd10ee4a8c2e9887110fa533414383b91efe34dc43a97bb0f6221e42ed8ef92ade2b2487286672f32388453f8e7b220e43ac5ca8c6906aa511c7a9913918860e3c6448ae11752366c5f08c4f0b463d1c60885972eee1044a4595fd0d5a2fc49c996ef294a403c04a95a926464b4456982af21de2ba48358d2b2b8a51ac99a56ef90ea1ec4a1b88772546174c43894cd10f2176c2ee8ef92ade2b248728e7b220e43ac5ca828706aa0d4ca23887b07723dfc69b8c8915c2421c811933f22d64e8c67b90ef141239bc5698ae923d24ac4a348b0b1a5644eabbbc8790ba621c41dc92a310d656ccae78097066208247fb8d2725f25e0c80a937b28aa5ddaa35d2b129ae51aabbbd725281134de43c92bb0fa634dabcccda702a65e62a1bc48d288e21d443e94372eee168c43d838f22aa1ec41a096ef2f7621e43338d6b103a248c40f94a506aa3d84124900f2ade52f43cc8597203a37a443d88792b1621c443b8287034a193c9c2956b0b4a1044a6a97b29ad750dc43e977710f6562c1a0840f20d952f63e394bca70b3794afa9385272541b643d908710e221e48a791a323be3794487852b0b1a41b2686d1a3210e4fb69f6961aaddf21e4ac588710cce21b4410851f1ada453ca23904b210e1ab48ef96ef25755dde43a85a30cce5ddc693859720395dde43a97772f762e5443d887d286e3d1c435834110f23d4c6218adf10e23fb450597751d0243a42d19155189e343453f8e6f2f5650fc8778d6b1b3a355c359880b29ae3e6c5f08adf10e23fb450597751d0243a4bd5943f21de2ea487a8f2310ea21ac1988c69071e52941aa8249201e304404991ff161657149328c89293243c27cdd44729b93676a1b88751e8e21ac198887110f6168c33391df22a2356c8ff8597203935ae43a97bb10f20e3c7a38331207631a443887b110ee0a1c3338d6b08023674ab784bb1ec210f4b9b927b1f3630448e98c891c5254bc5f892b09a1b21e443d88211a1a511c8434d0d9042101443886671a16452abbbc87d0682199cbbb8878a86f21d42d18667286e349c2cb901ca86f50dc43a887d0b46199c6868597203955beab78923275538863338e209a1b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32248b796e92a5e4ac4b7e951ea29b21b43329344a2c3379c1c78f47107e3af435b91612346506c24d85171cca453485596b72a6d587e6218bf11b36587aba5cc4317e2366c5fc974aad573e7c81392a31e6e21ec8d796aaa7c752947959447210d5aae7cf840f2d563e7c79b887b2b1621f443a838f10e24f8c8138f4720da21f41c796a5172a27d486f8e8115be21c47f690e9048e09347e18b0b1cee2b24883943f2b8a09246088c89233a4ac2836d4a51e56511c83652b197e231a47148e0f25615a9643e823d2d4a415ab55cf9f1e6e21ecac58f53189e21f443a838f10e227d486f8e8115be3fb48748c69204e20fcba496c328022e5453f8e291886322435b91611cf22e748a797ab1fa63f7c8f396ab175243b49ec8bf11762511ca188d3527260924a159734a6a70d1c43e4f9f90d23e7cae788749f3f3e7c9a9913710f621c4426859f0b4a581c3ad9438a26f44dc5ca9027141627d443490df240e5cc4bd5943f2a5e59945f0887510fa21aca068d091e4e3a0487590ed27b23c8c43b93531c1e310c6348bf1050e366c87d8bf9271e302460893a1220a3224b0e4f9f90da199428f882125f9342643e8353292959969a9887510fa054c813838f254635bcb3289f521be282c43492072e625eaca1f8e8121d6409ca9790ed226e2e549ec887510fa5b0c7148b9d23ce50c44389353191229fc3d48153071e35bc707886b281a3fb456f927d18d23d1c1988d091f3e30448808fb5207652c2684c86b066227d486f8a0b10d2481cb9897ab287e3a04875952f21da2e549ec8b9d23ce50c435b883f10f621f40a98e0f071e31a47a38bdf1e4e44046088249052a5cdca529447073644c48d18d0925260b52a58cfc316162b24a584fb5972a3fd47da9642a2032fc45fc910110f6310c43891032c3a4e84604858d2b3e3d429a9c34710f944de43e887510d2409c438886b226e5eec436919d278f21f40d28f66ad935a4443d4d319a625b247314d618c7618e43d0558f972a563ab69c7af265d35a69ba95f0a427356c75d502988a610e4b6e4fd3af563f7ca974ebb850e3aec99150998c4a42628f2d3a119124792902d59f1bc95cd660890ceae9321f411e9748a3ab3d9c1aa80af1d4a4ceab35c2bb1af155fe67295ea9ac744448fb963ca59f366c6348c89259d409e43e90271ac621d48b0c38f2d865c8c4368d6f8d6e1ea46b74d639ac6409c8b08c4f10f621a47a38875175255fcb35886910ea358c81387a90d6e20fc8b0887b0e3247548a796ab2b9d59aeb358287077221d4b9a949d217e0ac4996566ba80232245ef83b917e221a4b61886d2e464e7c58589f514fe39e41c787a90d6e20fc7a990df2cd60ee41c7829522360924902566b9822511c1aa93932cd646ac94987230e3e4c8c04a8f67201e379ca528eeaacd73d44621942b18d25eec5ca9334ad571c641c787c51c1e507cb55557f90d221d46b190272d8621b4b91939f0b1a458443d85d32b3e55fc8b085d32cd555feae7849b0d0a4a84b9a94472afe0ee43d486b7107e111c8d58455252652243918d930b2e3f4c3bd9331205155fe1a0914f1bca395c2089168a3eb5964ace5205a88e44c469a8095229e4a4c991573590ea573c1dc838f0f523d1c143949d1dea104415882b71cca378477c90ab2e6a3d3ca6bcefb244d3e7e1438ebd0612427a6b1c9f521be3a0456f88711fda43a481386b7107e458443d8f53189e21a443a8ba9071e5b0cb91886d14fe39e4bd58d630f5232246b78f9f10e2409c8b0887b10d221d497296c310da1adc41f94472726535c435958b2542453c6f293bd082245a27cfd44706820d4c1aa8c4327263e7c8a78de528565e9c69a909b18d25eec6fa8249049a403c86a8b9518223a5cb028185228248148fa9253141234ac73e957e9f3f21c42e986b7107e3e7cac58d8d10d6454499c92129adf35bc6b496d32f761bfaa6bc35506a6385a6b1d02710ea21c42e9916110f659946b78d692d8621b4b91838f0d6e20fc3d49389288e0d04b7e8d632da75eecb6994a49ac75a446b1870aa04f409c43686651042147c6b6974f29ae21dc8b0887b050e0ee4a66961b28361ab4a4594472c3636c2813d4d710d2409c43a840f2b9d409ea6b886910ea573ca6b9027077221dc143961b299a48cc6b08c1122c221ec4fa886910ea1634a23835306aa33dc50493c710ea21a443b835306aa33dc504944702a64e7c58583b9050e586ca668bf110f63d4c4fa90df19122b249a989f521be2b248838b0b175221d462188771b362fc45f0887b1ea6313c74088691fda174cba6959f1e5a5ba4569979f14fe571463497bb25622e54a348e352bfa4ae29a9cc692f762e54a3553c79cf256fc53f8fab104252ec69c9418a8d73a0488390eb1cee2b845d48c4310ee366c5f08c4f2dd22b4c99a95c515d251aaafed73f2855409ea6b887710d221d4813835306aa33dc207886aa04f21a4a6b887522c221ec43b944706a60d54b7e8cf710d6547e24d887b1dea1044a8f93551bc2522c813914e9e5b1994410851f1b6159ae43d858d2b3e167c2d285a32cd55e9633288212f49535ea6b8f2d10ea21dc434835306aa103cafe54d790da1994410851f25f93cb643b828710ea458443d88691e5a2084a23834106a60d54bdc95fc9e5b3cb45f8887513ea437c74088711fda) (ReplayFast.packedGroup 6 0x35746c087071ece2074b6080951116439c16a52f790fa0e3c43c86b7107e054c75e8249213e5bb47b3830925260254a11562590ea4e3c43892a1280221e435b883f10f621f44368153071e58947b086db0dba5294b48562590fa0e3c9c7887125421a1443d958b0f525004436815310fe5bb4124824d2c4a215c42a92f7288e0d547b38e9710f21adc41f90bd10e21a142e987a9093621f40a993f11e1e5b8c38f94bd0f3a59043e0969ea97b21c434287a909361c7c9f4879d1c6e57ec77d94bd1b320b3ab71c8791dea21c495085d32b16126c8be8cfb2cda3e7c6f091912aca5b8ab12c8712542126c9be871f2c49579e81c96e3adc6579a6cccd5b1b594bde2e987a910f21adc41f8f4b25ee50749058d9924e237948ac870f0e1a357481c86611116211c6fe56ed90f21adc41f94a527c6482cb76540190fa0d0443f538fa7e24e3c43895cf10e94e3e9c78c1127e22c2ca00887717c25d2443a8c6914fe39ec5058e6f2f5621b464497bb2b9e2e549d2943f2b8a4f64791961f1e4e598c5648ad2ae93383c43f5401a8025d2443a540190ea29fc5058e6f27e22c2cae794012c3a598c5648ad2ac3b31a443c8c43161629fc73d8e81141639bcbd590eb172a39dc9f895cf287e57149ec886b1fda4e3c608927d19122e748f394312d4a440cb0e93a1225e3fd4a618ac9289627d46b38ba924c94e3e43e93f110d621fc14a938f10fa457c43f887b22ee21f41248874a2ef21e441f887d27e21adc14a886b22ee02d4194900110da054c43a8d33071e5cdc02f9141294a44c4a0d8f3b21aa03ac074905ea71f21dc9c78874a2bf0d0443f552b90f220fca95914f22bd568635a8f8ca7e34fc443d887f068e21f29f8d3f110e93516aba8d4529155aae79196aaa14b57547d995daa40f21a443b84490f6221e4903954b1b26453aa2acac926254fc6434887d27e2123420290c510f23bd482c97bb24914fc64348c8910fe21f41c7848d13e6437c7408667161621b453f923302a639e4bd590eb27e25eec83d8e0f172a21e4a2a8e771dea481c14390a510e22b8467783b92b8a5adc56493d92b421a1c9608f192df645acaf88d6910da21a443f93f11616199c246887d071e054c4f98a7f1cf2383c43c9455214a56848b596fb10e20ee4903828706624c64a36809725de450c71b94472e8a381409e8f131d76166473592391f025024bd385eb2a2135a650493591ad24ba45ce91e7286242bc434848d0cce112469f92ab264645e46ad8e372cdd42be5f096531e6e366c5f890fb18d242bcb0f94c318224cfc12493e2ab4321fcbdd8e0f240e0a1c4388ac9077221e47a98b9518d232244f990df10d22fc443595a100be0cc4104931928da025c60892f922860b7cba2813d1d764dec6f796e528d54296434866710da21fc9f897bb10fa054c707887928aa481c6cd8ef51ea6310c5ca848d20f631a44f990df14fe39e4bd58c89071e3a045858bf11fda546c29986830b321604acf90a50b3214cc43f88690cce383c90382872c6651b49778e3719e558ce198805f10fa054c43f8e0f10f21604acf85990d0614cc43486672f76481c77a89f321be3a04bd590eb172a39dc3d8838f091a50fcb6895c527b258cc5f08f232e1a21f41248c1110fe5eec5ca8e0f19122b2456996631e4e5d2ab86d3e3286a52946f2944723a25c3478950a590d62824934935925825beca159633214a4d4c6f28be1189e4f8c1248c11175238d2b19c8690f62112441f8d3f0d6e35c4a8993aca7e321a443f848d28de174c43883b90bba176c95186671df24fc47bf91392c6621a4246946f254621f443f85d310e20ee42ed85dd1df24fc47bf91390f6221b40a9866706825adc43c972520663b3478c96fb22d645f48ac914f0d5a5024bd393930bd63db47618df5081257fab92c8790bba21a4b92971d24da3a1ca04563390ee1124b198d3f2c5540ce438886b20660cc4104809729a541e62e988790a3e21a424686671da6095c12c96fb1d7e374c83c4dd790d2123476987b12ee610f46eb9262a40f21e443488772a02112472b8d3e9c971a1414385d310fa054c1c78249294a4f8ca2397b923be37941cd91511be6484a819c87110d6017c1989032ab4321acad08e4aa26f1f043d28798a0ab21a423f8d5320a944be5f8912ea1cf211c3b990e69fef3bec1938e12a06721ac1dc90331fee4a8c8095735a2c23384a1595f12bea3c1c171932dac824cb2a28c32704765142897d12f20822fe2b52cbf121fe43ec5fc8d9b17be3c9a6b4ce711a4541068209642a7af3e14bb693d69f6728842808a1eab132b7c43895892b6e3ecc7c88d531ad141b6add8876a7af59849eb56b7811e0b8c9914fb79f6e13a408f551f8a0249b26d6d7091b5a4092b7ed58b285545365748e7d2afe5672a21caf728862bd2673cce919ce381a8b0cd4d1a9e50aa670cd551aae50aa66fccdf19c2381a7cfd02710fd5aaeb29961ea04f21f481396ab03423e7c0b48f669f3f21f4b55902710ea5d041c7819f03423e7c95188691e663caca52887b288e0e741a98f6722c221dcbce8f9f081e304481396ab25463e7c0cd914d204e5aac9518f9f03365bf43329344adfb409cb55819b161627d486f8e811592441c87588752f762e5473b81a110fa21a4ba092a31f3e0e3c79594a51e6621eca238f6722c2)) (q (ReplayFast.packedGroup 6 0x506ca528249226e526c78288770f8e430a91ecd4f1aa25064504887b2b160a6c92995f10d0a174c7f68c69231a2ea4867518d90f25b4ca048ea5100e41ac6ad918d0f8e36b2867ce7b1d022b7c8748b951cde5eaca1f90ef1cfa2ba48f493d929323e0c6f4887b10f23d4c6218c4f17e2145c77c8ac921ba3a145ce96a5176256dc867904118222fe4124923d0f525bb2b75c879229e468ca0497a712465bacbac93849f7b21d443e887f068221e47de883f227229fc73d8e8113e639e4bd590eb172a44a443492c110da52845048e7d29c643bc9f895f710f6199cb7d92072b7a45ac7f68ac9257247a46348be1172a4f64791887d071e1a142e9887f0682322443d944727e2059c5d494992c3e4fc4693886d10fa21fc1a9834106aa322443d8167033606947e192b1201e497c7258c10ac3f5274b9a97b92ca65294b0f824918213ef643a8a7f1cf63a044f98e792f5643ac5ca912910d24b0443f886d2942282473e94e321de3fb49f88667288e21f41a0887922d621ecafb96fb229e502456492b923d24f640b391a30a3a3ef4a528de52856145c9038355191209248078c111bd25d2cb2f9168ae972f84791974b2ca62ea4a4c54a190fa0d0443c887b27e257dc43486670ba65284487887510fa0d4c9f883551c2a0d0443c916b2bee5bec8a788692b7a199c2e9944702ce0e3c2998fb7294a4f8c82591df0d5a42a421e8f19240552861a983551c2a0d0443c88692b7a5bec43d944702ce52847de94a510ea3ede10088690662017c80781a52682024c75f8fb6a2534fc443e886d2bee174c43d887f068221e41a98355288e059c43582011c2a44a492a968b1f864f144348ebf0cce387c43486670f623b0c6b886fd210e477a894c87f27e221b443e835310d644a4681940d10e944a69f8887d10f621fc435835306aa44a470a88690cce4fc443582010ba621f443a95b31c9a017c6ad80932d12403c92c8ec30d065892894c87d1f7a21fc2e988690cce21f41a0887927e221b492e8d0b2bee44a27dec38f10e944a643a88690f620d4c1aa886b1c2a08041a0944702ce44a4726805f01265a248079259294a547c7de57a590d212346eb8821080a50849a491a30aae35dcbd25401a29e5372903c877240e5b928b8d26b24d9495602c9254ac4b17d48a8549190d6393404994909f3f024c7265437a86e3e7a9f8d3f110fa0d1c43f53f1a7e2126c43f962510f645c4add8877050e50041dc866522ea4d128b8d0c510f94fc6a0093f12b9e21d28bac8791042147c33292a30bb617747bf8ef92272506c356948b22ea45c41fe858d0aed5006b12919d10e1589643e887f068e589443a97bb10d95896b128874ada72154b69562590fa4fc443f886d2c4a21dca0082871912427c8f7887d27e221b4b128877213e5b14608938f0d0a3fb45f08b0b172a29fc73d8e8110fe2b2488390eb1cee450c5048e6f2dd257149ec8f2315a60ee414396b71c8a126c43d940110f241ec7a98c43189e32245f88ba9293231a4967961f2be2515493489f4a3df0ee4b5b9143141247bc6088b0b14fe39ec7378cef2b8a2b845ca887b10f2310c62796cea3df21fc9f891ef10f937361bf8dcca2870ee4143933119ba450c70356c590fe0a1c88d83532f39427e9c7887f2c4a21dc14393f110fa2e54436887b28022f8458588712b16174c342973518d247bc6088a7f1cf63a044388fed15be43a473b8c89175243d4791961f2ca65264ae2943f1592441a8f7c28723de0c2484f4e07871e054c7038cf6ad9f3d4c43b8d9b17e22f845858a7f1cf63a04564910721d639dc9ec8f2321f6440c8848e6f15a62ba45d4949918d25b3c6308c5526664e846048bf91e4e594cb6294689c0f04fcba25455871e21fc1dc828710da054c9198a7f1e4e594c714945526de33846738e071efe4ffcad8813d1ce25d14504562590ea5894bdd886ca0f741ec7cf52f7a88e4e4ab12c87510fe58941dc87a9280221e435b883f10f621f44368153071e4bdc7b086db0dba5294b438eeb08821c8485f82872c954bde43e838f10fe58943d4940110f21adc41f938f10f621b40a993f125ee0d54b38940110f21adc43d883f10fa589443f83b9288e4e4c9f8886d0f524bdc608835518d255b443e838f2c4a1ea4a0088790d6e20fc9c7887b10da054c2e9907710ae2154a2390bd2102500443c86b710f620fc43e962510fe0ee4436938f20ee511c9c990bd06aa4a8434285d30f52054c9f8824d2e820db48078e971efe025499182b12526507c1dc809526461ea4949885510ae1f043bd95f9290237943b98e431116170c811541fa83e1c7caf3944710aa215c2e9887d071e126c43c883f02a655ac9de8d970c76453cad791d51ade4082af3cde1093621e48be95652bce500a840d6ed1a6a189422a880924a242047fe86611fe555b65ca8f531886313c53f8e7b02a632245858bf1049a5d041b6900f1d2e55b404a932323260ac4ad58bdf252650acb02922304464bbc5049334ac0b21e443691412c0a4354692931522cd59c6b7694a52836145cb3887a90936379c02e8e650f3a4f0c8558e37255159c674b887f07723d9cab680952ce24c8a99acba91cde4cd297bc295064e4bda83bc5d310fe0ee43d4849b10f21adc9f8887d2da641dc7e88ff721764bdc70991370f8e457472b949b1bce) (q (ReplayFast.packedGroup 6 0x405e1dd9016a57339f495c5729ae5221e2bb5ccd32ed5461e6d39186a07b40f443a4e7d9cf239f2698c871109a34c2badd75b10f93eae7d595bea39b473493850a19cd2522abadd5b32eb64284a2392fd10ea1adc41f8249071e5c8ca528f590a2e41f4435956327d65b0cbdd886ca7d73be49f550a1868221fabadc87f06a64bf41aa8877051a5e7443a507d90fe4bf483e975b2142082405a835306aa3acc7b38091218e50dc43a832d00be54ecb495437849221d283ec86d2d864bf483e8876a14321c443f90a110d656cc1a3943721e5428685092fd10ea1adc8949723071e0924ad9887110fe20fc1969747214e3ccc43f50a790f621348538ebd0f525bb498f94a52836482c28b8f632c161bfc1fb8e99237e110477c4ebd9d7a0d54b5650a190e24bf4ad9887710ea5d1c43590a11e6e21fa850d43721e55d1e124974710fd5a866aa96a0a5fb21f497e95b321423bd4833887f26524554bd49149225a21d4ae79154ad1b21c42e9968ca25b3c548965149ab6642848338ef5265221fcb6988572292383c1a395df0f8a1a1c67b8f7d1b72117477c9191288e425c9c092e1a5c21bdca6e4cf7abbe56cc850887522aa419c77a932910fe4bf4a06835306aa3d9c67b8de92d3221daaefd5b3214221d48aa90671dea4ca443f92fd10d6503402f835306aa3d9c67b93391bd221dcaef87191df654da8aad5b32142419c77a932910fe21c4b1c96372c0e21348be8de108b255946f2914f0d82413a850c87b068e21faa00cbbf22c21b8436f9400a293452443f52fd90da199428f95b325fa1544850858922aa21b4332851f2e9e3bd4833948b204d455643f887d068e21ea813d32923155ace02f8169049a5aca97ec87d10da199428f974f104256cc484887f24b6154497e8ff9214216ec2c48875204e3bd48338de1291653bc6f4963722aa50bc43e838f00be5d1409f900f06a64882813c87d10fe0d1c43d542f90d61f14a1750f38f8a43ca8a4d149204d43ce435849b21e544a61a0887ea7eb21c456f8fed27e93dae43487ad1ed5547e43484012a3d56ce43e95b3068e21fa96ccfb325b156cead9912910f6490c9f895b310fa21fc1a08879225221c40fc816703360d4c1aa8f6903c248249e8913b077221eca23828722225274b0d8f671bce4d72921c87727e221f443f835306aa3da4438819b227621b41a095baa6bb21b443c88211cd252ec69c948b234e4d72ad9c87d2b66490c9f88de3292221f443f834110f256cca2393f110f641ec894887103360ee4143961b2f4a5274434848d1f2621d2921d6c310ed378e69388749f2721f41a0887927e221c40cd83b9050e586c28f866703f2059c83d835306aa511c11e88212d6e371c824880d101e3db47c98de310e207e4abb813d0d0e490a6f1cde31bde4a3c8a78ddf08860254b8a549190fa21fc1a088792b66511c9f8887b20f644a4438819b07720a1cb0d97a50a3e21a4333949110e956ce43f912910e221ecad993f110fa21b4afb88690cce0ee40cd834110f20d54a2387b12b7a5bec8b5961b240e453cbd394090a3a37946fa887510da21a443e93f102ce0e3c69396b720ae450480792fb1eaa102468255b3a2524fc443e887f10e20d4c1aa886b1c2a56cc43a512990fe44a443d96b52d02126c342972710ea4fc443e835306aa3da41a088790a3e199483d94472d862084bdd96c710ee444414d81a52e324a1403d958b1ab640948ca91392656586ab93d72710e94cae166932aae4f44a4b4096b510fa21fc43d93f102ce0d0443c8821288e5c9c11e838f20f2415ab40c87d10fe0d0489493f110f25ad4332851f292221d2b93c869091a21e428f8665107e5ac43d684492e4e5a02a48c35306aa21ac70a8201068221e441094911c9a024c76090d31da95ad643a887b10fe174c894887d068221e49f8907b2d6a375c7de86852f7221f41a095bb10ee0a1c43c851f0cca21d424d93f110fa0d4c1aa8f6902ce0d0443c907b288e4e7c96b90c319a60694681918caf7329f473d8e8118d256ec5f08877288e20845ca851f0cca32249798c112f7221f41a095bb10ee21e49f8835306aa19940b38d1b00be0934b598ff924b55ee65048e6f2f5643acbdc849b2ee61a1443c88210a3e100cbc48d7720421f1c3e088792da6208428f866523d6100c32797891aee17347a0928722ba20dc98857b9af722ea434282870ba621ec0cd8fdf2a5e562c87793d929325cd4b5557b990fe0a1c2e988792f72374ca4e4fbd90fe44a443d887d068256ec43c93f120f65ad46eb866510d63ef443f887d068221e49f8887b20f644a4b5a8dd710d60d54add887706a6346ca0688749f7b21d41aa887706a6346c02c834110f2059c12696b31ff2496a894d12910da5eec43a5129a2521a14436887f10f63ef49298875218721f41a08879107e21dc143890f22724fc41a983551ed25b4cafb816720f6511c9cf92d72b16334c0d28e2f2d16340cb0d90c31ab6445c16687c71b5a56bc990881d26e5494e43a93f110da3ef40f2887d10fe0d4c1aa8f69068221e4b6991290d0a57dc53f85d31fda059c43d907b1912511c1c7939f25ae562c6698de905360694929968b1a0657c450496eb1a9e354491e84e30802347c88b928510ed48f6a0c89f5247a198431e86412ad6503c77c8de10d5a31a45d490cf2812) (ReplayFast.packedGroup 6 0x5d848be83fb22fe559480c90730b36453c2d0944728e55806a668878a95b52b496594cd10f144f6b6c95d6aab70924aad8cdd22365274154913ca89343cc43e824910ee0a34437886925ca21e496591e3289221ccb5d815b205a5b6484682ff06420bf406880d31ecd42364448f652119512643b887d051a43cc8f1886910de4b9443c92cb04925124b5d815b1a4e5b641dc8da11ede580aa24c86f10d2512482a887d10ee123433392e510f243cc1468f1110f60924b0097051e2a1774a4591590d5a3b6443c976110f53b663d88327077246a4937961b1e96453c9c99409230e37942f586bf1db2561437486ef0b2242749c6877d2db6508ab01c2ff2bad52de83393552ec2522ca5b51e387420ec47bf55d7a6ee575c444508d860e079c846553190d249bca9851a990d21ec41dc926f2c36468a8e8c40123a246a48f150f390e221f41248877051a21bc43492e510f24b2c879886f10d221f443b828d04924b94a7d887b10e2580c3d884812df6056cb6c8d2910e221a4b01868f051a53ec43d96091e1e0c9c97288790492174cb2690551b42453ca2395f52c823dfcb0d948d2f4e38dca9d4d29a88e0d541a993952dc235ec69491a505fe0c1cb4a8f7f2c3650da879c86b2b86056c06693dd2db2527cb5183072d2a3dfc1d0888920070e2c80155c390e61a0cae152cba59621b2a9dd1872b0957d6afa941727c550de1d091a311120e2ca524f2ba7b23caa96ec8710cce123477a96372c52157cbb04ee990d210f47744d4b9a961c7c9825123a2464b72759cd9b28755b0e6cd90fca5234a4443b53ef90524fbaa78d1f91fe253c29f5c87d02b6527cb6c9694a03f35fc8b18f512856407a704d35722c23822b05cbdf10ee21ec7a98c4f1ea250ac8f2965317525262b6fc5b30a361544b6f52eb8b664baa704cbdf10ee2fc49ab8f271c115b563ba96d49a5f21a443592c1141227cc569910b1a5d3b9677286e12c1541f67e794f8a9e34414706507590e6385477355c19d0a5702a51d38326ad5ceeb9d94a2a7fb356c9fe56a386465a8a6b6d499254946565fa8cdf2b194a9643b8be11b364a928f0ce6f15a627cc4348ae928d255f4a2191e09f3f21ac10080c51f3d393e0648e4eaaaf441c8755547a426530a94bd1c91bc95a8e17f82fca0df115c785570f90d6015c094970eadaf0acc1539692ab0f1724ac3576b95be3ad2b2ec0cd2cb936565488d949d6b27cc75a8868a4272a444f9886d14fe5964b594d8b93e6362c4344df39442287c9ba84fb2be14ab67c194311fde4ab29e7d3a11c1b21ec6278e0cad67566494c96b29a1b339c67095809d6b21ac50492c12a69407eb2991e4a16f4f5c5524d9590da29f48028d94a057575486b56b393e621a4acc921921ba5c046aa8fa0a3e3566494c90dca3c33e8486e5405a1be50129a8d24725a14e7670c943ea3db5d6c43991ed10da053c43e8fc500824e7443a53bda29e4ef27e2c35306aa3f144394f2b9e46598c79391e49f8b3da47e251ed90fa47b479583412b753caebad887310fa059c7959351040228247e4887510ee4bcc60882871b362f848f091f115be21c47f68e81161a5acc5ca8e7718d247b481592e529f621e46218c4f1ea6147c410973706a63f1c7b48a7d159242dcaa88e6f220e5ba456995c52cc64f647938f2323ca2fc43e28461109a419c80f8eb51a1a14c42eb93ce9e5721d4bad887310fa21dc9798c111b362f841c791e123e22b7c4388fed1d022c34b598b951cee059c63491ed20564a8c0d181a5201e3cdc5648f2b27c64f1c627839b220e21e462180bd2a0e50fc7a9868f2b8a4f647918df322c22ea4a4c965323ca58245f84df3a2a621c4afa8de5109a37cc9098f069a1b454ca238d0cad675d6c43e91f110e221cc0b391ed20565acc9a88fc90402080c0f988752ed60d041c7823d2f763d9c43c94a520ae5b5ca2380b90536147c1be90b72aa241bc41f96a3252e551caab8ebf232a35b483591171ab6241c80f506f90ee0c64701807b20de41d478194f0adaf21f41b996d6ad675d6c43988752ed64f1a9cec0bd049a4e72a0ac7c52829382666f8d1d23c9428e34090a2a08b4ae4a3451ed90f60d1c43e4f6f87463dfa93cce431bc9478673d977514fa47845044e339c6639e29e7d3cf24f23dba8f8c873033647c280fd01f23da4112706d4cf1ea638329abd63f173a5a945d891032b6e44248979356a05721f4bad887310d602cc10091f3034a059c815887510d608040598e0901ce5acc7b353cf90424f3cab583fd2ec1418683082f305ea2222706d1091c195d6ebad88792f2221f2719ce3324955c8e7fd8e7ea5fb2fd48b0958ca21739bc7198faaa54b43ecb29910323f244249d092a4a3cb43ec8fc910323c938367d88c611c1a39fa9abcfb127424d5c73f4e0d9c1a3fea9abd3571ff549c66239270a6674ccc8855271a666315aadfcbfb181543fe5fc90fea1d32fe46054e819d0243a2871d0e321d143ae74090ea99c7438c8754fb199123ec26fdcc891bf53fee6448ffaab0b511cac2514b8cca452ab50cd4d2d414cee669933aa2af1d7c8ab54e78716539a84cd09910e15e461a0887ea39f19c48e74d439a865e42674cce919c551263439448a43f031490f4e599cfa396281cd03910e534be697886aa5c74b8c4355507849a541a9fec72127f9)))) (q (q (ReplayFast.packedGroup 6 0x1adc43887b708924f5424684810f221e3417e887310d646f48df93a905660adc43692e522663dfc8e5815b2dda59047878d8927754626b04886aa98f21f4a63887710fa4624bd18c4f10f621a487987b118222f844378b9513e6437c9658f531d1e21cc586815b2a865ca45f88287299a0ee45648c432d6e0d541a991072aae530473b886b1a5e538c5d495c527b25264791932f18d24a949b494752be14cbe43b9729050e46241dc96b710d221bc965887d1d1e21cc1aa8353298221ac879815b2a861ec43cc928325e22f845868b9513e6437c56495571cee441c69794e32b8a4f6479194cd18865e8c43d8d9b17e23d4c6278c11265e21dc43e91892f4621ec43490f310de4b2c747887302b62f845868b9513e6437cb948ac92aae39dc883835506a6530469794e32b8a4f647918ba929320a1c1dc8f6f299a310c8f18bf1205a3d4c6278c111c8a4e0c63492a4a65f2a446c593131e4e31a48f254c7a99a21e2a3ac4e124d95ca6434918921e621bc965887d1d1e21cc0ad954310ee5e8c43d87b127221b74a4182870772511cb0d835506a6530443587c5200e4d543a8874f2e523c2c6e58f6c9d1f21dc43e91892f4621ec43487b110de199c2468ef5050e53341dc961b288e3a3c36e86db1df2522c21e8ee91ae251d4a6f86e9298d3a3e4f9886f10d243cc246887710fa4624bd1887b1dea416453f8e791d1e2b245698c1117e20a1ca668c4307725adcad98a912cb2437cbd596e9172a43ac877932f159221ec6348f532596313c5f08b951fda342caf895b92c2e47a49ec8f23254a2ea4a4c532f95c22ba45f08c4f25963d4c6348d9b265e349ca4e86670f621e648e88efb2e5a58f4a8394532bb633948f495992b814cbe58595c32b8a2b849ec8ae91e464cbc8f24e8faf4621ec77a8869091a199c3d88e8f0bba10f439396dd2d9a35c480387550ea6453c827532f9e4e4c4c8c29468a3a34744434518990fa46249728878a3134624505886b15be27cc86f886f10e23fb47408b95265e2c3473b887d10e621a487987b118222f8443b92cb02b639d456493d103c6079c883943f2b8a4f6479192e518863e7c7b086dd0db63cdcb6c8c69175221ec62794991ea60a1c8f08bf1254a2efc9b793690dc21b7cb4a8ee92c365a427cfc86910de21dc43e90f3265e4b946218be115be27cc86f88711fda3a045ca8b0d1cee46244358ac9220e50fcae293d91e46282c6088f9f27aa122c24391f3280a2b4cb318b9d1e4e5b0c8818d9b29f621ec6278f5322b231a470691e527422fc4759906717ca5e4c8fa51e190f614cc4f990df1fda3a045ca8e7727b23c8c4349363109a456484a979314fe47845ce8f2717625b0c8818e0d27423acc5f2907f2b6e530c6f990dca3eb551c83f4f9f90d221bc43b887d21e64cbc9728c4317c22b7c4f990df10e23fb47408b95161a39dc8c4886b1592441ca1f95c527b23c8c43987b118224e445f88d9b29f621ec6278f5318d24794793966315a650148f98f9f01925a228c4c87d231221a48798481175221c4347886f2df62b7c4f990df1fda3a045ca932f161a39dc43e887318222f8443b92cb02b6520c62191f50dba1b6c79b8c692ab221ec62791af22a63d4c5f8828728021b7443886db2ab2454c7b0838f294a4f8ca2393ed23455006a0297ab2ef657149ec94991e464a94a008f3f10fd47d6434887710fa43cc997887310de4b2ca418c4302b61ec42408ba92df64b0456f89f321be21c47f68e81172a2c3473b8c1117c24e445f88d9b29f621ec6278f5318d247d456f89f321be21c47f68e81161a39dc43493d12a0619c473a97ab2ef629fc9ac90c12b8a3caa8fad1a5229e47d4a7d8c4f10ee366c4388adf21be3fb47408b0d1cee2f84a56887323e60324062963ca95b282488597ab2ef657149ec94991e464a948f2942b1e4e50a4a569662a3eb2a44a0297ab2ef657149ec94991e464a948f28ce719c250ac79395812852598c53f91f4a3134b9443c54ad94fe39f2997c87110de21a4879848d0cce1ec443e88772b8658a4693855d290621e499794ad050e4624a7d8f0f1ec209347f1887b22fe21a4438848d0cce58a4a7d887b1e1e1ec4a418879265e1a0cb7d905527de511c89b914f2d1237a48be86ad1b6e5374ac2904f103a15fc423926b1b0d45fe4359689278a37a4049917d1b6e45fc80c518990ee21a443790f310e2123433396290aba52b414387b12b86174c8c4886d290621e4997887d1b4e349c79b96d910f614cc982887110fa21bc43490f3091a199cb148da71e6e21ec29985d32312520c43c8f53189e2e5456f89f321be3fb47408a7f1cf25eacbbd90ef188631a43418c1117c221dcb0496fb20aa2fc48a78ba9050e511cafa96412c364974564942b15a643d49fa8f231ad94c16435949f0662511cb00930522fa1ab46db917f1efe3dbcb0d83a1217a400c43885330d06174c89288891ab637e47ea884b2e1140667bf82af264545fe43496412ea2413c414962cac0321a43d88de91dd23d9c02d9258a95b4d8c7475449a2062f947068eb3274143ce43e886f10d243cca24886b295a21f4b00886910de4b2ca24886b21e621f41248877051a478c8bf96bb1a4e4f740ad96a3060e44f28bfc87710fa43cca24886b2ab621a44378f1110f63bd424686670f6251bc2ee8ef920ce) (q (ReplayFast.packedGroup 6 0x28245868b9513e6437c43b8bdf2b761adc41f8a7f1cf24d6473e97ab29c643ac87795c527b23c8c97b9663288e4e4c7a891e510ea37c44348481161a48cc8cd92e89be32a44b7c8ce51be2594c5d49498a5ef21e443b883f0d6e2f7c7a98bf118862e5479391e525ee3d42aa7c87910de21a4439887d02b6531c3c582952a02553cb9791e30772446c1a98f6f272a472c0fe92a510e9553e6348b0d172a27cc86f887d10de21a443c94c70f16540456495571cee441caa794e32b8a4f646cd94fb17e221ac9608a0910e6056c4388adf2cc63fb45ce91e7286243ec43a82492db24cbca63887d29f621bc43488790f165404438887510f61e0c43584812df621cc0ad950f2d7e3c04930532faa6a4cbca618be11fea3ed4a3752a5adb2580c6bd546f97ca2fd4a7856bf852a056c124838f2e6e0c9cb6c96bf294a511c1a9939505fa0dfc8d182ff2d2a3e026a5d4c3230a5842822d313200a461453f9044a6cb21c422c862526c94d0e42685330d0649caa78cc4329e221e2747cac92dd1531ea6388749c3b4f4443b9501089237dc38f8e652ab2387291dcbf11b3648eaaa7c9f315a634bcaa79404a98f531c4378e8f2cbe21a49a18d4b28de4a941dc948ea8df50d443d94c710f21adc437883f26863a3cb2f88690cce1edc2248ec3091a511c77a840128de4e4c2ee96ff10d2597c38f954cadff568c8b48de49a971234a37954d0bba352a9a1d483298e21bc7479343298e21e44378e8f2cbe21a4b7f92a4a68721a4b2f84490f6e199c2468d711d8621e435b883f286a21ec77a93431cca511c37495a323455bfe1dc82952b2221f478896ff10f6368415b8ee29d1f21bc7478869259621e41a0887c9d1f4a94a638e8f2c1a21cc43493bf10d607ecb0992f501923d9c43e560d9d1e4a9443494c70f6e21bc224960d10d61c6424096fb290650d443c887b107e1adc82693a89d1f21cca418879298e21a43db887d254a056caa1886f1d1e5094a1a887b1ea6313c60889f321be2c348dc8a7f1cf24e6c5ca8cef2b8a4f6435b883f205a310c6348ae1288e0d541a99393298221ac504935925825bec5d494991c122c344f990df19de5714a4c939b27b248cc95e92e927a24ab48b1942b26ad38265488e09293a0e841d190d9255a4d5c9b7936d27064ddc1c593fa9c132ea45ca8bdf1e464364704542590d221cc43e815b2a86520c43c83b90f6e5cbcac88295284a50d488d83532df621ec9ca8f252dc235ec6fb9163056e453c72b8d2c9d1f21f443794c7254a21cca41887910d21edc0ad95431d1e50d443d8c11161a2e544f990df237229fc73c97ab21d639dc35b883f205a310c6348bf1288e0d541a99393217a53044358a0926b24304b7d92a10d1e538c5d495c529324f648cd8a9125665e5c9de87c729460a1c80f54a387723dfc5868b9513e6437c43791b914fe39e4bd590eb1cee4f64a4c96fb10d24b0443d8f53189e2fc43e3901f1ede0ac41d096b725064c8c97881b72df2539ca5153bd90f25e1c93093bca9474ab4a51501f90f63d4c62788690f6e11245ca8bdf2a963c8c80f960b0cea3ff2959d2a1107e21a4439815b2a86112479296e12565466e950883f10e621a422492bd27a24ace6fb96e526be3db428b91689d1f21cca41887910fa0ee4b979591052a446c1a993951d1e0adc6bd52a5a54a520c43c5589ab6e33844f988692b1256dc6739580a6eb288450f937509f656e2952c86f298e21a43db8449254a1c649d486b7107e21c49b1887d2566531c95287190d6e21a4437883f233621c49b1949710fa1edc224828d25ca4b74972828d0d6e20fc3db848d09021e44439886b237a0cb4b948d75288e473296ed1b910da50d4ae1887b02b6419c96e960910d63a2c73a97291abe5a42959d2b326c64f54246848b10e64b2c0ad96e126be145cbb090f2a5674e44959937f26fa1b6c77c94350e7a1cfc39d955910f6398c8ac956b1c623ab46d394a51ccd43ce1a3887aa54b531c43792a521e621c443e8869286a21ecae196870cce597c77a8d27268639947b08ef927965804435568790d221bca63887110fa43cc95291b910da304453f87b7286a570ca418c4302b621ec7a98c4f18d22e5456f89f321be3fb47408e792f565dec877883f08922c34ae293d92d0e39d456493d11abe343c569935f2cc6145c5ce934323ce50c49b49474ad0f2e5456f89f321be21c47f68e81237229fc73c97ab2ef643bcae293d9188621b44348f5318221adc41f87b710d64d6486096fb2cc65a1c5d48b9d293250c4a23935727264852a3acba926ad4a968798c1117e221c443e886f298e20fc56f89f321be3fb4740886908922e549ea848d0902122c4398b0d10d6282c73b91f3280a4b2cbd5977b02b6571456493b72dc24f64569921326be598ca618517173a3fd469691e7286244bc6cd92e521f64e84a7d8c431cb631a470650f390e221f4a63886f10d2092487991b910da570c0ad94832db23a3c997c86f10d243cc8dc886d02b60a54a7d887b04920c9c35b87b708925ca4733968710d644fc066949f2d460c1c15b96951efd5ca6436815b049252941aa835322664e5415982fcad0f21c495086b7107e3e748ac9687234653749f487f128ad3a3e0ad886f107e21a4224950106aa0d4c9ca96e126be145c69f50f3852a53ec43d8249064e) (ReplayFast.packedGroup 6 0x50c482090fb29e22fd45f2966b17c159b6b36955b10d64154343926f23523794491878f0f163c6493f948b1bc2407421e91351b42356c1549422acdb21a443c878b2a0158b6b1688689a5b21a46968878a27f21bca63954f10fa41cc4348879259650d489f887b1e1e0a54124848d0f62199caad949d23c621aca238d0b074649bc8d48de51e9659b4685944710f6174c33391872b0a4d3c35f860d28be45f2b36d66d1a4e056cb5d8da12db2580a89fc86910f21e2ca80507390ea21e4437954f10d221f4a639073091a3cdc43d88710d065b4478792cb0f620a341248667227e21a479b887b1dea1ec424688710cce41546bf8de50f1e1e2c78c950d2d3944fe435878f0f16474489f8da710f612341248de527c635247e7917d087a5b74a238f12a27f546c89f83072d453c4e43d914f269e3c4cb209406a0e721a443794c70f1654028d2cee91df1553e43e83412a9e21bc43492cb10f1553e43e834110fa553c43991a52c2603240628f66a34b21e458689f321be21f4aa78ac9220e21cc0ad94c71cea4f44437886910e22b7ca1f8e1d2b8a4694634907310f62134b048533141654fc8e5886f298e2c3443e954f10e6056c73a93d110e22b7c43488791c3a27cc86f8ac9220e50fcae291a518d241cc43d9609141654fc43a8533109a1ec43c78f01049247447dd8459229e511c6e5934f282e477c6f28829294a42c4acf8d390baa15fc41d9696a3970d541a98e1523964eec6088879175221d443d9067188621a43d887510eb21d243ce93ad0dba2f848f0553f90f22ea443a887b20ce21a49b18c4315921e4c2458c112ec255648f0953f17c141ce1a3887cad2f21e443487b1210e14ccb4b83fb09164724936870320e6477c7ab8dd12346379473988372cc146965868b9513e6437c43e954f1592555c73b886f220e50fcae293d910d221cc0ad8e7510f221c470e8fed15be310c5f883471b3621ec6278f53234a282c6348fc1280a2b4cb318b9d23ce50c46fb886910de21cc43e815b298e553c73a887910e238746cd8bf1161a2e544f990df1592555c73b9107287e57149ec8fc1280a2b4cb318b9d23ce50c487d8c69234a282c1a38fed15be079c9e887b10f261e3c8e88cfd10de21e443487b110e621f40ad94c72a9e39d49e887930f1e47443c588711c3a079c41f86b710ea568cb514cfd97c23c9ca788bf517ca21d483f96a3298633f49094df7982247947938fb517c2530c9db92129f8321f4439954f23e603240628f66a34b21e4434886f10fa0d1c43d8f53189e21cc0ad954f1cea21c470e8d9b17e22c345ca89f321be2b24aab8e77220e50fcae293d918864f443d884812df646948a78fc1280a2b4cb318b9d23ce50c46348df710de21f4434887910e6056caa78e7510e2387424096fb27a21ec48d281e72d4621d26fbcc1123ca3c9c5f0883f1bee5b9435b92a11cae45648b4977cad47033414382492d4609240ad96d9051a53ec43d92e5293e4fac7bf961b288e50da7e0c87310fa553c8f980c9018a3d9aaa7d4832a9d588643d886b0f8a21a424093632c423f042089158aa9f21e4434886f2a9e525c4358c4309025bec9608a0910fa2c344398b9513e6437c1a3828710f64bdc8f183b9288e0d541a98f811ede2b2488395571a5e39dca7195c527b239545868b9513e6437c43c886910de553ca4b887d25ee2b24aab8e77220e34bca7195c527b20a1c1dc8f8110e60d4c1aa834710f6511c4358c4309025bec3d8815b24664afc78b93d1182246948a791a318d25024410851d14fe3b94a15935917c24c4c7918f27173a5b0c8818e0d27423acc5f295b717522ec272aca9110ea362c8228b9d23ce50c46348e55050e056ca2e96bb272a4a9272acc111caa2f8479396c3220638349d08eb317ca41fcb108ae123e2530c8c2933f21ae52ec53f562190f621ac3e2886909021ec43478fc1109a58846e5858b2b3e54c272ac8790e321adc72a93aca5ef553c437887d068e21ecb04886aa8935b0ca24554f90d221ac9608a0910fa2c3443789f32a9e3044634834710f6313c97b828723360ee4a4e8ac91a5e37c45868b9513e6437c97b887d23362b24aab8e77220e34bca7195c527b20a1c1dc8f8110d221bc43c834710f6511c7a98c4f18d2553c6088c4310d61204b7d87b124664afc9e891a5229e468ca0488210a3a29fca15935926262e748f3943117524d5a6f8ca911b16411443a96b7172a27cc86f95571cee441c69794e32b8a4f646cd88791ea62fc4621886910d612049608a09173a479ca1891e51e4e3ed45f095bb056229fc99190d71ab656e497884e125063c2a8cdd2f71b3621e4434886f10fa0d1c43d8f53189e31a4aa78c1117e2310c43592c114122c345ca89f321be21c456f8fed1d0239dc8cd8b0d172a21bc4388fed13e6437c56f8e811cee4bdc6cd887910d221f41a3887b1ea6313c634954f18222fc4621886b2582282488597ab1d1e57149ec8df12cc62e748f3943123ca21bc586887d10d20d1c50489f310d64b0488590df2f563a3cae288711fda2b7c43d8b95173a3c9c8f38be11f6a56eca618a7f159243728cdca91280a4b8c6c597ab1d1e598cae28b9d27b2479ca1891e51f6a530c56491f09be32b2456952f790f221a4437887d068e21ec7a98c4f18d2553c6088bf1188621ac24096fb2582))) (q (ReplayFast.packedGroup 6 0x21e4965815b188621e443f8877050e531c43487b11b362fc45ca89f321be2b24aab886f0336441ca1f90ef10e23fb40d181a5201e2b7c5f08f0f1dc63d4c63496d91e6e313c697944707360d4c7b38e151bce016c92c973b10f221c443794c7254621a424096fb0d1e553c93688471096130478d91df210e207c40e926aae77282cb9d8fcf071e0e2ca02952f27b23c8c87d8e83091a121c5869767243a2e7479391e529e230445fa93dd0f1a2f94183907f1c06530c992930324253a0e43794c7033627cc86f8ac9220e50fca02952f034606948078f6706a63854434805b24b20e6c19888711e1e056c14387b1172a49b474186831da23b6c90e81e72a3e13ec70193252b093a0e0d183531c2a0694807815b1ece33fc1cd9447189e21e47a98c43050e066c43892a32be63a0c6e08d5519c2421c423884b2b0a207c410881d17524c947148f4526ae0b7417092c9182207d4846573b941621a402d925919fe4d1c19894c71e6e31a443b8d9b17e22e544f990df1592555c437819b220e50fc87788711fda2b7c5f0905727c605d40b8817314fe38a48b78aa31da22e74a9791e72e764f6495690fb29e22fd45f2907f1e3a12345868f492a8d3c76505886f298e066c4388fed15be2b2495189f310d249b47418fb32a3e436c78e8a90a6074c0cbc94e8390e2477c8a88d5b1b0a3a0c75d4d2f82b621fca6381a3034a403c79b8c4f18d221e443b8ee31ea6066c4388f0f18860a1c6cd8bf1172a27cc86f8ac92aae21bc883943f21de3fb456f8be1254621a44358d2f09025bec34793f515d2454c9ec914f1e4643eca23839b1ece57d46f38847109652947e7838f2b0a3ad471b8e85173a3c9ca7891e517ea30445f283271a2657c494654a590f221ac438868f22a6453c24094a527c6468ca6e91df1bca20ec35691512b3e116cb308de10f82139cab5857d20413b8ea1a887aaa9f21a4240926d0982131c7dd51db97e2366c8fc4daf90d61a1c3278daeadaf52941a996d722654c4e4f9886910d6282496090dca89321dc5f09448a247448c9385375a1b248ac96f50178716405a852c9f31cf22b4c574886923d2519485290dca5b3282c57089f32cb22b24acc887110d24b64af74f9990421ab47cc54c7a98e21fa815ca0b10d653fc815504593e641144344d0da1be39e4bd58e7d29c6571479396531a1a5be2822d04526ea4c4aac4cba92b11565e73e8ae8ab132ec4ac45577866255dcacb53d590e64f5424091daa49b120492695e0a3bb110c27091dca98f531c1a0887ca98f21bca6388790a3a553c43e834710f620347718f81288e50227c0c28722723e04a4e964110e2174c34191c6a98f531c1a0887ca98f553ca63890910de21e483996d110f63bd4b66886910de21e4839954f0cce531c48496d110f63bd48d294c51bca1b0443c86b310de553c43487b1298e242442b88552c5a21f43339447209e421ca42843d0e4e3ba4b6e86ef0e8e424aa42c87910de511c843881d0d82553c43487b1298e242442b88552c5a21f482788452c820d4c1aa86b3296e21ac77a9067292e199cbb0917d1bce545ca428e8d1bbe3afc3868f81243e222c84d867d0bd640e2b66d06710d21ec433384432a2e522c9aa96cd2ec1469643487b1080246948e854c590f621e442b885510d21ec443885d3109a4d8c77a8fa5298a3be4bb096c112460fec38154c590e24d8c2e98ef52ec23e94b609484ada30d1c43e507390ea2e544f990df10de553cad994052f5643aca63907310f221a443e834710f63b8c1438e8f21de366c54889091dea416453f96591ea64b2c6278bf1188631a460896d1077252748f196b707462b241aa8ad3298a4bbc04b933104460ac415782dd25e22f84b0b925727b23c8c8f28f2726262c2c69581fb02b64ecca73900f227953165ca89f321be56cca0297ab21d643bc5489659182221a44358a092582415495c942b2b7257bc92b8b9d27b2479ca188ba926ad5b46437954f298e41cc43e8347121231a442b8855288e21ecad988710d065b44a158b9513e6437ca0297ab21d621e477182871d1e43bc6cd8f53189e2fc46218c11298a4fd45648ad2a98b53149ec8be11e464794b298ba92931531643d88710d065b4443c8ee310d21ec4b168ef50cce1124b2f883f0d6e4c5c8058e651ae242f481f86e91e9e53146f28dcf05ca52a499697089dc721a443b965f1dc541ce43e834120e553864348d4d1aaa5382839c87510f221bcaa7907310fa531c434966d292e0a34788887b1dea09248d4832d0f6212341aa83532d26403442a88570f16419cb1694470772527404b82a9056a0b6c9e2931d1bce1d74a459742ae434154b904ddb88123ba2a5bcef5296d46a6aa7886910de59b4a63887d091a41cc435905510d621e44349497051a3c4443d87b1288e49bc8d48de51bb620746e588490eba1d5c4228da4a96f3c64a5b579990f25e641c793e29a6b0e3c69a566d90ea21e4437954f298e21f4839829510d250d443d8ef50492123419387b10772199c7bf94472cda21f4839944707720a547bf887910de553cad994c710d250d443d8ef5172a27cc86f94052f5643ac89f8cef21de09242468a9117e2193c6d385510abe31a45858a7f2b8a59649ec8d2d1b3633a4b5b955b25e221ac5048ac925d24b0482a91a921ae2e74a528ff523ce) (q (ReplayFast.packedGroup 6 0x31a443e87b71ae2402c4f990df280a5eac8758b0b1cee21c4bbd951b1e1e359cae2855d2ba24f648f393ad2b4650c4945942b26ae37946df887d0f1e50d41248dc910f63d2ca9d5357982250d46278ba926ad5386a70948310fd538643788691e7211243db92bb0cce12346b8900b298e0744b2f92a310f220fc35b887d10fe06940d18f3729c240dcb27900f10f6453c9f18e65275a066c7e7883f10e23c3ca8952bba98e21cc95d819b10fd393e727886aa57721cc43e815b18d24aec91588691f6645846a88f3922b63fa45868b9515be27cc86f886f10e23fb47408e7708921edca6391c326c621fc4358a0b034a068ca418feb1f563cdc564900f10f2310c5ce8fd310f620fc35b949720ce4edc8f393d9175229fc9568bb121ba56dca6190412aba43f45f3943b220a3e74b6b8c11279d3e767ce96909fd74a8c4f988691c525d9c8028feb1dc54aee8ad88711e7221bca6392a310d221fca4192bb10f1456e8ad922b10d23ecc586886f13e6437ca63887f1592441ca1f95c51e725ce443d94832b7638a45ca8b9d23ce2b7c4388fed1d0239dc9ec94312d4a29fc621887918d22fc422487b7238621ac50590dd29863fd489791051c3a511c5ca94c710fe3ce4437973910f621cca4195bb1c522e7458689f321be2b24883943f2b8a479c4388fed14fe21a48ad8fb315be1edc22491c314164374a618fb510d63a0473b93d9286221e47a986b710fa056c0d181a5201e5b646218c69189e2fc46cd91e518224f74b6b84871ccd38764398ac910de21c47f68adf161a2e544f988691c3a38349d08fd9182238e40668f491521456ea238f3910e221bc434844910e621fca418879107e531c951915b1ea22c344f990df1592441ca1f95c52e7221ecadd8e29172a2e748f38adf1fda3a0473b93d928625a9435b81a3034a21f48078c6917e25c1c79c887110de21a4224887310fe520c43c883f298e4a8c8ad8f51161a27cc86f8ac9220e50fcae2973910f656ec7148b95173a479c56f8fed1d0239dc9ec94311ea61adc43e815b0346069480796d9188631a46278bf12f5e21ac5058d3529863ed48f28c112dae4f74a958721090e432ab83cbdf2e0e53c4bd78bf514162f94b428d3594fe21e44f988692426437469a880b1f414f7614388790d6e20fcadd887302b65b5c9ee80cd1f3a5a4415582ff060e48749f4969526495ebe43c887d10e21a3cbd791531ece453c6f28de71cae45a28e1c8690902470ab9ccf3710fd4aee224883f22b6586279ccf3910f93b8e7d08faa9e733ce41a0887e9e733ce4771887310f221a4436840510de199c3d88f991dd24aea79cc87f06823b8c5858b9513e6437ca63887f17c23ce4b9c8ac92aae39dc4348873091a21bc33392a320265d04a1a887b220e215c42a8c6910f2310c83394b71dea282c82c96cd234a29fc7148e79173a5ba4ae293d91e4e3c8ca4a8ae128923b8c79c887f298e5ce40d0906302be3d9a831c8691e7221fc7718873091a21bc33394c72e725d04a1a887b10f252dc4358ef5033e06843d883531ece40346f3805b20c6376cbb054499822512483f902b02a621e443d886f13e621a41c7979920ae511c99f8de52f4e530ca7c883721ba209caf2502b94fe282c4f98a91242640ac88c549590e6546c9b1917cae7321cc434886f10e2546c9b1855f0aba45f470793551df221e4b9c834710f53ce67718b0b172a27cc86f886f10e656cca0297ab21d639dc43f88771b362fc46348be1298e3a3cae293d91e4643ec1a0887918863ce4124824d048e3044a4a91031e4e476c9d083471c193ce643f886f1dc621ccad988690cce531c2469435189e21ec43b8d9b17e22f845858b9513e6437ca0297ab21d639dc1438e8f2b8a4f6479190fb1e722a44634887918863d4c77a91a520b229fc7149659173a3c9ca7891e517ea30445f2907f19d221bc43995b310d2199ca6392a3091a404c3c5878f286a21ec43c8ef506622c2ca8d855f2d66470497781b10196016c71b8d3724595ace5ca94c710f221a4246886f286a21ec77a90591c522e7483f8fed29862a444f98a7f2cb22b7cb59855f0d0621a4437848d10f23bd43d894c7254654348be90ab22b24a04b90839b280e3c1ab59ca0b15925aca674c87115c223348e08ce92d6e2b240af80cb19fe4bc4bae4f39a98e21fc77192a310de21ccad988690cce21ac23f8f391c522e545f08b0b13e6437ca0297ab25c6538cae28f2710ee43ac73b93d91e465b0c91c8e0f0f6229fcb8282871b3631a4a1a886b10d211fc437926f20aa21e49458b9513e6437cad994052f5643ac73b92e329c657149ec8f2318863c9c5ce92c114122a445f8887b189e53c48f28bf518222f94193878f0f161e0c83f9621172a2e7443795b30aba157c343886908fe2a44a86917d215645649408e372e4256248cf857d2b3d58865708d4b15924c4a771c87f1dc658841a08878ac4321bc96588689dc721fca418c4310f2056c771886f298e21fc0cd89f321be2b24883943f034606948078adf10e22f8443b92a310d21ec49b19621288e0d1c1a98f6710f638546f3805b268e4964b049067109a14cc5d48de12f26282c9b290951dea45bc6348b0d2a5e4784608832d1d9634c47b18de52f2a1e44a8f8e3b2772356c9dd562190de21c4a1a96209dc721fc1a0886910de) (ReplayFast.packedGroup 6 0x43b49ed96af1cb647e45d4903c9a972c2cbcf95c51f0e43149ed887918865abc7a98d4b19ba5324608910322123ec473f8ffb21fe533c9d091f9175240f26a5cbf11b3627cca0290df1592441cbcf96e92b8a4f6cb578869258253847f78a7f10da2a444378a092626352c8f3965323b644148848fb11cfe3fec87f94cf247656345d49592a42721ac5059213202e337499890a505ba0b8487693db2d5e44f4585902b218a53248f3887918863044b298f531b5144f6a70887d047a349c0ad819b1f5a44f2a64c87d29c2446ca6454c1a93e44928c2d4e110fa21d47f7953d10ee366c5f08ac913e6501457091d710e22a4453f965910da437c88396e910de2fc4885886910e62c341a394cd2f3e57147c38c4f10f2310c9ed8f532d5e4614439819b06aa53028c2c86b14124c4c9608d4b23ce0d4c1aa965328fe476c6088e5aa4272b845648a0b242627cca0291d714fe21b4548886f1d0a461496c553d90de21a43d688752a7a0a6c14c82870e4657b2a9ec86910de54f4a70886d0cce1eb4246900b10fa21d411e88712216513495181a129ee215442b944706a60d047b3976310f2379cb2d883f1eae5d4c6bc8fe528b55136434886f089254f4a70886d0cce51343d6848d1ae221f443a823d10e20ee41c0910b288e0d047bf931705760ac415b825b266209e443590551fca3dc298bc9f3280a437c5649107262e2c2cbcf96e92b8a2a4453f965910da21bc57091d71f0e4f6c4388869221621f4a708875068221e47a98c43288e50d462787ad2a7a123422486671ae2402c7f78bf117be57541dc886910de3dfc43e94e1047a0d041aa8353288e1eb4246900b07020c9c80688690f5a123422486671ae2442c8b18fe52a554036435901725de4cc480696931a820c2c9e483ad1f5e55cc0af93c51a2a4f02ab9c86b2db2415cab98edcabab3044aea886f221621a43d6848d0892199c6b891631fca54aaaeac86b141640ac8f396531f06440c8848fb11cfe3fec87f94cf274247e48748c0324623d4468e8bf51b2656e4a2195d4abdb21f443694e1047a21a422497631c1e57b4b1755d5abaa438298bd53d10d221f4437886d10e20ee4a708875068221e4b2d848d0f5a4c5cbde8d3f1efe0fecb354d3f90da21d4a7097bd10fa54f4437834110f220fc434965b0892199c3d68d3f2c5d54f643a886910de11243d6886d10fa5384439953d050e1c8ca418879107e58bcbde553d93e650145488a7f2cb221b44378ac915c2475c5868f8721be441cb7495c52f3e4f6ca70887510fa21cc434887102b6550c0cd84490f5a442ca238355068253044358a0926264b046a591e72a7a21f4436887329c25ef41c5815b047a5b640cd886f070221a41aa94c110d60d041a99447068e313cb998fef07725b847368c111efe470c5ef8fad1c060e8415d92b4aa7b54f46b891630dfa54aa8e1c86910de21e441f910b1ea6310c22487ad17e2594c7c18e5b23861adc8fc93931ea14ad615b92b52646096c04a93de9b53476cb91d10327425c8a671ce3319c5597e70c8ce2a43f491c6714e339c66491a9add35b248d5c8ea6793332e453aae2718eaa9a8748dc7eed5e31fb551466939450a96b2fc46cd88751fde43ea700c7c31c0155f64f9940515c221c443491d728d255f4a5a8fdd2a69568643b883f2b413b3e43981a5018a3b3a727c1fb1c9d590e56495e2a5bf29fc434886b2582282458689f31592435abc5d14f285155de438819b050e0ee4abb54c7952227ccb2c940525d2486454889f32cb2501457088691f0e4ba4a639596a0df21ac270906eade34fe4b7854c199ba5302bc6d78d0ee243e2a8ac8710bae5452670c1071dcd339e6738ce12f15442e43d887f068e21f2b91d0ff1bf65c8a738ce7122164ba496f8b0d2b662a42ae6d0df22165eac9688ae11ce2565cae6918523d143f66cd90fc9cb74e8472d91091f62590c73f50e1a1c2563299dcf211ff648bc716529190ee379435a9290ac87533c87f8ffa9b5f19446d750e1abde435c5cf90e09c67437c7199404a6b75c4cbba935a9c5b318c7164dfb98c237ea87fcc611c59479e5cf91e69f6331a47d84f839f0643faa82d50521fd3c8e79190fea1f73e0c87d54e3aa0a43ea87ed50521f939f673e94e2ab3b5674a71550baa16590a88ed11d10e955deabb8870a687174c9a153d5891a4f5283ec38920f95b7e33596de9edf3dbc43f5415a82a21aa691cd232a69336666c933a9a8f351c6a14cdb99b6487a79cc2bb23f5549e43b883f2a4d499e43b883f0e3e499a822cac913e629fc73c8ad310da4114437529190ee1eb4a4492912615531e6728fdc9f130d1c43d4fe5a9c221a43db8fe4a9672a8c55294b31f11418610c9060a217442ca024fb3a132561c6f254e1a9c221d2815ca0b24262a4453f886d13e621a48158fb31a95477622a91dca9c321fca7094c710de3ce4434886d0ce24a8caba8879068221f2a70c87f1c1e538295dcda72a355386a708f3910de4aecb2f88690cce11243db94c7254621e42468d71107e36a2a70c87f1c1e4aec43788690cce531c951848d10fe3ce422487b71ae2597c43c883f29c22334a1a94df2ea6593c43d82871cca4eb41728dbf26464ff485554e19e7221e435b886f107e310c5ca94c710d2112495d8ed329c256cc43f8e29173a199c951848d2026))))) (q (q (q (ReplayFast.packedGroup 6 0x53841dc819b299a511cb0d935f1d7e21d4bd1835306aa313ca3f8c111b160cc404b93412af253d49654d8ba9c23fbc437886918864edc43b8d9b17c2442c7a9900513e6437c5649107280a5ba4548955717e221ac6c584812bc6495c5d490ed21ea5abc72d91f9207a3f6c58687b110425b7c8439720a88721f4a2189f321be2b2488394052dd2364458595c52f3e54f4439855110d221bc438867117e221f488594e11ea635141438d9b218a310c43a8ed32546067c735957510d6282c5f08cdd28da51dc6278c111d3e4f6cb57910322123ec473f8ffb21fe533c9d091f9175240f2769c8712a7a36444398d45050e0ee443e886910de431428f85512216586ca238ed3088650244059245239d510e1a088789d3f27cca028e9f288655f26a2c86f10d219c443b92670f5a11246a24d9190fa3644438819b077221bc434953d0ce221f4a7091c3050e533443a8eab012e07ecabb90511b8a37bc75f93411ecd37be6f7819b10de0ee4143961b288e147c7c592cd1042371a755c87d10e2470ca66819b10de0ee4143961b2216511ca9e851f10d221ac7558443240221a424096faa403453ca044d91868221e2755d53d10d221ac240887d10e2470ca66819b10de0ee4143961b2216511c28f86711d5636448a794089b233e2c434886b090236449004eab90d20ffc75551c3aa7a21f41a0886f10ee56ec885553d90de21f488594e110d221b41c0953d0a6621d411e91c32c820ee41db947d091a1a0c2e98fa52efe1884ae1910b2a7a14cc8e183b92c8221bca3e85d31faa356c1db83b329c221f443a823d10da349c0ad8dbd29060e6cb6c8879288e5d44ba9908f2cea38dc7d68f750662527c9f355c3ab86546c42a88571c1e461ca238879211e4d3c7ab91971dfe49b2a3ed1c3076e0ecc1dc964129c221f443a823d221654f4299886f10da21cc0ad8dbd290651f41cd96d910f2511c1a983552ea2423cb3a8e371eea0cc4a7a8e751c2a3d9c0f181e7278a024cb4a93e71d7e53b41748877107e5bdc8994f75a2162034434886b09021a3ca2b8f6d1bca3dd420787c72a5235cc2e1919724d9470e43e91c3068221e28e1d4e110fa21d411e910b2a7a14cc434886f152227cc53f965910da0e0486f8ac9220e5014b748bf11ea6470c77a8d0b286a313cba982871b364aec436953d10fa538443a823d23865d4c143943514fe349c0ad8dbd28a251f4a418fad2db230441c5944706a6310caf7833129ea3d9c7e18093298157be6cd8c4f10d2342c885886f1dea174c333848d1ea653847f78fed13e6437c5649107280a5ba4aab8bf110d628249608f5f25722ea48f490ed2d3657bcb1f94b51cb647e481e934b17c248dc3d68449107e3dac80592a11cca35c49b392e7206d4aee58595c32576546cbcf95c510aa215c86290570abe461c621835306aa48ec19894772dce3044adc95e31fb64f6cbda88690cce123443e910b0f5a112441f900b1af239946b88f571e06544cb0a57b597c25abc88191091f6239fc7fd90ff299e4e848fc8ba9207948ee43e94e1047a5d4c8628c430702511c8c389f321be2b2488394052dd25714bcf8c4f10d2342c341886f091a442c7a98fef1fda2a444358a092bde4b045d4969b2c7e52d491d886f0ba621a4333848d22161eb4224883f20164a846b8903722fa1afcb5c523b97c240f48ed910522123ec473f8ffb21fe533c9d0923b182256343c587832b2654347ba97b521ae45f435f90f8abdf27cc434886b2582282495c8a911d0a57bc75a95b92d6e2b7aba9c86f0ba61a0c88594e110d221dc41f8f6b2ea635642af951b1b7a388a8e1d4e110fa21d411e886d10e6056c8e18fad28fa5b641a983550716411419894f51c2a3d9c90e8093224941168e1887d10de54f443994e110ea0d4c1aa947f1822520c6218d9b068e313c4f990df1592441ca0296e9161a5714bcf910b1ea63fbc7f68a9114fe59645f88a09208a2ea4b4d963f296a396c8fc950926962f84ac98f392986066cbb54f3990d221cca70887d047a21b4a3e8287175221ac1a9835528fe3044a418c431b360d1c627910b1ea63fbc5488bf11efe396c79c82bb23f21ca4899934b23ba5adcac995b925bd470e436887d10e6056ca708875047a21a443788770f5a112441f947d2db20d4c1aa838b2c5e1c8c8e194f520ea38547b38fc3226648740498f2f1e064c8c0f395caa38721dc43487ad10de20fc43e844910e6538443a823d2a7a21b4a3e962f0e46056ca23948317be0d1c62789f321be2b2488394052dd22c34ae2979f221636f47f78533152229fcb2c886b14121204347904527b62ea4b1f91c3182239b4193877d24c23dd4bd98e3705b20b3c9488d5b0a3a3c24b70935eab97572ca44553da9c221f443a823d1fde54f443b8d9b050e2f8443883b915c229fc43689f321be2b2488394052dd2555c4378bf122164614a1a8c4f242621d443694e1286a313c43788712a7a21dc43e823d1b362f8456489f3280a2b848eb8a9114fe596486f91072dd22fc48858d4b230a538443e8875047a54f443b8871077221b4693815b03363eb4bde96d907165734198809729815736885886f230a21d443e970310f23d4c43694e12a7a21dca288c11188621a49609435189e366c5f08ae114fe27cc86f8ac9220e5014b748a912aae2fc450495cd26ea) (ReplayFast.packedGroup 6 0x56646ca965513ea282c2408449080a19c434784bb09823eea99dcbf126762fd4ac68cdf22c234747629442a677440c5f890e92742396ca678c5d18be443440a83691f624c3c99d8e7ea9c7538c9a59442a29b563467396f0ab7f05bc0b68d1a9a035c4c548886d14fa4014b2a957aa3db47b443f543ba8763404adf4e6f941239bc8a6886aaaff282443595992afe348aa3dd65323b5448e89190fe9f1f21fc43e834110de3e3c43492cb10f13e3e43e94e110ea08f47c7838f28f53e3e43e815b06a60d547c78e1529c221d4a7a8fc3293e3d9c6a18fad13e6437c564910710de584ca1f8adf2cba3044abc886927aa4d8c7f6910b109a0d1ca23823d1fde310c43c953d17c2555c54894052c1214cc6de91d714164254bdb96d9175253e4848947323d20e2c7d08e370d86203c876969b2a6a41847429581207a58fc86d8a7f2f264764bb88d0b229e4bd422c93baa1b721bc7f6887d068e313c8858f532a7a2f846a18ac913e6436cac990fd2b1a3acc72d57719a9a4914bb8561390fa0d4c1aa8f8f1c2a55e488593d5109a0d1ca238879033614cc84a961323e63e5c43e961310ea0e3ca70823d28f53e5e43688691f2e342ab09d57922164f54a23887d068e21e443a8f8f0a660d4c1aa8e1510d221bc9b194e1047a4b2cabc910b109a4254a708dbd2c2653e484886832cf64d0a685c86f2af2442c4348d0b2f164d0a7c7c86f27aa21f41a3944710f221a443584812af21f14885884d0a663e3c347906f1b464254207858b240941d6b578f2728854f569ea886910de4b2c43c4f8bade24fe47c553d590e2066c43e835506a621d488588791a8621bcabc94e110d2056c9ea9075284e53d477a8f671d1a37a466d8ebf0f62545cbb053d590ea5384438819b10fa5edca2388792af241f443493d5221621bc43587c520de45c4435886910e2066c9ea96fb10dd45c68a78de50d82413c42488450f62421c37e881d103e45c2b85cba92e1550a64069428ae1748dcb854f8b9d6643f472d570ba1fa56347598e5aaa7b21fca9e886f10d221e443e970b02b6369c43684490ce220fc7128f8b0f5a3a842028f3127695c2e4378879107e5c2c84488690892350c43e906b27ee19c471293b71f4e3e2c43892a303f6550cb728875012e0cc41dc970f2f0654e4828506b90fa538411e8874a7ef21f4a70886d070221bc43c883f211255e438c88690f5a11246a1910b10ea53d41a390571f9e47eca23835306aa3d9ca7c8f03054e0af470a8fc327ee336c83596e11d5a21c46ad8d71109a14cc9dd95e0a84f4f443338e74ae1754f4434848121121eb4437844910fa442cb8581671b4e056c436942726f2389426384c51d463a84922570b90de21e443495790e32538443e87ad2e1612043e290890892350ca438671236e4edc7d38875081221c4b2e81fb0f3619346708ecf268e3d9aa43d5790e32538443e970b2112350c437910b10da21d4a7a948723f60d4c1aa8f67054e0af47e18e152ca25822844c87f10d621bc84488692af21c64a70887d0f5a21ac240886f0892442c436815b2a7a21e443a83472f7a3f3c8fd94471e065dbca7c96150ec23ab47b695211ae2402ca16553d868221f26a1c87f10fa350c1a088789a8721a4abc949710dd55e6abc887e9d8f30046018f852eda3f5c3ba876f104e3b1a9d8c6672761488e5f894992ca63c8c88191091f623bc47fd90ff299e4e848fc90e92462488c5fa92f11a865632abcd579068221f2abcc86f10d255e4338887d2a7a56cc439816729c221e428f8d8b258206940d18ea72aea21d402f8821278e4d1c2048ed4aaeb21a4abc887910de19c496092a32aea2f845f8935f1b3654f4ad98b0d13e6437c56491071b1629f473c979f2dd25714bb393db2d5e21cc0cd88711fda21f4a7081a315be442c7a98c432626530c8f388751fde594c8ed8e61189e0d4ca3f9420a58321bc43e953d2b6621cc0b392c104023b3c8f980c91ecd4b06434887d2a7a21bcad98873161a27cc86f8ac9220e362c53e8e792dd25714bcf935f1b3655e443c910b1ea6310c5f894e110d6282496092b9249a3fb49db946917c24f6cb5788751fde3984b9b8c4f06a651fc608934910de511c43c9579104249346c5935f050e147c434867122160ee4b0d95452092110c8a783ff1da94d2656f93132986479cb2991db1cb54936434886b10fa54f443795b310e6059c926935f050e55e443c851f221621c41dc94472c3620846e39049101a3db49a454219822396a6c5d53d29c25eec43a535faaf221bc88595bb10ed55e6a70886d2a7a5eec43a5443a3f2396aa9ec87d2a7a0d0443c553da88e21bca9e944310d24edc43b957910ea46740d181a510fa5384862935f189e0d4c7b3947f1822362ca7a92caa6bf0d1c43e557993e6437c5649107280a5ba4aab886f28863fb4abc8adf23ae47a4876953d10d24edc43b8d9b17c2442c7a9919d17e221f4a70935f076e313c972944706a60d54621887517525a6ca3f96af1822396c8fc903d28d22c342028821210e50848a5535f90de510ca9e8869276e21dc143851f233a19c443e94e12c364d7c75f95e3268221d4b1e94f52595578ea21953d10d24edc43b886f10fa0d048ce94e110ea53eca23835306aa313ca3f8c111b1555e6a21953d10d24edc43b828710de147c8ce867110fa)) (q (ReplayFast.packedGroup 6 0x193485a925d17c234647c0887ea2df20346cd8bf110da21f40ad8e0f18862e548f68a9110e23fb456f90e314fe39ec90c924b248e5dec877851d246a511c1a9835522ce3f1c5f08d199c5241d2af4c87d068e57a28c4d1891a3157a643a887110f614cca2397912bd22424321864d0c9e3bd48b79067109a58dc6f0909524e63be48e4516fabd2190ca0a886d10fa383c621979110f63d4c62791ed152221c47f68adf21c62e546088bf11b360d4c1aa916f1c2e2824b89935b2ef643bc43594e32b1650ac5d490f4a9c7383caf48bf1288e21c47f691ed15222824b89935b2ef6515c8f68a91282a29fc50496552e2621ec4388ba92b1650ac6cd97911dea310c7a98c4f1fda2b7c5ca8c1129325bf4a718be1246e4a8456491d71d0a5664abf8fd3a1f227d478c9168a2df21c48f6853310da21f40ad8a911fda2b7c8718a7f1cf638a40d28fc31592403cb54916f1c3221acbbd8fd321de4f649148ba9208d57a6a0a886d10fa056c43d95e92c1221aca068fc4abd32e548f68a9110e23fb456f90e3161a39dca0a886d10fa056c7078c4310f614ccbc88f53189e07946088bf11b360d4c1aa8fc52bd23f1ca068fc91c524e7443593d924522ea48234dc797c241d2823d2a31c5242646a9d2372856538a7ddd713161a3eea93bc87d068221faa0ad41524ee354c43e97911042147c43f91a310ee20fc35b904728365e128d8c1e502b6433476891b0a82b49dc2d9979110e2567c43e978510fd49de93b887d2f223044a0a8dc710fe0d0443e4dc79886371c6b2887717c25e8c43d90671dc1371e43e97911822371c5f88c431aaa353499f973f10fe066c43e851f23da40145ca8a9129b25e8c8888d9b288e0d4c1aa8f67227239a443d8c4f159246cc9698f691bce3d4c70c965f17c255448d3864d29265564b348ee71cee2b8453e92cb14124e8c4fa8e712efd371e43b95bb29f621ea814d35520513b8643e887f03365e8c43d8f53189e35546a6933f2e7e147c5ca91ed15225364888835306aa3d9c89c8ac925a63da46f38e192cbe55448d3864d29265564b348ee71cee2b8453e92cb14124e8c4fa93752b8a4f6c7705029a0525d82a0ad277282a5e42770d005172a2a4453e92cb1a0259544fa8ee12c2248a47938f8aa82b21fc43e91a310ee411cadd93a6a08f21fc1a0887ca29720846f292450806452c82380b327a621ac3479414a34721fc0cd88210a3e5364bd194cd288e0d4c1aa913910f6468c6e38f69080616dc8a59046a23f21dc8b694e50f521adc88f53658f52110439b527790fe49dc9b2914d10fe21f4bc88f9927760d1c43d4f99a4ee21fc8f68a9110e23fb456f90e310fa5e444108b95182250ac7cc886b141602ccb89935b2ef643bc96a8d51080616dc8a58b0d208e5d9cae293db1c822e549148c4310fe3d4cadd8be126763c9c627970a9c834cec43d52d5a5aa5e446f292771042147ca238e40a5ab21fc43e834710f54d9643b95bb286a21ea9ddc87108b235546a696090a66419c426934310d64eec9b280b325aa4a8caac902f1c8d3e668a696091f31411e410851f219a496c8238da72aa14cee1a3887c9f3321fc43e834710f53eeea349767219a34026b2c83f0f521adc6b251159a8e5d829b8c86b24fa282c5869370a4ef21f41a0887eaa0b0d0443f514d90fe21f48a6834710f545368a6886b1416541443b8be124ee2fc443f887d2f2230441a38c43200a313c8f68b9510e22b7c7f68d9b15224d6cb89977b1ea6438c877887d28ae41d443a887123da49f443f8fed15be2a441a983551a36503453e92cb1a0227d488a545795be47a456491d6a29b21fc43e914d10e24a7443f950510ee0a1c5f0927717e221f4bc88c1128ae0d1c6278fbb13ea1ec47cc933b0f0a5434bc9533ba3da21fc143945710e22ea42998f530d1e366c62188210a3e2a4499d887f068e21f299dcc4f267643ec9ce864f21a2370c6f285631c823bdc8ac87f51c4d43ee5ca9499152221c47f68adf21c650acb2991f91cb643ec87a90ed28c650fc5868e330c9e3bcc4fa4fbb9b3650ac43891ed17522e545488fed15be438c71994052ef643bc87a96af1ea6310c72d91f92ca652648f48ac923ad45361a3887aaf274564bc9539d961a5714564939ca8af21c4347851f22a6515caac87d31cd13bce2028dc2adfb366c54888711fda2b7c871971326b65dec87796fd1592475a99dc87117523d4c5488fed15be438c8028b9514fa4b2c73d89f52c6238ccb2c977b2af6495c87794992dfb4f64b5788711fda396c83a91f928d2594cb7e8b0caa0b49dc43f887d2b765e126ddd78510f93d66410883f0a3e1adca238f58a4ef21f41a0887eaf2321e4bc8887c99cf4d2c673950aaeff571483a4d9f8f521b6c35593f2a8af515c8a996411b3d3c6e43886251e1e056c0f290cd1da24a8c0d281a31e365dfc8a9900f1ab6590443592771b7541d69ec9074af5721c47f68a7d1cf62a44436900524965eacbbd8adf1592475c8f48b951752526429990e321de4f645f887a9182251a491b8f272a0a440c99d8c4f1de64534acc8d952caa27d45058a090902112420286710d1e3eec25d87f9098a3b7a8a6cb95175248dc43a94c3229a2fd487493a126663ec473f8ffb21fe49c479096f51802300c91896d522413eee436900514fa2b7c43887a91522) (q (ReplayFast.packedGroup 6 0x383cbbd8c431d3a2f84acf8ba92a2a47a4a4c96fd29f6313aa8acac923ad567e438959f2a2a463c77c8847226e598274ec87127de174c9508ef9226e526c2af8f5f1d3a209ca74562790fe520c43c547b90fa51ec43f96271e6e313ab13d79110fa056c43f962703ca411c73a8e2901664b946218fa9182221f443f939d172a48a47a991ed152221c47f68adf21c62c3473b93d91b362fc443a8ba922de3c6c6a9547ba9f621ea823c87d29f64e745ca904717525262823cc4f25ca310cb138fa92f2230448f6887110d61a3c7a98533172a2a447f68adf21c62c3473b887d10fe4e749ec8d9b17e22ea48b79047219a02e405e963ca5cb520c43f56279f523d4c43891ed172a2a447f68adf21c62c3473b979110fa056c43f939d27b207946cd8bf11822589ca41887eac4f310cadd8be12d5e589c0598e751da24a8c97295bb17c2310c438942910fe21f45ca915317520d1ca15949928f54b965058fbb20ea0d1c6275627ab762f84621887128523d4c43f887d17e22e54608886b14122ea41a39499189e5bf2a3dd47b1cb54e768f68a9127393ea643f948310f15e468f6887110da21f47858c1110fe5e447d486650aa2589c4358a0b24fa4b944369005152229f473d924b15be4b2c4fa96592af621c47f68fb91d0a491cbbd925710fa2e5487190ef1b362fc47a98f29189e371c862887c9b8f310cadd8dc6a5cb0d1c43d4fa9972a47b454888711fda2b7c8718a7d1cf621b4802924b248e5dec8779791259627d4b2c957b24ae4f646cd8bf11e163044586946924523ea48f6886d200a2a4453e8e7b24962b7cbc892cb13ea5964abd88711fda2c34a3492472ef6495c43e8b9521c643bc6cd8bf118223d4c97294fb188656ec6278dc69f5321ec6288fa918862b246ca94c327f2339c87e91db22064e84a67910d1f623bc47fd8e2d245e3c845fa96f11eb22f82bc8c87d218a21e272fd669017a58f2785c87f1e16397c43b87190f525e44a0a886d2bd221f48b6815b033652ac43594331bd60d1c43d4debaec237ac77a83531f8d5ec643587c51bd238bcbd89760ad33558cb4c55959dea3c64aca4e5faf22505443695e910fa3c2c6c9c87f295621ac3e297a310f621d40cd815b222258f41a983551bce09347e392951dea3d1cbb0845d1ef93c2ebc88f0b1b263c2cbc8887d2bd2397c28e887d101a335c43f4e5faf4621ea6c9c87710fe1adc41f941c99af066c1dc94cd050e586ca2394089e173c2cbc8941510da57a443e8cd71b26397a785c87b10fa0d1c43f4d9390ee1ea441f91ab088e1dec3c4954b10fe36246c994ab1e15397e43a886d10fa21fca55886b077221dc35b87a9107e45b48f68e0f1d122154321864f10ae3bd4aa9944706a60d547b390bd297e3a5c04a8ebf264646fcaa58e651e9a104475155539df221dc3d4886d02b607946f38041049a511c8b48e65252a554c6f28f471e96397c7544e8990fa59a405c80bd2c79335ea0a887d2bd25e44888886d02b607948f6887f033652ac1dc94d9299a373414394fb2c7a586c43583a110f6379c66a8cd7017a0104a238e891f8e42640f0864112122154327885703fa07c47df8ef5121221ac35986ad1bc235dc6a6844f278610e43bd90371e153efe7df91a721aa4b1c82f8cf11e963d9494a903f1bf23d1c78285c51d453efe436804102b607948f68fbf1e96485c82e90d52812202c8a795232ea93efe8438d779bca103c7518d771f7e21d488b9554abd3505443697912bd235d443f88770f521adc41f8e0b0ebe1c646b291b1223e207440f887510fa056c43881e5068e0d4c1aa887b1ed214ccb04884d1da2426443590b1281a47f442b8fc49aeb21fc6ba97912bd221dc35b883f2839447e43b86b7107e447ca418517283646d2a0ec87d1c1e511c1a3939310f535d643f8d7510e9396e43d8c4f1ea6396a84cd2a30c9a43326bad41510fa383cbc895e91aea355c32088550c9a193c42b909910da056c43891ed03ca02cc768940d1e1e21dc35b87a9107e45b477a8ef9283a3d2c1a98f671f86336475f8ea51c3e4354b609471258d42661a3887a9aeb505443e8e0f188621c48f68f0f17e25e44af4916d17be21dc5488fed15be438c53f8b95182221ac504868f2e264d6cb2a977b21de35d442a864d0c9e215c84c942b288e0d1c9cb887b189e3d4c5d490f51fc25abc72d91f92ca652648f4957b1fa639ba6bacb9523da2a444388fed15be438c504935b2e265dec877941510da21f40ad8e0f18862fc4af48bdf10ee0794bc88c11161a57146ba8f4b068e0d4c1aa8fc510f6313c7e380411ea638a4976930f20e935d670797912bd221dc35b883f22da35d436d86dd1e6e5b226bac87d1c1e2fc4a7d95e910ee5e4435b87a91aea3d4441f93f30e3e47b45488a0926b65c4cbbd95c5172a21c47f68adf21c643bca0a8a7f2caa310c8b68bdf182221ec6278f531f3a41d44fa9234a83b45b477c88770d6e1ea441f887127e650746c08e652d82356485885a70fda1fd4a6e4d5790da21f4a06815b1f893f867a893d71fc148d67379468abd321fca0a886d2f223044af491b124694626b0d9408a36321f44389639236202cc8c4523590fa0d1c6cd8bf11c1e310c5ca91ed152221c47f68adf21c629fc73d92192496491cbbd90ef0a3a48d46ab8d4f10f6313ca2b916f0c82) (ReplayFast.packedGroup 6 0xd547e28e531ed23f1cab48cd32a0e04ecb34839907363974b8d8e511d75452eb22887722965eaca66887910fe066c712911129b2511c1a983551cbe4b4c70d8f692aa21bd492d514bac8a21d48a5834110fd55a6ab48d1aa29721fc8a5887f068e21e44108c4317c221dc43f944706a60d548438f692776366c8f6887128525eac7f68adf200a2c3443f8c1115222fc48048a7d259639ec4fa96311c665964bbd93a52af65714a3493db2d5e396c8fc8ba92079452e1a3887aa77721c4a1497ab277658248a5886b1a233f0c6889568a01321c48f68533047a07940ad8f1b1b7a40247688de510d6103c76f564590fe59146dd887f1cde56ecb65887a9b7721b4b3480b9017a3d9ab22ce6f10f21adc41f887f2f5647b443896451cde21fcadd96cb10f5591643680490702056c963933d21aa21d411e834710f636f4299944706a60d547e28ea1272659147e394f51f924a8c7d9886a9cdf0d0443f5009a9ea4022bd5c87d10fe5eac7378dbb2e0621e48b68ef91dea5b2c43d4dbb90fe36ec0cd97ab1cde21dc3d48f0b23da5c0c43c96d322da20fc35b88751a4e5a9c73788772b765b2c43d56a790da07940ad94ab03c221ac7e496a7093642e4709936b0e3e0ee4a7d87c722fa511c1a9835510f64e4c85e8ef51cca379c208963d297e3a8c04a8ebf26463d34aa54dbbaf5639bc4388dbb10f245b49e286db1df245f4a239396a78b21fc9e288751cde21dc6dd88790d6e47b4bd5887f2f0a21b441f941d22da459438f917d10e229fcb698c430ba63fb456f8bdf1e162e545488ef51ea639949948e9d23924ec44358a0b1ea227d4a53927d2e264d6c73e959723d2304438c8bf121c6282c9ad886b24fa39f4877887f21b241d41a38c4ea78b0d1c43d5165af56349c737887710f220fc3d48f0b22ca42e475f886b281a0d4c7e193c4af0b56ecbc24dbba90621fabd5c87f10fa5eac6dd8e6f274e21dcadd8e8910d95eae1a0887c9b7721fc6dd887c9e4f2f7c793923725fb2f7c43b91f921d24bf47a84dbb9b76056cbd580bd1f895eae8f68a911cde21dcbd594832b7629fc6088b9525322f7c43c88751aae2824b2a97131b76367c7a98c43161a21c47f68adf21c639dc9ce93d91e163c6c564942b1e6e313c5d492229b3f39bc43b88790d6e20fca0e57ab9e6e21ea6ddc8711cde21dc3d4886d1b765eac8b686b71042367c7e5871f2f255eae58691ed10da4a6473788772b762f7c62297aa9b3f21dc3d4916d107e1adc41094291b3e3f2cbc9529990fe21f473788770e323c2c94c928329564f4cb345283a50639bc43b886d24ee56ea94cd28310ea5824435929902b650347e252999cde21dc941886d068256ea941c87f10fa0d1c43d4e6f90fa39bc94192992a0a51ec7dd8f0b10f2364c8338ef526525b4c4368d470aa219944109355291640a48219629200e462c9f08eb70b063ac2a82c87b253221f2b14c86d1a8e410c332948b0b0e197a941cf0b28f63eec94196292a0a21f2b14c871109a174c7d285331c0258dc341963910f2419cb698ef522fa3be4bb093292c524e448e485f30bde1e949a1968d0d662074a0d528390f621fc1a3887c9f773eeca82887c9f7721d443c887d28f63eec6c98879250621fc43e8fbb1ea6310c608886d2b762f8492580b9017a3d9a925ca7d23da2a4496589f52cb239ec436900524962c346718ac91fb9338e8f68a91172a29f44369005259627d45868ce31cee39ec9258e332cb25674ae293d92532313c9148f271f16468c43f97111dce05bc7b351a3941247b496589f510da401453e8a9123462b2476b53d3a7a64d344354fbba8f64a0cb04886b10fe3eeca06815b1f893eee58691ed152251ec941960914164d6cb89977b2b8a2e5443f8adf10e23fb443580b31f7648a48718e7727b249f443c8f5318863c2c608886d14fa4b2c80295bb13ea3e445f093f92a165bc487e8eb322064e849998fb11de23fec9b89122a50721f443d834710fd39bea66887ca8f751ec43c94cd10f951eea3d887ea5d32b847c392e91cde4bc44fa92832f0d52cea7f8ce529660c94a29547ba3da2a44a3d887d2c3652ac504935b2e2621ac6e6815b03ca533462182872e7e511c1dc819b1ea644446cd8bf11e162e5460897a32c7a397c7bf8e8f189e379c66a80bd09361a1c1d081e103fa07c4a32887d10ea06dc80793232db2380aa32cae128ca147c73494eaa8cb29fca3281f103fa21f40ad8875049a4a54b6c8f471c064ddc944917926460c9412f9071222d51964fa946517c20adc15f929aa8cb5c4c56491d71522487c877953528ca41d4742943d26e9586e143973f28f621f4a23819b0772586ca668f5317e22e5460891ed152221b453e92cb200a56ec28f88211cf627d49258be1283638cc67196590d5a567487788210a3e4014621961b10fa44446cd8b952f4658f48d19643189e379c05e816f1a9a495caa88db120ea5564a458b0d25d15cfe43d929910f957aeace8e7d19ca4864af55299868e21faacbd597253255eaa9aca912caa54d4b9f97009cdf39bc90c957aa8f721f4a3d96272f224ebc43a547ba9f621ea9d7c87d281a21fc9d781a51ecd4ebe43e940d10fe502c9d75627ac4e3d4ca3d91ed1dea5b4c78588710ba61a0c43e97911bda21fc7f68adf17e22e546088a9110d628249f7971326b6)))) (q (q (ReplayFast.packedGroup 6 0x57740ad91ed03ca3b44b6c83272c7614cc43596691dea5b4c9f7849b1df2511c85e8fcf20da452c43a887d25e621fca4180c104920a546bd8303061e57640ad96d903ca0c9cb1d95dd23da0ee40cd96bb2bae07846f59591036e3504a114fcfab165bb47e7838b1ebe3994855916929ca38dc6f28e3d081e57ccb3e5669a0da452c43a887d25e621dc43f948310f2030412482951af64a9caec95dd02b647b40f28ed12c7614ccb3490cd249e582478d94471f8a0e6c6f3804124ea3d1c9cb911f0f0e1df43c68e652dda406c72b8fcf2c8d447e43a914b10fa4bcc43b906d10fe520cb1d95d92b7621e414a95dd02b647b406081e51da20c9c29982492a02447c8348f4b1a2e461ca30933ca72f452c43e887510fe5764979906d290621e48b688770d6e20fcb1d95bb2bba056c8f680c103ca3b449cb9552a0db21b4b1d8875229621f4979887710fe0d04add4e59952243e4a0c8e58ac7721ecb1d887eabbb452c43e80c123da21c4aee887f033641b493c81e502b652ac0f0886b03e207f443a824929065b6443c8ef52e06353c43b8327052a0ee4a23916d1bd6504cac88d4129724c8c71b809527d259da6f5c8772ac621e441f8ef520ce126c38c87a91aca37ac77c917d2dda47247e797ad1d5d353e979914aae0721fc43a95d9229549e6836887d10da49e443b97032b7549e68a5887d25e621d2836c87f10fa0d1c43d55dd90e2452c43e80c12cd221b443f8875068e21ecaee92f320d9478e8f1887ea4a3494493c4f279e4e353c874514b90fa452c43f887d200a3a54b2297ab10f621d46938e4f1dea42b40cd8fad215a21ecb2291ed2f563a54802887d1c9e1a1c24d85512a92465471287c51eb93eb64368fad2956056c71794d91ac60e84bde4e2f9a4e21f418c81e5009238bc3e28de723ee3d1c68e8f7c9c5f3d9c03d8e2f2e7a3a4a68ec45d2ec13d7643f8d631e8e3df47ae875d0eb6453c8274e25ac8a21fcbd58e9510fa3894856819b10ea393c69382871a3a0ee4a6c9111288e358c7b7963d074233d4bde92490dea386abdec287033621f411e81e52f7a5b640f0826319da4dda8cac87f2f563a5443e90ad10ea5c448ca8f66a15b47b4bd596451d2a401443d887d10ea08f4727887f0d0e42b46088a9110e22b7cb04958b1fda174c2998bf1050e366c68e8c431b7a59148f6900510f63474438958b1c9e1a1c2a8954928523794a23978e9b7b21b40f2804902b636f49868f77288e0d4c1aa90d52b0e56fc8a78dc11412454cb20971326b62f84a1f951523d22ea4b4d96af1cb6476c81e8e2923115e3e41090869c9f347443c5005a00a21fc1a3887ca00b21ac43e887f200a3a5443a97111c9d465602d91f69c9f393c4355005a00a21d44358e952c8a21c48f6887b2c0e116442686832c7221f443f875b232a3474bc7887910da154433292452996413a802c87d10ea21ac74a887f232a393cb2297ab10fe21ac43a8e95232a5e3c43691ed200a29f443d8d1d10f2310c505971315224d6c7478d9b17e242b4608887115be3fb468091e917525a6cb508be12d5e396c96591db13ea40f47dc8e849c9f393cb1e578f90fa50347b34d1d90fe0d0443e4e95af5621f474a886d1a3a5e3c95b4d1d9d2a21b4bd58d1d1f9e5ef443a4d1d90f647b4b22887d1a3a21fc74a886d295621ac343849b2f560e04024815b03ca404486a8877258e20fca23834106a60d547508f6910ea5ef4ada87190f8a54cca7c91fb1e06506c84d8f350eca51e4b1a8daf1bba1e6aadad1ed2c8a21f496397ab1d2a21b4024838102b60794ada8f771a3a21fca55886b10f6511c1a08877202243547508875258a5ef477a8687093620fc0cd83b92a4621fcb2288771a3a4b1c43e8e9510da52ac43d886b1dea193c2af8e6522da5af2a91d523088e1ea4b17936b1cca379cb0784111ece38147518f5d012a414ca2c8efb1ef1548ea9185ab1c925492962cef50d0e21dc41f853325423d7cac38e651bc21abc9c991ab1bc93a5643e88772e063a54add887aad43147c3328551107e21f434196a128523a84922cde5248a4b1274ac87f068e21f2963c87d2e0621e268ec87d10fe0d1c68e886d10f621dcadd887f068221f268ec87d1a3a21fc43b92c71a3a5eac43f964510e2174c43b91ed1d2a4e241a394389d2b21fc1a388771d2a3472963d153068e21ea8a9c87110d64a8441f887f23da591434185d32f5621d42998ef522a608f4a418dbd288e3d7c6f086af27264b1c2a896b11ffd4b1e1c0804903ca47b49638f7721aa3a847d9543990e21a0c43d8533109a21d411e8dbd288e50e4b3c975e9d2b21c48f6887b0a6602cc41f815b2f560e0443f804903ca591434185d31d2a02cc41f97ab070221fc02496450ba6154431e92c721aa21d4a7a83532d123f0c7524e9590ea08f4a7a83312db25ef46de944706a60d54b44838b1d2a483c69e8d111d2e024cac19641293e3dfc16a82cf1a8238dc99b96b92f663e8c9084ea59d4a336268ec87f068221e2b22d64510f95cf6b9e80f6a32b0694a0550e997e22f7c43b91f921d2465468e55bfab7e55a27bccf7929b53ee64358a0b24fa3ee28a5c34710fd591643f97ab2c8a452c436815b10ea0d1c43d8e5306a60d547e28fc729ea5dbc4354e5390da0e0402492c702b60794ada8877063221fc143834106a6) (q (ReplayFast.packedGroup 6 0x21cc43c96d31b9a176c2ee8ef909365e8c43d95332ec2157ca798f7b1c223614ad79097229621cc6e685db10f2177443b92a32f4621ecbb08de7264e0d4c1aa8f6723325ec284bd447212e4b843ce4dcd8682452c43988792eb64c9c43588751b9a558c9d38ef52c9245b477c8bdf1ea60ee45f8883f0d6e5b4c62187a915222824343849b279a29fcb2a886d2e26487c9ad8b0b2a6e452c4398879264e21ac43a8dcd274e3bd4b24916d1df20ee441f86b72da61ea4343849b279a21b4124832722360a54a238353217a571c8cc8d7b061e451442b87830f1652048958d8f2c6a59cc81c85610abe45f4b6c96ed21560e2c71e55379822526c42b944706a60d541a390bd2726313ca9b936b053633e41cb8e972902363ca80917b201e2ea43e08de71b5627d482b96d922d257ac1c5978d1cb25064ae290ed1fb639f4b4d903d172a3c8c9cc91032a325632a9bc8790d6e20fc9c990bd10e621ac24d8ef522da3be4a4d88572da61ea434395370ef61c7c732917d23923dec20890391ab6360c6dc8ea326463794b398f4d2b4154de43c86b7107e4e4c85e887310d6126c77a916d1df2526c42b96d30f521a1ca40912b1b1e54dc77d92270abe472481c914f2ce5489e43591691bc242ac6f28e37244e103c16787731ab6390c812549b9e2a526a71ece3d244d451643c883f0d6e42f44398ef522da3be4b6987a909361a1c78a9145210a4324732952726c21e842fb87c725b55926ab18287229621cc43c932710d621d46e693a71dea0ee441f86b70f521a1c24d93cd10da0d1ca23835306aa5e74b248857228e42fcb33866110f220fc35b90bd1dea5b4c3d4849b217e54dc77d87c11e0a222cb39873705ca5a0c6ec931aaccf54dc77c90391df615842af917d215638dc913966705ca0ab480793a91af2111cbb196eca28f0a1c1dc877b1cca379c7bd91471ab652741589322ac9321cc24d8f152936399477c90bfa17e59249b255639b9a21e435b914b10e65b4cbad932710d61a1c24d88752ac61c64a1a887b2a66565477a90672f025a64864917d082240e4751866122ae500ca404dcd8682452c439975b264e21ac343849b279a21b443b8dcd17c22a445048a7f2caa21d49ad9713161621e462183b9050e366c8278bf123763d4c1a38c4f15925ba4bcf95c506a60d54bce8c1117525a6cb57910322123ec473f8ffb21fe533c9d091db207a38a47ee91e329fe3394bb294b2a3770d1c43d504fa29621cc43c96d3264e21ac343849b0f8a0d1c43d8ef52a66511c8279781205246ec22e96351efa59cc81c859528e559ce2fc85f72811413e43586871ef610443ae875b1b72413aa01c35506a621ac3e2914b10e61a1c24d93cd10da1e3c1249199280637a422e8f6722f659cc7be54038612452c439868722fa3784a0190391bce3fe49e88e90a64f383c43a9327229621cc7c4855110da50342ae855f077221e4b888e65238245b48be93a7215657ec7b35711a29621cc7c4855110da21d4a0688772e223d9a8e0d1c1050e3aca7c4c3411f123dfcadd886d2142337414d829910ea0d54b5450a19efe3e24add886d229621cc43c8ef5214245b41dc8fc9202a128c9948e65215621d4afd940d1ecd33767bf8f892b7621b48a58873264e428443c8ef5121221d4a0691c119ba45b477c883f0d6e1ea41dc92ef2662511c1aa8f671c6e4a4c9c9933919b24fa475f8de12a96472498550a19f92452c8508e6910e9428614383b91a8e3e227bfc877050e0ee47e4914b1f12351c43a8e69ae2250347b354ef90f2147c9e694ef254639a47bf4d4790e621b4332903925461774a668f7f10f2351c28f915921414c9e993834110f14c9e993911510ee1c6435b94810e821d1404b83b90ece1ea48df8ebf22da452c4398ef52f0221d49c38ef91bce0cc467c911b218e534416d5327868e21ea88ad711222a21d4a068f66af033bd4bb05115a29621cc43685511f92199481c85dd0bb6533443c9115274d4d2eac9934aa1fb58fc81e8dfa9f93452c4398fc90d0e21d487e8cdd0772025c1989781264e451c02b92ff2ba634847bc829b1ecd43f687e834110f1588e5d4903c9fe344147f850fda1fa21dc38c87a91f12452c43986890cfa246c77a90672da6588c8b686b7107e4ca4bb08ef91c163f348e48ead100e207428e977920694d2e9a5955f2a1543f6b8888752f023d9a6fdd1f92742533c87f8ffb1cfe37ec884910321fa4abc7c152c390e64b0c84186dd2cfd3fc68848ff1293134361aa887c9c03215c7005499a99e3ec4a4c558da3f25632a4cd0ff1ff639fa9ecd51b13e939f69ad8bf117be39f4ae293d929323434791910322123ec473f8ffb21fe533c9d0923723f242dcb7c5237a46e2fc47934eb390fe025c1dc932305623dfaac6c87f286a313c8848fb11cfe3fec87f94cf2742304488d95c6aca7594cac690fd1d665c8aa39c59128e55e068a5887300b602c4bc056f1ab265bc4aaf958ca297452c43e887525e621dc836887f290621e441f86b7283941b643e906d02b6452c060887504925b649798877064e21fc14a94831af621e418792a7060620fc35b95d9253e0d4c7b38fc32d16024c66c949f040a3afcb4a94131eb63e3438c82ef264557668a5887d10ea21fcaec92f320da520c43c916d10ee1adc41f80c104920a546bd92a7061e) (ReplayFast.packedGroup 6 0x282c585885710aa424c4f992cb29c25eec5488e33280a437c434951b15c24b449cd95c52e56531c434866725d5531e53f94c727b6511c96594e110fe5eec90c851d10fa0d04621910b1ea650d46278a911a1a3fbcabc89f310d253e44138353175251dcb1f8c112ca6564cb089409106e5792b95d447221655e46f286c110fa21fca70886906823bd44848667212650d4686972b0f62421c37e86eb0de23b0c774968f1c7e379c39c82e50e7a3a34bd08f4f1c56085ca3b575b88023ba4bc05093a12621fc43e975b06825334434886b0902442c96594e110fe55e43e2885510ae1a1cb1a9521286a21f41c0823d1b4e193c3229447230e415cbcd8cfb20fa368c3618de52e56164435488451efa4714a6e87471baa49aaa66cf8f10fe21ac434975b2cae177478c50939f1e21ca6eacdd521253c66abc910b10d23c64bc052cb90d221fc965975aa8ef0a34a3b575b90fa0d0443c572baaf25cac885514b90fa452c1a08878a2970d048a588732eb6533443895a522da499c4fa94051fda2b7c585919d28d22b248eb519d959256945ef914b10e65d6ca668871233a29fc73d8b0b22da499c4fa9405274a2a44719943f2b8a4f6c9938bf110ee43245d4903d1e46449c43593ef1ea621d45048c43107e1adcb69886d1fda2b7ca9a94c32de250ec5fa9447068e42f49c98c4f1fe23004601976d1f0a3f5c9eb876f23fa494433090a2a19350d443d51279592452c439975b299a21c48ce886d264e569443a912710ae0d1c6278bdf14fe39ec585916d24ce27d4a0293a5152238cca1f95c527b62fc443b90c9175240f47918ef51df23d4c484940d1e1e310c41f86b72da63634505958b288e0d4c1aa8f6727264ce4a158de10abe47247088fe12a5647e47f886fd2b1d3786a23916d10ee1ea46f08e6527d246fcafd8ebf073633626c6d14b10e65d6ca668871233a21b499395a510ea449c42b8347189e2f7c53f8e7b161645b493389f5280a4e945488e33287e57149ed8bf110ee43245d4903d1e463d4c62196d30d06174c7f68adf1b1a54d42af94c320725bc4330943b17ea3b1c7f850c9868e21ea893d14b10e65334ad288710ba6449c8648a0b15923632864d16d10ee1ea443888730d06174c24d90c92ace404c36d871f1ac246fca1a84d10be2454443d4d8da29621ccbad94cd2b4a363493e8871233a29fc73d8b0b22da499c4fa9405274a2a44719943f2b8a4f6c43a8bdf264e21b456f95352c463fb4a618c4310ee20fc35b916d17be2fc45488f2323563bd47a99159175245a49c996f12b2643e497e8bf5223a44148908eed26663ec473f8ffb21fe533c1a38c4ea35750d443d4d8d90ee20fc35b916d0f5236348d584470e3e552c6c49440a4cf21cca8d926722f95696ad296e726b6452c439975b299a21c450497131fda2b7c58594691592475a9adc34126b556961a08878a6b7452c58594cd10e65d6c54896e714124d6ca1f95c52b4a2ea4b1f8871233a29fc73d9713274a4f6c621965510d6562c43a8f531dea4c9c1438d9b17e221b47f68adf288e0d4c1aa83472f3a313c6088dfb207a4d2c5f094c325422b24acc8fd32a695b9e1a0914b299a21c48ce886d10ea5034b738e2928163d9ab73d4cd264e0a1cad2887506625b9cbab8c11229621ccbad8871233a21b4a068ba921c634341a9839b1c2d438e1988c431ea6366c5f88871233a29fc5488fed15be438c585887315923864a1f95c521da4f6cb1f9447068e3d9c6278de92b4e37ec71b8223207a4d2c9788be129864fa4acc917d27b25962b73d14b10e621c42e996e7216659043148fa4ab4b0d1c43d532790fa452c43994cd264e56941a08878ab4b21c434185d30a665694b1b96071c0258e4b698ef520ce5e04b608ef922fa4ca48e493430d821d2471f532790fa0d1c43d54cd90fa53348a588732eb64c9c43588751b9a54cca8e83b910f220fc35b85db0bba3be424d868729f6452c439975b264e21ac43a8dcd2a6654741dc87a910f2176c2ee8ef92546126cbd18287293a21ec158835306aa4c8cbce809529363d9c8a38de70f3a522ca6b90aaa9f753ec77d83b910f220fc35b88732da617742ed886b09361a1c14a8327288e42f49c98f1510ae1e0c3c591ab1b6a58d48b34f15907e1adc3d488732da63be4435849b0d0e3c5473287a1235652043e392269df7526c322944706aa4e4c77d936b1d2e46ac6da8de71d36459c8558de50fde1fccaa04efb90f21adc41f9393217a191442b87a92da617742ed886b09361a1c77d877b1cca3dec2088d5b1b723a8c99191671e9a17acaa54efb90f21adc41f9393217a1ea477c879d235652046da8efb244e3a6c94b54fba9f621eaa8ec5db0bba3be4435849b0f52547432288570f8a21e46b287192da61a1ca08887b2ec258d4a7984111d4636cc8ab93a90bd6511c8b35533a29621cc6e685d315c25d6c9938a092e2621dca998ac923ae0a1c6cd83b917e22f84621887916162a449a895c52eea4e6c48f85dd0bb621d443586872f4621ec627944706a60d547a9979d18225adc3228d472d3621cc24d8687253a53bab4dca7f2caa2ea4b4d8f8721f95ade60888791ea621dcb5b8d9b17e22f84621914b161621ccbad8a092e262a449a895c52eea4e6c435849b260221b453f965517525a6c97490fcaa674c9c43587c52296))) (q (ReplayFast.packedGroup 3 0x21fcabc956110d64b0ca70887d1a1a0d4ca3b4fe59fca3e3c4394fe59fca442c48496571dea21a433384432af2442c3d8951720513f9643f8fe52ae221e27f2cfe52af2525c4344fe59fca2424b2b92cb10fe21f41a08d709fcb3e3c4394d7190d2112433387ad1ae220fcabc910b1fca4834b0c565790fe21f41a08878a5973e3c5f088690cce55e488592cb221655e443496570c8a5652b2bc8692cae177478c52cba59655942af87b12eb55596434910b1212199cabc87b12aca5d6a965d10b10d2199c96594e110fe50d443e8381047a55e48a7855f288e461c70794f91bca1ec484397810dfa3ba28a7d10b229e) (q (ReplayFast.packedGroup 1 0x3e3c439556190fe21f4ab0834110f155864349561292e55e2ab0d5611f1e55e443f957110f2442c2af8869091a3f94833954caac33e3c7f28869091a) (ReplayFast.packedGroup 0 0x10fe21bc8a588752ac2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040008006000000080000000000004000008008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040008006000000080000000000004000008008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040008006000000080000000000004000008008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 99, 122, 175, 205, 206, 219, 234, 242] 0x4040008006000000080000000000004000008008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
