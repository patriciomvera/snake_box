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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xc758730c)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x12f65727a)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xfcdf225c)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x16ced229c)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xe25bd24e)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x14968b514)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13583a)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021e43a869) (leaf 0x1be36c4f89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xd65a5348)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13b66f4dc)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1328b4)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x188f0a2ac)) (leaf 0xee19c1b827)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xee5d5254)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x15aeae292)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x11fe38270)) (leaf 0x1e2344668c9)) (.fork (leaf 0x19a2744888d) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 6 5 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 21 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 43 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 10 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 39 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 17 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xcf597242)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13666527e)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x102dfe260)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x17aeee2a4)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xe75c7250)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x14785e)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x117e2826c)) (leaf 0x1d236464889)) (.fork (leaf 0x18624c41803) (leaf 0x1ba36c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xdcdb2362)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x142e7e284)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10d613424)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1d439865) (leaf 0xee1cc2b853)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xf5de4258)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1626bd578)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x13b846)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1a228448889) (leaf 0xc05792f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 38 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 23 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 15 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 29 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 12 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 41 7 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 26 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 19 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 50 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xcb58f240)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13365f4bc)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xffdf825e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x173ee02a0)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xe45c1380)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x14d69328a)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x114e22442)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x17e2ec578ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x12581a)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13f677282)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x10ae0e264)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x2b7)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xf1ddc256)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x15eeb6294)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x13a844)) (leaf 0x1ae35469893)) (.fork (leaf 0x15e27c4780f) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 7 6 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 22 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 14 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 28 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 40 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 25 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(start h 3 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 18 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xd2d9e33a)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1386694d0)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x105603262)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x181efc2a8)) (leaf 0xee15c1b817)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xea5cd252)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1566a5290)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11be3026e)) (leaf 0x1ba3446688d)) (.fork (leaf 0x13623445883) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xdfdb824c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x146685286)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x110619268)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xfe1dc39867) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x12e82c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14d8ea)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13c8c8)) (leaf 0x1be3646b857)) (.fork (leaf 0x1aa2d44a893) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 24 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(inc h 16 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 47 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 30 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 13 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 42 7 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 27 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x120890)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13165b27a)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xfedf625e)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1706d929e)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xe35bf37c)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x14be9028a)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x113e2043e)) (leaf 0x1ca354628c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x17e2dc578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xd85a9248)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1418d2)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x109e0c264)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x18c7112ae)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x12b8a6)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x15deb4294)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x121e3c272)) (leaf 0x1e234466891)) (.fork (leaf 0x19a2b44680d) (leaf 0xb956b236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 22 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 54 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 14 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 44 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 28 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 11 4 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 25 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xd159b244)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1376674cc)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x103e00260)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x17e6f52a6)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x129822)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x153ea028e)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1378be)) (leaf 0x1a2334658c5)) (.fork (leaf 0x15226444809) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x12689c)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x145683286)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x10e615428)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ea1d432855) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xf7de825a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1656c3298)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12964b276)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 9 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 38 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 23 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 46 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 42 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(prev h 26 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 20 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 34 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xcd593242)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1346614c0)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1308b0)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1776e75cc)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe65c5250)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14f69728c)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1368bc)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2022043c871) (leaf 0x1ba354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xdbdb035e)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x141e7c284)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x10c611266)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x2bf)) (leaf 0xee19c2b847)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xf3de0258)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1616bb296)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x125643484)) (leaf 0x1b635c698c3)) (.fork (leaf 0x1a224447889) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 8 3 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 45 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 12 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 41 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 26 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(start h 7 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 19 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 50 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xd4da2246)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13a66d4d8)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x106e06262)) (leaf 0x17e2f45d8b3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x185703604)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x12a8a4)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xd619431843) (leaf 0x149862)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x11de34270)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x19a2444688b) (leaf 0xb5563234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xe0dba24c)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x148689288)) (leaf 0x1ce38c53867))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11161b268)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xee1cc2b837) (leaf 0x1ee35c5b897)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xfb5ef3dc)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1696cb594)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xa213c25847) (leaf 0x12d653278)) (leaf 0x1be35c4b857)) (.fork (leaf 0x16a2744a815) (leaf 0x11f88e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 10 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 39 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 24 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 31 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 13 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 43 4 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 27 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 21 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xc8589310)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xde17c27847) (leaf 0x13065927a)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x12f82e)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x14f8ee)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xe2dbe37a)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x149e8c516)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11361f26a)) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1da394568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x124898)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x13be704de)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x10960b264)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1578fe)) (leaf 0xf61ac1d82b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xeedd63aa)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x14a864)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1398c2)) (leaf 0x1c234466891)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 6 7 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 14 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 43 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 28 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 39 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 25 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 17 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x122894)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x136e664ca)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1035ff260)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x1538f6)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe7dc8250)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x152e9e28e)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x118e2a26c)) (leaf 0x1b6334658c3)) (.fork (leaf 0x13224444809) (leaf 0x1d239c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xdd5b3364)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1438d6)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x10de14426)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xea1cc32855) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12d8aa)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14c8e8)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x128649276)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1a625c49883) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 38 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 23 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 15 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 46 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 29 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 12 7 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 26 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x121812)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x133e604be)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1005f93f0)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x176ee62a2)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1288a0)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14685c)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x115623444)) (leaf 0x1ca33462845)) (.fork (leaf 0x1021f43d875) (leaf 0x17a2ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xdb5af24a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1428d4)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x133836)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x2bb)) (leaf 0xbe15c27847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x12c828)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xd219422825) (leaf 0x14b866)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x124e42274)) (leaf 0x1b635469893)) (.fork (leaf 0x14224447889) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 22 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 12 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(start h 5 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x123896)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1408d0)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x105e04406)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x184f022aa)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xeb5cf252)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1576a7290)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x138840)) (leaf 0x1da3746688d)) (.fork (leaf 0x1962ac45883) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xe05b924c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x144858)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x110e1a268)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1cc33857) (leaf 0x17a2d44e895)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xfadee25c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x168eca592)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x12c651278)) (leaf 0x1b235c4b857)) (.fork (leaf 0x1aa2d44c895) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 24 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 16 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 47 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 13 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 27 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(inc h 21 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xca58d240)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x132e5e27c)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xff5f725e)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1508f0)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xe3dc037e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x14ce9228a)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x114621440)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1f61ec3986b) (leaf 0x1622bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xd95ab248)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13e675282)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x10a60d264)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x2b3)) (leaf 0xf61cc1d833)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xf0dda256)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x15e6b5294)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x122e3e272)) (leaf 0x1a233448851)) (.fork (leaf 0x15e27c4888f) (leaf 0xba56d236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 7 4 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 22 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 14 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 28 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 11 6 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 25 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(start h 1 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xd1d9c336)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x137e684ce)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x131832)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1548f8)) (leaf 0xbe15c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0xe95cb252)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x148860)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11ae2e26e)) (leaf 0x1da3346584d)) (.fork (leaf 0x1922a444809) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xdf5b724c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x145e84286)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1348b8)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xf21dc39857) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xf8dea25a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x165ec4298)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x12a64d276)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x16a2744a893) (leaf 0xc357f23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 9 5 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 38 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 16 3 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 30 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 13 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 42 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 20 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 34 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xce595242)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x134e624c2)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1025fd260)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x1528f4)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe6dc6250)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x15069928c)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11762726c)) (leaf 0x1b232462889)) (.fork (leaf 0x14622c41803) (leaf 0x1ea3946a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xdc5b1360)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14267d284)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x10ce12422)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21d439865) (leaf 0xf61ac2d84b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xf4de2258)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x161ebc576)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x126645274)) (leaf 0x1b235462895)) (.fork (leaf 0x1a224446889) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 23 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 15 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 45 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 29 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 41 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 26 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 19 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 50 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 33 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xd5da4246)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13ae6e4da)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x10760740c)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1568fc)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xed5d3254)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x159eac292)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11ee36270)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x19a2744688b) (leaf 0xb6565234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x12781e)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x148e8a512)) (leaf 0x1ee39c63867))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x111e1c268)) (leaf 0x19631c61883)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1ba36c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xfbdf03de)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14e8ec)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x13d84a)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16e27c4c897) (leaf 0xc6d8623e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 10 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 39 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 24 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 17 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 31 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 43 5 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 27 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 21 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xc7d8830e)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12fe5827a)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xfcdf23e2)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x14f86e)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xe2dbe24e)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x149e8c288)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1358ba)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021e43a859) (leaf 0x1f636c5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x124818)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xea15429815) (leaf 0x13be70280)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x108e0a264)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x15787e)) (leaf 0xda1ac1682b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xee5d53a8)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x15b6af292)) (leaf 0x1ea3945a875))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x139842)) (leaf 0x1a233464851)) (.fork (leaf 0x19a2b44888d) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 6 6 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 21 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 14 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 43 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 39 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 25 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 17 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x122814)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x136e6627e)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x102dfe3fa)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x153876)) (leaf 0x7e0bc0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xe75c738c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1478de)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11862926c)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x18628c41803) (leaf 0x1be36c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xdd5b324a)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x142e7e4fa)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10de14266)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1d439855) (leaf 0x1b235c2c857)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x12d82a)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14c868)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x13b8c6)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x340580a012223846010) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 38 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 23 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 15 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 29 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 12 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 41 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xcbd9031e)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x133e6027c)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xffdf83ee)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1518f2)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x128820)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14d693524)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11562326a)) (leaf 0x1aa33462845)) (.fork (leaf 0x104a07) (leaf 0x1722dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x12589a)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x142854)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x10ae0e41a)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x2b9)) (leaf 0xea1942a845)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xf25dd256)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x15eeb656a)) (leaf 0x1ee39c5b877))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x13a8c4)) (leaf 0x1b6354698c3)) (.fork (leaf 0x12223c46889) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 7 7 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 22 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 44 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 28 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 25 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(start h 4 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 18 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x123816)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x140850)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x105e04262)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1558fa)) (leaf 0x4207c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xeadce252)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x156ea6290)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11c63126e)) (leaf 0x1ba3346288d)) (.fork (leaf 0x19623445883) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xdfdb836e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x146685508)) (leaf 0x1d239c63867))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x110619430)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfe1dc39857) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x12e8ac)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x168eca29a)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12be50278)) (leaf 0x1b235c63857)) (.fork (leaf 0x16a2744c895) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 24 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 16 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 47 5 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 30 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 13 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 42 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 27 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xc9d8c240)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13e84c)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xfedf63ea)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x150870)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xe3dc024e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x14c69128a)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11462126a)) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61cc3583b) (leaf 0x1ee39c5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xd8daa248)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13de74282)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x109e0c416)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x18ff1862e)) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf05d9256)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x15deb4566)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x12263d272)) (leaf 0x1e234466851)) (.fork (leaf 0x15e2444788b) (leaf 0xb9d6c236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 7 3 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 22 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 14 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 28 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 11 5 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 25 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xd1d9c244)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x137e6827e)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x103e003fe)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x154878)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1298a2)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1546a128e)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11a62d26e)) (leaf 0x19a32c6288d)) (.fork (leaf 0x19226444809) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xdedb624c)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x145683504)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x134838)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21dc39867) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xf85e925a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1656c3584)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x129e4c276)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x16a2644a893) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 9 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 38 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 46 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 30 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 13 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 42 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 20 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 34 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xcdd94242)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x134e6227c)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x101dfc260)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x152874)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe65c5388)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x14fe9828c)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x116e2626c)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x12622c41803) (leaf 0x1da394668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xdc5b124a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x141e7c4f6)) (leaf 0x1d2394718c5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x10ce12266)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x63e)) (leaf 0xde1ac2784b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xf45e1258)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x161ebc296)) (leaf 0x1f636c5d87b))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x125e44274)) (leaf 0x1b635c69893)) (.fork (leaf 0x14224446889) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 23 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 45 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 29 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 12 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 41 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 26 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(finish h)⟩,(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 19 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 50 6 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xd55a3246)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13ae6e280)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x107607262)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x15687c)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xecdd2254)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1498e2)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x11e635270)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x15a2744688b) (leaf 0xb5d64234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xe0dba372)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x148e8a288)) (leaf 0x1ee3bc73867))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11161b434)) (leaf 0x2023045e8b9)) (.fork (leaf 0xee19c2b837) (leaf 0x17a2ec4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xfbdf025c)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14e86c)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0xbe1442784b) (leaf 0x12de54278)) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1aa2d44a815) (leaf 0xc658523e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 10 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 24 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 17 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 31 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 13 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 43 5 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 27 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 21 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x120810)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x130e5a27a)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xfe5f525e)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x16fed829e)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xe35bf24e)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x14585a)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x113e2026a)) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1ea3945a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0xd7da8248)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x141852)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x10960b414)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x18bf102ae)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x12b826)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x14a8e4)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x12163b272)) (leaf 0x1c234466851)) (.fork (leaf 0x19a2744680d) (leaf 0xb8d6a236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 54 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 14 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 28 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(inc h 11 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 25 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(inc h 32 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xd0d9a244)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe214427811) (leaf 0x13766727e)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1035ff3fc)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x17def42a6)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe7dc838e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x15369f28e)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x13783e)) (leaf 0x1b63346588b)) (.fork (leaf 0x15224444809) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x12681c)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x144e82286)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x10e615266)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ea1d439865) (leaf 0xf61cc35863)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xf75e725a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x164ec2298)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x128e4a276)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1a626c49883) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 38 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 23 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 15 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 46 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 42 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 51 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x121892)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13466127c)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x130830)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1776e72a2)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xe5dc4250)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1468dc)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x13683c)) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x17e2ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xdbdb024a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x14167b284)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1338b6)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x2bd)) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x12c8a8)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x14b8e6)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x125643274)) (leaf 0x1b635469853)) (.fork (leaf 0x16224447889) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 12 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(start h 6 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xd45a1246)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13a66d280)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x106605262)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1857032aa)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x12a824)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x157ea8290)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1388c0)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xb4d62234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xe05b9370)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1448d8)) (leaf 0x1ee39c71867))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x110e1a432)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1cc33837) (leaf 0x1ea3545a895)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xfb5ef25c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1696cb29a)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12ce52278)) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11f80e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 10 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 24 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 27 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xcad8e240)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13365f27c)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xff5f73ec)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1736df2a0)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xe45c124e)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x14ce92522)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x114e2226a)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1f61ec3983b) (leaf 0x17a2ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xd9dac248)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x13ee76282)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x10a60d418)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x2b5)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xf15db256)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x15e6b5568)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x12363f272)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15e27c4788b) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 7 5 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 14 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 28 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 11 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 40 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 25 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(start h 2 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xd259d338)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13866927e)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1318b2)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1816fb2a8)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xe9dcc252)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1488e0)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11b62f26e)) (leaf 0x19a32c4684d)) (.fork (leaf 0x11e23445883) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xdf5b736c)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x145e84506)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x10fe18268)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21dc39837) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf95eb25a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x165ec4586)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x13c848)) (leaf 0x1be3646b897)) (.fork (leaf 0x1aa2744a893) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 9 6 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 16 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 30 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 13 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 42 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 27 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 20 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xced96242)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xc214427849) (leaf 0x13f8ce)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1025fd3f8)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x17a6ed2a4)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe6dc638a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x150e9a28c)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11762744c)) (leaf 0x1b234464889)) (.fork (leaf 0x18622c41803) (leaf 0x1ba36c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xdcdb224a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14267d4f8)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x10d613266)) (leaf 0x17a2d45683d)) (.fork (leaf 0xf21d439855) (leaf 0xb215c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xf55e3258)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1626bd296)) (leaf 0x2023fc7b8df))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x126e46274)) (leaf 0x1ea3646a895)) (.fork (leaf 0x16228448889) (leaf 0xbfd782ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 23 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 15 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 45 7 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 29 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 41 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 26 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 19 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 50 7 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 33 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xd5da4346)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x13b66f280)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x132834)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1887092ac)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xeddd4254)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x15a6ad292)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x11f637270)) (leaf 0x1c2344668c9)) (.fork (leaf 0x19a2b44688b) (leaf 0xb6d66234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x12789e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14968b288)) (leaf 0x1ee39c53867))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x111e1c436)) (leaf 0x1c632c61883)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xfc5f13e0)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x16c6d129c)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0xde14427847) (leaf 0x13d8ca)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xc758723e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 10 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 39 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 17 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 43 6 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 27 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 21 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e3424e4cef85c21d4c1714ced92d6061c4b64ceb82160cfc0a04ce98dd615646704ccb99961be2673c56d0a89339610786f699c70d6c3804ce18dd618ec210843899bf01b41fd86f8998b07b46624cdd8dde0f0c26484a699b7042c1754cd989ba13846644cd7890612ea66ac27504e23082669ccd30e1605540a284bc99a705240ad84bc99a310f43754ccf8c8e192c3864cc98c023322666c6350c5e1c32665cc150bce33263028c22998f11043754cc583d63072661c3fb07ee1bac0528cc1818a031c6104cbf847a08ec60e4cbd8de606043a0817c982b1be42f18c150bcd32ee375829700d2027265cc237046a307265bc2150436308265acb4b16b531c663889ce996731c44e64cb198e2272a657cc71139132b663889c6988b31144704cab988a237a654cc4511b9329e62288da994b311446c4c419882234a651cc4111a1328662088ce993f31044664c9d9882232a623cc471169326e62388b29933311c4584c97988e22ba64acc471159324e63288a49923313c4264c8f989e212a646cc4f1091322e62788469913316c4154c5598aa206a643cc551031315e62b880c9897315c4054c5f8ffa317c62587ee990b317c3f54c838dce0112640c6ed00f60a8c05c4c7f8dee0cf40eb820898fb131423884a498f7163434785a298f3309c1f885d507d131de05e86ec98eb27844f18c7383b21bda638c9c318562712637c8b708ee22e2636c5290a5614b42978c230b8a17243864b778dda02e45bb80be98d701a40324c6990462094633c3f90de12f96204807f0de5311e4548c291155310646388c91887121c24486f3021a1bf2628c8b70e7e22e2626c8e311ca3126092848f0ddd311646a8c3111ad314e21180970de9318e44a889310ce1ce44344be390fa02ac43f4c6598ca223c43e887f18b2319462e8c4f111e2f8c41e884d10be31946278c5b111e2f8c448887510ee219c434885b1096318c41d4c5990a21cdc4294be390fe21f4419872f106931966328be3189e213c62e884118b220c462a882118a631146248c4d18a2310c6208b5916ae1ec2620cc410f7d310e62187cc98a331443eb4c4d989a1f92624cc490fe93116622880498a7314c4094be3989e317462d8c5518ae218c432885110a6213441e883f106620d4416881b101a2f8c6258c470fda1fbc3f487dd17ca1f6a5f1c7fd0fee1fe40578be298cb313c62e8c5b10f221ec433886918c2217c426883f18c720ac411872910493186434886710a21cd44294c5f98be1f6461287da98bf311c3ee4be3888e1bb2627c843185e211262ecc5b18b220ba62dcc5b18ba313c6258c470ffe20043fc87ed0fde1fa43ee8be30fb5317662b880e98b7315440e4c5998b2315c629881098b3315440f4c57900e30b44044c55902a309c40b4c53988a313c4014c45989231143f94c49989a31243f14c4d98a231343ea4c5198a2314c5ab8b550f5d314e62087bc98a3310c3e54c4f988a312c3f84c45989231143f04c49989a31243e94c4d989a313c5aa8b530f59313e62087ba989b310c3e44c4b988a311c3ef4c45989231143e84c499892312c5a98b510f55312e62087b89893310c3e34c47988a1f3c6238c49169e2d343d34c4998821ed2623cc430f8531166228c4716a22d3c3d44c4798821eda622c7c518871b9c3e04c418dc61eca61fc0090ede002a61ec0090eda002a61dc0090ed6002a61cc0090ed2002a61bc0090eca002a61ac0090ea2002a619c0050e3a001a618c0050e36001a617c0050e32001a616c0050e2e001a615c0010e2a000a614c0010e26000a613c0010e22000a612c0010e1e000a611c6e90dca1c22610c6e70dc61c1a60fc6e50dd21c1260ec6e30dce1c0a60dc6df001530662d08006982f167c0034c158b3a001a609c57f000530462be8002981f15ec0054c0d88d6000a605c417000d302620a8006980f104c0034c058822001a601c40f000d3006206800697ff102c0034bfd87ce000a5fdc3e500052fe61f0800697ef0f7c0034bf587ba001a5f9c3db000d2fc61ec800697df0f5c0034bed87aa001a5f5c3d3000d2fa61da800297cf0ecc0014be58762000a5f1c3af00052f8600383ad00092f7e00383ab00092f7600383a900092f6e00383a700092f6600383a500092f5e00183a300012f5600183a100012f4e001839f00012f46001839d00012f3e001839b00012f36004839900152f2e1cb800897930e540044bc7870600225e2c38100112f0e1a6800897830d2c0044bbf855a00225dec2ab00112eee0f280049773078c0024bb783c200125dac1df00092ece0ee80049763076c0024baf823200125d6c11700092eae08a80049753044c0024ba7822200125d2c10f00092e8e0768000974303ac0004b9f81d200025cec0e700012e6e0458004973302240024b97810e00125cac08500092e4e0418004972302040024b8f80c600025c6c06100012e2e02f8000971301740004b8780b200125c2c05700092e0e02a80049703014c0024b7f80a200125bec04f00092dee026800496f3012c0024b77809200125bac02500012dce0028023000d2dc60028021000d2dbe002801f000d2db6002801d000d2dae002801b000d2da60028019000d2d9e000801700052d96000801500052d8e000801300052d86000801100052d7e000800f00052d76000800d0005) (q (ReplayFast.packedGroup 6 0x3916618848a9c87309c0324e4181361baa71fc0a50dd538f604e86ea9c77027c3754e3981461baa71bcc25004d38d617286fa9c670b8437d4e3185be1bea717c2e30df538b617986fc9c570bc437e4e2985de1bf2713c13d0ddd389609b86ee9c4730b402d4e2182721bba70fc13b0ddd387619386fe9c3730a42364e1982f61bca70bc17d0de538560bc86f2986b30d40d84e1382fe1bca708c20b0ded383e33486fa9c1b19ac37d4e0b89461bba704c4a50ddd381e24f86ee9c0b19b437d4e03987a1b72700c2110ded37fe10486f6987f30fc3704dfd8a921bd26fdc6630df537e605d86ec9bef02e43764df588aa1bb26f9cc2707d137c622b86ec9bdf114c3764ded8a961bd26f4c5450de937ae2a086f49b4b0c04183870a98b31bec3558d611a95374601983c90ddd326664c8dd1113a227c44a889318c631646e8889d18c6224c44a889f08be1bb443f888310da36944288c5310a5316637580cd0dda21f4441886d1b4a3156428843110a537466e88c5510fe21f462c8c5510fa37ac6e88de91b4a21bc42a8c8b1b1a31a46438c4b1b4232143f387210fd137ae62a887d1ba21bac434886d1bd2369262cc86710da31646d24de990a202544294de794ea34b453b4de58dea150c3c885469bc704d43774de183de07cc60e4d698dfa0dec37e810b1ad1377e375855307ee33426eec6210f3e189a6d6c6ff064e1b6c3ae8dac9bb7245c266891899d70aec60e4b87970e2dec6754dd9817e1bb26ebc6110c2e1c326eac6ff0eba0c9a6d0cda10ff5315662a88869adb35b45904dd39ada2c7a6e8cc55111131a663488269b1b363441b4dcf8de601ec0d48d929b9b1bc41fa86f10a5a14526e5ca33043a28d26e4c96b0a6225b26e3ca750c0e29da6e2cc61054e114405d4dc38b7a16ec35583c70dde00cc3754dc19a9e07c43114dbf89b205646118dbd986630826ddc9a918c2269a6dcc97912f625ac4b6895f0e9e255a6dbc6130e1936d628d86f29b671bac04e8733013536c62b685409b5f10b42a04dad9a9e18826d5c3470ded36a60eb82f29b4f04242b486f298bf180c2ff870c99271bec0e0836505b92f8e379807b06f6364a630c5710dea06940d386f30af21bb2627c16702ca307262ec40708a5316e24284ba97f32fcc5fc85b698cb0a2c30386f8991f0bb437e4d69869235a2648cc25076d311e2ea85d3183d3106139826f0e153116519822b1469314631287a10c41368e6d18c51188a310464d88c5188e32446478c6518b6317462788a51126229c4288c6117c6214c42888951126208c4128099086e1baa5f1c82b107e2f8c4298851112a224c41988350152110c3764be3909a20ec425886110ea2f8c4454c8f991e216c6498c6310e132466498c63192221d44468c65114d31466ca88ee9b47240c4808da311e231444794da3993623046518cab18af36544764c9b9936315c62a888d1b46324443b4c5791463154443887d10fe228444a873b112531566d1887310e231846d2cc8d10ad368e6468c8f10b932366468da31b4a315462b8da118bd369663488289b47363441c4da19b421bb43fc83d10fed36863fb8d3b0ff1367e4da8c35136d36764f78c3313e1366e4fe8d4f13fd36665508d051545365e6cb86fb15fa1ab457d4d9795f6350457e4d6d8e022c746b68b1a99132cec61e8b3c989b2d0c61f8b449923323c4308c911b1a317441e4c8f991e31346348c88989b363441d4c6990461bc44128c6919be1baa6cac8e31b2a238c62686f5092a23926cac6ef11ca04a437f4d9382ee1bca6c8c4750a21363e37984850ad2148a6c6c83317ca20d26c5c893112a11a42338c229b130eec21c4d87985e30826c2c1d103de06ca6c1c5170de13606571831115c935fe571830515c935f637d86690f3a19aa6bdc5e10df135e60ad870a9aef1bcc0bf817700e630840c481830e1535d60398c209ae725ac4b685370de135c653a8a771a3a186437c4d6f83021bca6b6c3671ac21bea6b5c6ed085a15b42294bb184c22ec41334d6983ae0baa6b3c4a10ddd359637b82a31ac700f41044c499892125437a4d618d861bc26afc45d1845357621f86ea9ab704240bb4d5985f60bf46104d57859e0b3460e4d5586520cc43854d538dee34141084d518b8617346114d4f8dfe07d437b4d4d8bc61be26a5c6650df53526571869315c9351e66482631a8b185430d8c229a8718a43c1862a9a830cbc37f4d3f81ee33ba69ec1f5064d33f61188cfc9a77010c37b4d3992d6063c4b64d3789c613843864d0b8716342c2ac86f49a6b0e341c586f50842156424685710a8934ce2d28c1e9a632c8c1bf8b249a5f121437e4d2d8c1e182c6114d2b923a24ca694c0c10dd9349e37a848d0a9534962f586f89a470c543854d218692083268fcb0b18722c3268eca7504ee29da68dcae315ca1a6434d8c229a3306a40614d1781861bb268acc230b1617aa689c6ed0e5602f25f2c07d17ca1bb2688ca5114c1343e5568c37155d34265938d089a1b14943794d0b87160e3437a8419091a339a67accf51661342667a8b2e99f333e437c4d078d1a1a2c3864d05854a1bda681c6850df933fe0e18cfe9a0314ac2924cff8b2a1bea67ec36506b533ee277846c99e71b446794cf984b61d4c12e4cf795c60bfc5724cf5965630ec5964cf3890a146a678c6ef093e) (ReplayFast.packedGroup 6 0x1bac1fb855b1cc135863628d610df13d0637c83f51e353c6637d8f0d1e313c4678886f29a4f15446934f3f983e3cac6484f3d88fe3a0279dc551091a153279cc6ef1c4a1cf47134f378df206fc1388e469e6b2f940568dee9e670394071870a9e63126c0918dea9e5f37ac3c78e5c9e5b0ef46484f2b8932125c60f4f2982423072793c4930922307a792c3bf19213c8e15a82b318393c8637c83f10d823c6a78fc42d0dd6154c22d83f30c76334278ec6fb0d8216447384f1b8df216447774d018de611fc6804f198df63814706858d1e2f11cc6114f158ca6195460f4f138b0e39ca788c3fd0a5a3c3e686878b1cf53c3634786911845319e63386ea9adf1bcc70987311add33ae15c8cea9e1706740d5870a9e131be477f8ef700d633e2783c1b71ca93c160ea8e549e07058c0b08c1c9e03159c2a78e5c9dff050c0a38cd49dfb06540cd8e5c9df704147254ef985960b2460e4ef78286051c6104d619ac20da437d4ef58dde00bc0a38e209de710946f94c138536190c37c4c119822304c7334ef194fe2a0468e8a6914a62962777c6f90c663532776c6f5091a15446fe4e3b8dea126421a8dea9c7f1bac71f87271c753bae19581e91c393ba637e837b02123a0a634cabd153231a2773ca7915113b9652b8a6a9dc7295c5334ee1946e292a76fcd9b14453b765078a229b3b283c5144d9f9b3e36726b6c971130d3a8e4b8898c9d5736844ad4caf928a256a656c94512c1325664a89329b2b36544874ca991ee243a754cd95121136ee47b890898eb31d46dd8a3898eb366c63a8a249b37366c7548ca9195a27626cdcd9b14213aa67548caf1d56267a754cea71d522622753cea51d4e25ca752cda11d4a25726d0cda11d46251a6d0cc951b4224d264acc9d192a247a644cb6b16da30b43768cc1006e34a40fe805a993b365464e890a98d7309c5b18cb918d536566528d9511f136fe26981511b7d365e37a84990ada10a42a04cfb892e1954614848308de33ea61ec55d187a18fc35786bf0db932361c980469947328c6464d8d9946220c6c68d97113532966518ca51912221268fcd1f1ad93abe68f8eae9d5b3ab47574edb95c22bba76ccadf15dd3b5e5708aec9dab2b7c5764ed395862b4a768cac315a13b3e5488c4a9d9b29cc5424ecb94e22a12764ca7315053b1e5388a829d8b29445314ec3945e290a760ca3114893afe64b8a1a98e3264c6384ebd932a31c275dc96912f93ae64b3897c9d6f25a44bf4eb59276254264dc93d12a5368e6d1892a9933368c4944c8d91063292651cca3191a2162651c85510dd32d65998cb499572ccc59b4eb39d66244a62bceb31221368e7598da31229329e65388fa9d673acc62b8cab1946326464d88c29d67329c47f4eb1994e23f265acb35196933d65948cf49adb2c646b64eaf962e35b26e9cb151ba5347e57c8d1e9d5b2bdc68f4c8595ea32126cccaf31909312e54f8c4a990f2a746434d0f9536343c6cc8aa69a1f343c5594dbb944231d66cd8a0c992f277c64b4c9f93ba327a650c9db194136764eb8ca89b3732b46cd8d9d13aa31d44f24d9d9b3a27ca6cdcd9b140131c64d28c709967268c6594cb1934232c26cfc99d195d32b67558cad1b3e266c6dd89aa9b3f367c4dc4eab930a3aa64b78ea792b23a964a18ea39262368648d8c95920e32766ca88f4994b22646c64d959b2e36546528c9d1176225c64a4d959b2a239a6cbc881191321544354c8b8fd2322a626c7e7191532d665a8c4d19122d02626cc4d169132d665a8d9719122cfa6cbcc4d168d347e68f8b091b2e2c0268fcd1f162132166428b071b2e2bfa642cd1f161d312e6258d991555312e6878ab6990f321c6cc8aa8990f343c55a4c6998d236645524c699a1e2ac264bcc9718d231d44f64c699b3a27ea64bcd9b1411327e64f8c9718ea27aa64bcd9d13f1327e6cd8a069943328464f8c7513d1327e6ce89f69943366c5024ca99952328463a89e6994336744fa4ca99b36280a638cc71195236ec4d94ca99b3e2702659ccb3195236ec4d84ca99b3e26fa658ccb1195236ec4d74ca99b3e26f2657ccaf195236ec4d64ca99b3e26ea653cca71952326445f8ca0994f36544754d8d9b1a329c64f8c97117936366ca88e89917322c6c68c69190e312c6428da09d4311e43784e9f858e1bf415e86570df53a765818dab16093a6e614812b020a03ba6dbca7514ee35c46db4e998dea15b46d74da98dfa0dd46d44d859856361274bcc29056a03cc0774e95984e023c03a806499fb1c043a68cfc9d2733f43804d3f8df60bf469f4e91985606e415981b298fb31f43774c7b986631ea747c4d302a22254449846108be36fc06e86ea9d1b099c3ac826898f310cc2788c789d172e445cc82649d1309ac39682649d0f188c3c0862a9a27344c6944cef99de1bea742cc2f01193a0e17586fc9d03148c3794e7f8a3e1bca73ec5130de139ee29086f29cf314743794e77894e1bba73ac2570df139ce6158580987330e435a4e718cce1bea737c6830df939b634486fc9cd730ec36a4e699866168a733c6810df9399634386fc9cc702843754e6188721baa72fc43b0dd539762a386f49cb7150c37a4e598bd21be272bc5e50df1395661581b29ca7179c37c4e51985a0f8a727cc370ca1393616e86fa9c9730a40774e4984b21be2723c25f0df1))) (q (ReplayFast.packedGroup 6 0x348e5718ae51b02348a720c96b1fae25b25c0cb81170a3902822c15302ae1c2a7fbcff708ee1bba721c0771c85410e04780911839404e17f83170dfa308434c9012a0833f8c566503f83ae3a2281ec07b205940ee2aa86a91c0540e65f2902ca06f0d147755035861a1a4c37e5033886a10cc60f50318df206fc724502f9bee1ccc6fc501f8dea10d480f4ea18df63a846fd502d84ce1d54132502b81e603d47384e498df2391c3938e48986f30dc386501f97a62f3c80f86f4a0531bd46d38e3aa04f18f43115025806e344a633c55307ee398266fccdf18cd408e7d18c2d1841400e80186f4a04300dc610501f8aa23c9c72d501d8c363c3480dcc2d20330a046105017806e34a280ac1071d05404e6168c22a023166c7394e198de6384c3958e18a01f108431d86229e271694789500d82a6055c620500798c215a480386f2a017123467350098c7a18cc73a5001a0021bd2803c07b1b25401621686ec99d31bac1e28ce8a00715a471d50018ad23bb27ffc6ef1fee38827fec5510aae38927fdc0fd0242392a7fcc0f705fa0b9a7fbc0f91d421bea5bbcff116ee2ec46104ff5812a10c43764ff38b7a2fd460b8c229b47368c0af86f29fe31bb406280711bb13fbe48b891902a205646104fed854601ec1304d5f88b6357a5d4cde3175238927f5c0c901961c2a6cdcbbb184131a62b68f3a9d9f328c6528f9910f9316637d858718b1325631e8d05051e18aa673c42d19cd3aa66188c229f0310646f64c4d989a24143758f8110d23aa46958fa91929304e6098ece9ed73dac6098c689a1f304c6874eb1989a3ac26cfcf691b3d322e6268f691916366c5144ca19ed23282753cc4d19163a9c4c64c9f9ed2327a75fcf691d7d315e6268c56994f31346534d95991631346ca4eb3989a3aca76fcc8b189a3da476f4eab989a322c7554ea5989a322c7524c75991631347b48c7514953fa66458c4d1d513f9e6458c4d1d4e261a756cc4d1916325264ecc4d19163272652cc4d19163292651cc4d1916328a6d0cc4d191636844b04eb599323ad264dcc9919353a7674e8eac9a3f3a7468f4eaf9d3a3aba642ce9d1909366674e8d989da73dac7694ed19ed63b42643cc13190d312e6098a9318953f967b58abe9fc73dac5604fe18836107460f4cff8b2633fc37c4fdf8212392a7eec1d504c12dfe6f18b7f1c3d36c66d886f49fb71d1470e4fd99b7224fc4a44fd78a6a14cc6114fd59a0a193437b81d704c131de37682a31bb231dc03b803d1839398e71c871f1cc53f4e72b87991ca53f463778e770f0a359a7c7c6371f1d3f3e13d82830e15337e66f86f09f9b225422f889298c71be452a8d1d18c53f2e5748aeb1a922b5c56c4fc98ab6381a7e3cae31f462b927e2cc8b189a32746ed8d2a9f87085c10c870a9f83169c31986229f7f1bfc199811f1c393ef650f86f7147e29047ddcdcb144e282c5094fb99ed6304c56386fb143e1bdc50a8a271482293c52e8a6d14fe2a346438ac1159a3ed45648abf1a1e2a2c53d8a6914b229347dbca3b147a372c5058edc9f6b3a7456e8f831db63abc6cc8fb399ea374c6848fae9cf339e43c98db49b4713b43784fad8d260c3c37e4fb1854208b41304c99989a32647d8890518de3eb46d14fb198ae368a637cf7b11e13dae37f8ab91d3e2aea626c8b7189a22dc45c8f6b18de1bc27b5c0f90ddd313637d8ea111713a7674e86fe9917322c7c086eb078e31327b4cf691ed61be2609ca97152a304c32286ea9f5f2ce465a4fad994e3aca7d5c427080237ca7d4cddb11e53e9e37e81d7067a3a0a7d2c6f907ea186c6bd4bfd97fa2fec6f74e3d848a090471e4fa38d461a846114f37852a0a643854d218dee075c6904f7d9efa3cdc6104fa197ca101c1324f9f9a0a19341354f9d839e09c47444f9b8b2e39ca7ccc895019a224a7cbc03f0ded3e56213842b183d3d3e7a786f29f2700f471bc0291c6d37d66fa8bed1bdd3d2e375845d07823d2c7c8c7751cbd3d4637983fd1ea13d2e7a586ea9f1f0fdc6a64d838de214ac2398d829a831ab46a04cf18dde1aac23a8cf09a83350437d4f8d83763e2e0e98e549f132eb46104f878442308263ec6ef098a11c463e87731ced3e162628c229f072ba45758cf715aa2b626c6c5831ce5318e52c8a6914f5328e6518c631b193e066268dd119152df65098a269d17398c71e8e8b16fa30827bfcae30d462b927bec6f900d609d467c4f7b922e052c48c4f7994ea0a1c53b4f398dde308477b802b1e7138ae1bd81d704c21d8c1364c8f8dfa323c3ab8e2a9eef2b2456c4bef98b612145f74f75922e136448c4f73928225227b8cd29176233026a2ca751a8a29da7b7cc0b180a394a603cd25180e35327b6c91709a624627b5c9d119fe274a609ca9518262a5a7b4c9d10b26274a7abc2f91ead3d9e4b5853312d92fbe5f784c09ecb2f941304f5d8a523d727b1c4730d2237ea79ec6f30a563cf27b0c3f1183d3d7e44a889301ba03846104f5d8a5e1c327adca6d14fd2f065e0870a9eb314b473e4c6598ca30827abc2f70e153d562968c229ea725244af4f518a5a39ea7a7c52d07fe39ea7a6c3ed1be532461dc8c909a2b1bcc23d852b1d012fd62dc8bf50b79332e37c8ccb19920fd468a4f4b878211746ae4f498df216443608d4c9e8f0f1435585b89e8b1bac32083c51e87) (q (ReplayFast.packedGroup 6 0x29ec880513b8ada1bb289cd04115b544de38082b7226b1c041bc8e92a1a7401c8698de8a267333469251318df61a3c7024f29824e3ca2897cedd225b35b46cf512b8df607041b28e34a253107c31d85a70c493f0e0f48fc30e160ce47004d6f974e2ebc6b751279dc63b9a892c2690e6209aa891cc551bb61bbc7f7907320f544864b5818b12d9447e0c6893f12da252482d4ff581ee3882767cc550dda21fc7cc8c9c994b31546528ece98ab21444298c551fea1bb285cc94b12be38226d1cda321721bd288ec633188e3a1a869c07b21a5446e8528a2aa2333fac689511780f2098288ac63b0dd5444e123826aa22313bc2788c1e9caf1be46bd87a11cad32966528ca31f9a21fa887c38b0dfd405637c86331a493be637e8ef903ae4052754c2810c2a3aa2886cdd1006216ea885c6eb018e43b2884c1d706f63fb2746c27500e23a32883c6f50aa63792882c07b21f9440e6588975131543ee11890faa2033f9456450fda1fa098287fcd3f21f543f63af8262a1f733547ce826700e2308287cc0f31c992e5e73a8b971c8d43de0848e9699633acc6584d9f9d66367a659ceb319653af67598ebc98e33acc6384edf9d663b7a63aceb318e943d637d8c1d01e643d2754cea9184143d637d8f231ab233ba879c35f06c642d2878c6fd03ae36a45d38e82a1df32fc67150ed8dd600ac71f505f9a0a3e7c870905ea1d71bd424b8e98a1d31bfc1608e1ca1cf1bfc15790e5865a38725c7c10b05e92e265c48b8f04c1438e5d28c20a1c309ac5ca82609f5f29645378ecd20fe3b5474e8cf51f5e34246e98d9915d22b6c820908b14fe3bc47c3cdc714c93dce4bc8db91b923dca81ad0351f5a308274fce9f0dfd3cb61e78f2c9faf3f5c3784dfb9bf61e947c350df8de615a483a8c1f0902343286ec91709ca24627b3cf670de138264bb893f195d408e7d690229bf7177c2ee8dfa9f0f177c2ee8d4a9ccf1bf473387a51cdd349e27386f50ad240043c18d26a0272b8c572869b202531165198a35188a3e1a73bce770ee638227fbcff70de1436e66f8e7ca1b3131c2658ccea04740d481150d7974e38b286ac33d05e9434e0d18d92a1a301bc83c50cf8a9e15946fe4d519466354451a50cd8dee0d240208dfe99b71bf41a48cda9d67266485089969da73b4c75990cb12193ace7598924a197245c48c8749120943265248a470466175c37c501395c6404c5724f2d883a3cb2863c6fb08ea1644862cdfb0f4a352a861c46108c6308a813c293204d43060e48e5499b71bf41bb8cdaa17f169c64850bd824e3e4a85dc6eb052e00c46d94c6ba08631aa706c6fb1ce21e6c70650b989e61bc285bc4250852307a85ac149028a1c2a859c8f319521bbc49089231ef624146dd5047988e411a858c23120d6411c37c50af8d9a30fa739c585188e39ca856c231188209a2855ca7b14fa371c5328ee29a770f4469d86eca09b34148264eb78d7239aa75dcebb1d6e25ac4b6896312ae1d3c4aa4c039cbe300c73050a99bd241843804c979a0a09840e886f6994328cc2e58a349fc71bec683870d0d7239c2609cc131fc5312e6258fe29da3312c7684cb19962328262bcc5712493b4e75989269fc73f8c7694f699fc62b3a64fcc9f1ed2325c50e50a7993e2862852cc9f142d321e5478c86a1473fd421886eca1434284378856103361baa850c6ef0abe1bc284fcff5085e1bb2843cbdb210d42265b290889c731bac06390431c7132f6379837b00e632f45cd8264a06f40dc37f4ffb81e23fea7c0c6f50ada3e027c9c0911f2542761598f8ca097349c37a4f019e021bd2779c4f107e23bca775ceeb0dfd31ae5ae8c6aa11b07bc8464e37807638da829c2c920a535fe5718ae51afe412a809c3192025426e15c822f037636127e9cfd30df13f6e7ed86fe9e5f3cbc37a509999fe1b8c0e24ca99d6232a284bc3910dfd4256376806f1bb1314e2758c529cf339e4379509385860b1460e50918b221b042f6508f85821bf2846c2c31f15422e5468c86a10f421c37d5085890213a484250899df23e2a843cf0d08e639c2842c46f1c35380e35f8e02a1072fdc5f684c298a70fc482a4ff59fea314c37550818dda37643918d28a0ff304c7684e378122047471b507d9a921bf27b5d06f1ed61c2a83dcc9d1d5a34ac7bd8904a0f31bb46ec87251a2d343e53d8fe59fca2a2c68750778d3a2b926e0c6331b813e162648f84a0eb13dc27a8c1ea0e72dc45b7889511263d7c06886eb1f9a1bb27e5c6fb158a2b2456e8edb1d3a33d47d78d091ba63f2c6cc50719bd21e5c72d4f6b94663dac51a506f946a28cc11286f69ed708a437b4ee79dce3daa836c6ed05460104694506b8bae08c437c50638dfe0ccc83150698b5e282a833c6f51bd2396c63087971c2d41968078d338b4e34ca831c49b1c3941861c786db0de939fe37a8deb0ef637f273dce7b0f1239fa6b0cd610de1398e73186eaa0bf2edc610505d8de625546e4905b92be25d27e4c6ef078a3f22767c6eb10d23b3a82cc62b0efa18827c7cf8f0df134e669c8ced0e1533ce67986f2a0af17642ed8c1ea0ab176c2028df2a0a708d4828c1b703ce3e2a827c0c9019636946604db992f636e44aa895ea09b1bdc0f48c7ea0931bac2ad90489e0b0b0c782504b86161c2a824c6eb0c760f1472f50478c6e188a673cce70de9) (ReplayFast.packedGroup 6 0x190463383bd222137d62b58df49fcf3f9c6cf51bfa37e2b8a908c69515c9464e83f8a7f2325384e4c0919ca40b1bcc36885692409364e6c98b931c2545f6365917ca41f15a42738dea996325d47515095a12a1bb28fcd1f921713a9e7538cb098cf319c375520d9a5632b2905c93f1fcd48261e784baa40f1bcc36884070aea48162428e78a407442c66a52018cf219dc73c4e219c3e1c7c71050b3a166457a8b1ca3d22c547fe20c856b23bd47f620c9186a3f73bdc7ff4e7f8ad239fa8fcd1a112e947de5e48bc70e15447e6958c33223e3fba8fac89501ae224a747cd2b1d1e24628e8c895112647447af51f38546470a71ace350df538c611890bb04a63a2271ace350e7a38c28f8d045184144066b083651a9938ce37d80c9019638cc6604ef388023bca5f6cf111e7a308a5fbcbf717da12f2618cc31188946866e489569d1f23cc74786eea3d347a46cf4d8795c62b9468d8319062e361a864cc3321853ede1bc82611adb1bec1aa834f21f232fa64dc8f3194e3b4c64d9161129a3aec6388ca32166457c4a49147131e32cc64f90a7143e28ac7608fbd22ba3b1437b8905158e1bec56a86fd14ca1bbc4348c4d195e35b46cf8fb72192458c5298a5f234234745368ae315ca3b1c77883170d3241fc84591a320823b7c88051ef889631e2817d02f0dd945de4b5896d031645da6bec8670dd623cc37786ed10fa3f3462a4efb82363bea78bcf171af937de0d48df69cc3255c4ba8e091cc239028f6c3171c69463e56d8fb51db62b245638d49231d44067da90ab220136be2b58daea31305148c451eb9ed22b6a8f4d1b91ad945068d18ea49b17219c4798d8b1a5630cc8a04e619eea34aa5f9cbf31cc138ce07b8e32a3cf22540728892a3cb427c0c98deaa3c729d453b827d050a1c2a729c27d1ca53a3e6958c551d1e245a8f0c98f196540d6571903515c9477e27385531cb93aa61438ea8a3bb3da47e54fdd86ea307465f8fdca3b724848af4d8b90ce1bac47986ef1a5631547b68d8aa38708f48e151d980e20a1c13151d79b7e246288bc23d222d3eae1f88faaa3ab32fc8448c1ca3a728ec8b151d19862430a8e7c6ed1e72330484051cd9b7634aa8e5cb93173640b28e4cd050522350a8e3cdd1006216e27d5c4eb1f55471653a8a7722ea0a1413e9044a1932b1c7de915d14ba29945368ecd20fe2b5437e8fb72192458c53a8a771ef2468430d9012a38701dc13051c1820a373a8dfd18b15c946f623f869108e614ac72251bb9a56252a8dccd2b195d35d666a8d74a36f28cc51a8ca10b8e1c328daca7514ee3de4754512fa25e3b828d9ca15144d46c66b791989d53186c75451af94d246b651d916314b146ae0b6816f04c146a651982211469469e7db9162a34b1bdc0e5821519c9468e48b89191fde30bc8b75191a0822c4c8c851a194ca297c8ca519f94d2343a6bac26b04ce072c6ba519d931632c28cdcd2b1296257a8ccc26b21c2366a8cbc1d104c146565368ecd1de241fc8c9d08b1daa41048c8cadb231f2ba48c6cd991f65320e69d8c82a3170c5c18c8c20a0f7067c6ec4fa395c63e8c57250ab94b629a4855907b14f546260cb8e24a10301c48404efb82c23bea684cd09183940be03d902ea17f0f2c85f51878ada36c43ca8de89dbf3b7c63a8ee1230b372c50551839dba3b828c0c585202145fe81786ec9b231bc43608d90a28725ac8a1896ca2fb15bc61f4d8d8b2e36328bdc6f52222441a6bdc5911af542c611c90b0a2f33b1c83f4d45920a35125f9cbf319a135167f48d44a2b70fdc8ad5177a28630828bacf79184245ce53a828114ed35166958fa918a93ede50f86f7142a289c7db501b94ea29dc7bc901b1a89452607d9148a2631bec2c79130a2e316246a6516f89a61364611516d92d625d27b7cc151ede308a8b5cedf1dc145a653a827d14ed459e2fc8cf2a2cb1a5434b870c9917107c1de8e609f7310046804f8f8b123e3a83dcd1d14a5342665f8d849ba7374c6844faf86ba0d8438551239ac21b047265141a282448a698cd311f5d31568a08c5520f53f2e6988fca9f6b34c47da50c99a6243247dc4c4d98aa45046264fc5a28231547e24ee1a1923b82759d14118aa3acc6454ea798aa45047534ec5a1923b12688d0c91a21365662a8d949dbf31548a08ede9d5731548a08eaa9d4b31548a08ea49fd331547f44fe798aa45047f34ead98aa45047564c9d98aa3272651cc55194534ae8a08d2a9b43450462a8da09d6b450475a4c99a282326449d895299eb34c467a4d099a6234228b1d0c9149945868a08938a2bf450449b515da192293a8adc6411e912f166d1815d1bc93d562958f54978303cc7255095833e033c84a4e339c662f047268bc51c6531d68a090c918aa287c63a4fb39a623abc7d94fa3a06a30bc7d1515998863e9a8abd1112095369e6d39006a2ab32bc751cea31961454e69d84baa2a31bbc01886ef01e60cd46f1514f97762ebc610514d8b2240528a5c0fd229303c47254d319a62452437e8b230da62c92698cd310de54526591837d1649326e8a089391935451e4b28db8991f310c1be867f191d451663081911cb9331e6688771198d450e298818d0de53bee0798efaa28324b46d1892e9fb31bcc4ab89631fb144ee51985c31469434e37a8de921a644ea89fc0d71bf12e0e5c18c20a27b)))) (q (q (ReplayFast.packedGroup 6 0x487a679cd6d19e53ede31186271f82169468291111f6e1bbc1c5906107123f0437886330c46169437a91110c4e3e4c3268d6d0bf2361463c8c1f1e5630a46f5904318c231da7dbcfb706f201ec6b68207207a37146f58f2b184e0fc463c8d09089a0584079902f19c63a4c891819f1ca647da85cc6ed10fa3a1c21691871946169c2d286271e5636ec8bd91111a0a1934324864f07e231e48af88691bca3c045f28449088a3a3c2aa8379112a42e48ce8c9b12da35cc67685090e1a486c60a8eef1c8216ac2d484d71ca1487e2c29014a01f1bd43758421201e487c2d292129f6f3e4c03d8fb6a32b2f9413b902c9823399c37986ff07161bd41c4906118221bf431991950de2472431186271f8216946828cfb183e0fc463c8f2121222f942f783790462460613b8266a3931bdc1c586f5086a10cc78a842d0dda428c2c88633070a2f2c19c8cfb2066169478991c9230231cc1bc807b21fa098c80a828504fa3fac83d870a9f6b282c64f51958dfe0e241c586f520c21bac210900f1f8216948bd86f09b730fbc83251519e56461a608c6ff067a1bda90dc2311882099a712c197175247147124e678dfe399c1a286f69ccf23cc83086ff07120e2c377831f0636399c37886f509ce487c4348ca519520c8437586331b9224fc56386fb24362b5437e8b1313022bc45438dab064624142b48485200636ec8af894918221bdc8308bcb0dfe0e24190832306360c7c1c28af107161bd44c08b132436399c37786f109ce487c3758869085a1bb47cc887f189a23cc6528ca9120a36ec8af893f129232b48fc919d214618cc6e48a871b560ce47c98e3322a20e2c37a85690de2139c37d86fd0712418466b51519ada33cc4aa8c9a9823483c3118efd092e304437b8a1f14ca169460f8c2707e23bcc376887f1f323e4c6268d09195a03cc8a891f91c9a282c8ce91011b7216a451a4db991e6329c769894d194a32a44828dbb22be25244b28db919323aec8f08ebd1d86429c5158a3f22ba1bbc5098a2723a648648ca8a6d15c62b947668ef1062e1a6483f908b234641047528fb5225a2b2476e8fe51dc242aa679c6ed05460de403d8d13040e098266bc42d0dda10cc85182a319ae16142d2862b0bf217c46799015226a05840b18d0899af40cc7958c2919ae342469d91a980ee34a2719ce330df544ee48288f30dde474c64f913b23523822733c6ff1cce0d1437b4e678dee1bfc1c590610dea1bc427383892006486c37e8cfb090a0c8490f863315e236ac18d832317960ce4733859111e6329c7698c9910d2329465489051b76457c4a78ebb0716418437a84e70712400c37e8cfb0dde1bac3198dc90d82352456a8b1313022a1c1c2842d086640cc376887f1e2a16947898f991f26313431591c91f36460450f8c73129629944b28db923c23af449f8cad23f246748538a2b1d823ef48ae8f592142065c6e68d831aa2308c7ba8ea5225a285451391d3243229b47668ef12116304c76a8e9d19ea32d46e98d9915d22b6c7b48fe521563b8476f8edd12aa282c1bc807b215a098c8a6827d1f853d664798ca71da621a46528ca9120a36ec8af894f0dd610b43768f9910fe31344a589651b72478449f8cad23f246748538c991d763af437e8cfb2066287c5158ec11f7a45747898c730b4a46042c88f9b214612142b484e70d823d6437586ef0062330c71f92231c61330e71286c11e923d04661916f244246927acca0b14263d64505893f0dfa33ec81985a523023c4c63985911f3610b43768f99185621fc24285691b92139c36086ef238e370c35286a9244e299437e8485120a352456a88f30dde04bc48b8ea5225a327c8ca8ac501e6198460e8e650da6470a913ce1f244e0fd47a08dcd212208c42a782771bae30048928c1b1cf13d667128de31fee3d642b4922722de16ec26084bd17d614ec9124e678c46189c60885a51a0a307c1f88c791e4242445f2823104ee09a4733902c9f870a147e14f5987ea3d62913c56922de130425e853b17e248966c18c22a4470db47f552219a7612f2608c6fd0da2314c6088c1e99872ea4661521f8dea10848834e678da631cc733521d806e388a8cad2192329486e37f833d0ded3b165378a7e9957245c0aa8918993f36748b18a1f1db931ae61490329c13468c752912ca02b18cc80a911f8eee3962730c9570de6398488f8e08a3af475c48b502395c6408c572518d922e45bc48c4edb9ed23f2c56d8cf715d23b6c8c64ef996c62d7c77c4b6596c62d946354e738b4a2f5c7394ebd9d7a327a638cc71193d3afe6388ebe99eb33d4655515da2ba3b1290cd15d14bd45868ae8a5c98af315c8b04ed39da64582659c9911965457e491915ea42f0df437e86d306fe1bca869d0d30de53f0e7e186f6a0bf193482f520fa41e1bd28fed1fd0de9477e8ef86f49b5f36bc37a5187a30e1bd2645cc8b0dd537ee6fd86fa9e5b1264796508797ba421a844cb612111325e3268c96a3ff47fc37a4fab8baa3eaa77dc2bf1df5456e8ad86f8998f331c3755145a13e4512693cd270de93fee1628ffaa15742ac631514f9736453a7d7d0411f95367e01580c7028e00d4711520ba416367a719c0c901963fac7198faf062638d290ac6f309ee10142b48cf2a04b1bb4063902499230f2c64850c9912a224c8648f5ea2cb459457252138dd6) (q (ReplayFast.packedGroup 6 0x4a0636d86f4a4ff073466d527d8de63d742738f0ea4f729bc766907f1daa3a7467a8dd31b322ba456d9041211649e668e8a7e96c32d9c5b08cbf06f2098293bc6f50832441a93ad1db1bb642ca741c12309361bd28e6c9050dde23c46ed91cca1af435c74150118b0e40427a5c6eb0c763d2a5bbc10316ed49ce6d0919ca4e329f47f2526f8dea49a474c526d84e2072c7cf526b80d6398a8f8c28523e148de6f092369f7f0d140f48fbea4d3126c70e52678df60cb487cd0f90df53dc67b886ec99db1bb40628ceca1cb0d148725265880a121482a85070a4d498e6a08e1ca4c31bd42a785631cb9497692e86f4a4bf120c699525d9e563a6292dc5650ade317a899cc5f226549461a29250a4b30cfc7df4f439e861c025c8d0610e0131b685085510aa642ec3774fed86f23fb2823d0470b7e31b26c2c2cd1b092e665cc8b9104cd3dce4a48fd912ca3dca92bcb6f16d201c466a8266a22708fc8894e89845e0754744525584ea01c40628e84a4a734ec63f5251a15a4394377524f8dea36c424d90e6a49b0dec13651f983ae43826d0cca51d6224348ed894b1b4247e43785189a3121bba73fcf2b1cfd3ece6cc8fb298fb1bbc2468c7ca4970f1435584a8a49313c46f9524799be01a47e94f6188de3d828d0cea52341420637680c5210149164ab8fe6a2cb45945714df78dda01d46fb4e219c421bba921c1bf1ded4906376887f1f323fa27d9c6db1f65339637b8e110eb63392790c6f90baa3c827f7cfef1bb61bba5d7cbaf174e38526e7c6f301fe373a7faccd51c913bfe3778cd51dfe3fd276dcad71db61bf2863d0c70df536e61ba81d723e63782823cf5d0b8231b27a1c37719c542b68568700a4630a8c63f50ad8db642b491886eb0de213bc1c4863708423d0c1dd91110b4a411a918d0ad24621bc427392250de548fe3198d331d0d48c685686db0de2154427784f107120e2c699911d092610b46f486f109de13c41c49230a15b1b6c85686eb0ab2108491f84930922311c1c48db8a47f0e2c72d50ad8de242b491286f30716349a8f7cbad174e0502856c6db07120e2c3788551203e42b42488c470c6610b47438f2f1bba47bc6994db98dd636e46744dcd8ab2373291ecc731bfd48ee6888ec6a473047c77b8140a46f42f460e52358b9e1adc301914ca467353c3198d429c1713247054d378c0634da863c6c1218d36461fb8d90a18f1bec35590c6971f0dec0eb8b8e9a6f17fc66483c31a6d472e8e58c20a46334cc628911d089e3c92629c43318a5439608f90e4a45f19342168ddca45b1694888522b8dd60fdc674511f9996332488f4fc3825a3f0a914c4df18bd43c637e837521e148963768041035240ba60dc36b02020c2417a4dd795e2366269bcd371acd41de83b8ae29ccb10d42198f129e8f34cc7a34faf94b62b148558a691fca2a048458ed11f5d489e37e83751f4d3be668283450dfa3be463f4dc38d82335a8e3c5512222396a8d2c0e318693be637e803f00720dd40eb8ef921e2354c65f905ea44318cc69986289c63252482d919c9e673ccc61a52239952376c8ed50ef86f243ba661c6fd06ea3be2868c6ed018a4342817c6ed054640ba908d21115c53f0e0958c1ca0f324fc4a490790de142b672d877f1bf9360e2a98dcd8842396a659c9751965340e6518ca510fe47fc434520f9e56483a736ce6d0f16340a719c6eb083a38ca787cf0f0de5322e3758641191536ae6d586fe9eb31bac4348ece9e732dac5b48b6d1e713ef651f915c9f3744b46e486f09c1321fc755c6f11d563724896513587161c02645cc8b188d3b8624c8c469adb45b43758569214235b43c18dfca0f731146178d50a393252482e4e519992135c62f4c3f8c961b3c2bb8c3e996b0ff46864e8f8dda21f47474cf599ea32d260ac5851ddd33b60388d28a2db1bd42a9842122d9403e80786f4a1ef058487b4d158de615a42738d149ae710046f74ff3877a3c528d0cea323423a9a603cc071fe634928f8c28123e1321e53d8c8699371a943458e04a3ef42ac64352098ada4822729d0a7145530c66188d509b8b32fc7ee8d4b82c63a5268ac6f308f614ac68a4e43997e390a684cd571a1130362378c0d1a95316e2b48499079e316a857c6d90c9e42ba63bc7791a193c4e78a8f13183d487e2428bef09823edc6114cd7983e3c542378d4aa3831bcc1bc8161238141e665691f89adb42840ca916ca3531bb404791a8a2db1bd427385691bd9445e1bc91169cc339848b64d159a1a1de468a4cf3a0ba4672861c8952186224a7dbc4cf09a21c32719c6eb0c820ef4633500f9946329443f88691f03154c7c050b9994636ea5e5ca3f22c139f67aa8e7c9ccf22547998892a3e30a1c13e91f098231bdc58986ff071218cc608893f0de2399c4ab86f30716260437a8af1150e0e145e5906111e6329c19c833d068a241448690b90dfe0ce4830838907161bbc18f831b18221bc480786330df6399c37986f5070a0c8c1908bcb1c663e4c7db86ff06461bbc830838907160c7c18d8c110de2403c1908f9317960e1419c8e331cce1bcc37a90a3085a33cc37786ff063e0c6c6088e67068a41841c4838b0de2403c37a842d0de62f2c1c283391c66428c21a832306423e4c19e86fd0c661bec6d5837900f60a8c6b690791a2631840cf820719ae09b488886071882) (ReplayFast.packedGroup 6 0x224c83991f508d236f48b68e30970f1bc45c38ca510d2328c43f8da31a061bcc0ae86f50832154c8308de49a072e1c830874d1a052e1e47986ef216641e45c389051b763a2443f8d8b1cfe3e4c70986f69f273e4c37b4e7fa16639e483c88f3170e24146dd8d2b0de23a2443f8d8b1f3231342a986ef1b7e38c42b48da3189e30ac830874d25aa106c73f52db8ad241843a692d8a5ab368c830874d1cb93a26859907911e62e1c4828dbb1a561bbc37b8e79192e4a5494986f11b7e38c4744842d0ad2368c37f90610e9a0d4c1ac83891c7636bc8758ddd1dc2415c37c8cd5207d3a261ba8e890c9a36e437f4e898dfe48c41ac80b31fa9325e5af8b67189d2e1e8598b870e9a26048e4919c9c6f2ee477b4b8782ba26048ce90b3127e252482d86f10352042c0b0816306ee41e43778f7b1a5639e44798da30dfe0cfc5c385691c6e1bfc6d086f69c6f439c830835907121bec96c86eb10d238dc7678f03085a36bc6158c971e56377479085db1f3a3a247ee8275016e48e25c3c6ff216639e41ab8e31170e368437b4b878de2450c89086ff067e05743778da31c3a41841c38385065234e496b833f03521bbc3758b871c6e1bdc6108f030082074c14f92d4a5b310848ef52d78842441a96ac21f04254b4e37f83331c394b463248f5c9c272d7c5ae8de10dfd38c6379895702ba24fc4c08e309cc339848ce4d6b98e647cc37b4fa19f4235aa73cc6f5130639e48ce4c4f989e384c78191c8a59f24348ed4d738dda42dc6b98c1ea2ab360c8aa505b82ea05ac4ab896b20b5455643f8c4c9c0b381437d505d82ce058c82e8e12a0f31bc449f9079233a45540ae8980a59b1be46208e48a017402c37a52cb8bae08e474352a396e22dcc5b686fb06ca4a8a862d0c50df54b26246849b21ce1bba963c3890e0143b66208cd5032e037c8764cef87121c028f6c6f90b9e3492661c6fd0692330a67ec70106ea0ac467e4b9b92c625e273ec6f10b1a197c73e4c5d8dda15d462e4b9397262e6c1334f47922e246426a84db0e193e1637d8f2119ad300e14e826f2249492e2b1854c998f357c6634ce98aa618ec2468475078a33a49258c0307da3e142c68f469fd700e40a38140998f154c663522998463d541ff8526a563307c69992b09c1f1bdc50f8c451d85381670287871c1d3a9e31287a30c453a8e23a84a8a57b18ec95e4f199a823c62720d121219136f68908dbd1c81331e1f98cc69f931aac23a8fc8a27f1bb401a913ea58b08c496252239f8a24fc6578ca5244641e43788ea31d4e450c7208c331fdd336666c922899e31bbc2a88cf09db7422c7f28c4b1db5413e827830306123faa6dfc919122e25ac4b691430a6a36fa8c5c6fb06ca462c8f68cef01ee30828f6c6fb037e47b2962c6f91efb0d947be52c388ea3c9a960d12d2567450c95952bf8dfa0cdc17b8e28a57b34cc3124d3f9a7e334495dcb7124d54ae6049909f0c414ade37e833d058236a25ffc23119aa09b2640c56d18c215a464086f29d033a045ff8db4a56b1bbc1e28cf0a567372472086f3185a44846104f25979e34cc79252918b92135c9484b83975a2e0a736ce6d0df939e60ae91c98de224fc8e44de79bce30b46324d2f8de6485c1ba8d2f1cf14ac682b9010a2ab1bcc4aa8dc922a93e761ba82311f394abe149926a99a334fc66852ad988631da5c3c147006a031c0158b871c454aae19d83430e152f066b08e0c99d730746758bc0a19b1bdc15181d721994aa6380836505623d0a953cfe5254b347453d4f2589263c92951c6fb05623342950c62120b218ac851863d24d5381e0eb82a304d9334637d8c211ab233425ccc6ed06f201ec0d48bb11bf22e646104f278dde3c9c703529f835201040a0529d8df60cb469f526b8dd633049358c20a5371bbc07b81431c413ba637e81d71dd136860b081631bc135166528d449f8b3f1462a86ee9c3f075c70f50c397be2f747cc90c30dd9434e60f83cf1e7d315e62b89171da6329c47988f10e8e2462899d1330df134de69b86eea0e341c486951a1a3421bc288fd11f0df135b66b686f499af335c37d4ea79d4e3ab67568da0a4e73ab49394e7f9cfe1bd2928d2510dfd43be8778700a5330e243805259a4b21bfa872d0e50dfd40463299010971f0d245c75231a4621bda919c1f1246537366e686f49b07360c37a4f819f021bd2770c4971dc142be2b990ae9937326c37d4f639ec61bea8bec6b322f945368a686f8a52f0b2c0b08fde9cf739ec3794de99bd21bd2943c237250d495603592549f7f3efc37f4c778de631dc7404d858476361291ad2350df148f6682923ca0e341c437a50bd83e642f28f2c6db23c939ce5e98e7298cb319453a5223a44642ca94acb6d16d23fba949cb7316de3fba70fc37b04c5493666a924ca02b405437c4b7f9c5e2dfc70f50cfa19e1bd2700ce0116f637fa948c6b1187147363588c5ea38f471c37a4d459a8a4732947c5c118714a3679391c69c531bf471687411c514a2e28084ff198d33460df8e3498cb29dc7bc8c649f13047c3774b7f96fe3e226cdc2d501ee0b4c7248b971b3543060da90c0a3270bec5dd8ac514ea464a93fd27f0df937a66f487951bd5397e2a98e5f19a20f041f98f0c9d23075474852899a0a0a846ee4b818dee00e45c08ce4a50f01a46a552858dda0a8c6fc52839fb6))) (q (ReplayFast.packedGroup 6 0x16d479f8d3b2461417638086ff0716194c32a86f520661bc4830849b1bd2154479283bf0d563a8e2578ea29a57047c25c8f250ddd3d9e651894912be29945628a55143e3d9a96dcca31292257c5328ac514aa287c25a84ab120a24647b3d0b91fcf46e48ce8fe71ecd46ae5328ac514aa1be450f912521c246ac1388fef12d646e4881912d1ecf394c8d38a151ece289c7f291611f9629b48208ef121153a3e6828e109caf1bc4605c6f50932461a95ac55b2569470e08382e923863072602cc051816395a6ddc38920c23142961c3bf25853cd62c886330b7935ce37f833d0ded36d637985691b6948e619f9238a51f257c6594ca39946476c8af90cb217139b662e890d22be362c47990b8a47b32a48dd8ddb11e5403e75a900e97ab32b48698ebb1b7a2f5276eccad21a63aec7ec8bd49c37386c37a4ec18dea49a46d850eda1da1baa6cacc5d1b2945865209160a433290490c515d94824572853d0a71d8131c68538a2ca14b42947604c3ba14a28b28cec9772339315e62b894ca343315c4a74c9998ae3262769ced31299434e769894e995b3b4c64c4fc59f8a32b2657cfc5195d32a67e2894a994b32946544eb1994a3ac2651cca3195133a667486ea9cbf397c3754e7d8cba39f28abd1570de942de85b90d29d5b3ab48d04d919b221bc26bdcd7b0df13e6e1c487009ad7166c6b552d9a5b21bd281dc6bd20753c965e88f249a5f0de46974e9782363a5a859c70106f2058c11e90b29f233e443755275a1661c02641c981194a3ac476986ed10fe320c7cc92751f3630ec63884e723c23b747e2900111e53e5e82b922ea02316942ec901098773e6c61d52c38dde15449614c4f927e3d4a807cebb201d30ee6388c3b23c12f568f08c70a01f403c6384c3b929e3f6262ecca31d613b764a7894b228d36f637989551b922e6a86ec0c500d6029a8a1d143252a43746de4f9b9932253c75d4c838dda21fc7cc8d949f1342b47c451c5a38a05340a791e2991b071c6468c829d2f041c74b4ea59d4a3e6a922c63b08423a9a73bce770ddd3e6e7cd9244999b33346678d42a4871bbc37d80f3023643e49218e209a2703cc7104b859ece3f926fecdfd0df1390694d8cc09bfb09c48184e1b892e386c2828dfc96db2db46604ceb9e5233aa726cb7316d92ece0e58bb304c5465e85e91969beb1bb485b8df49af71b046bd4d679ace3fdc6a08e4c9feb1be41188ff49ecf29946314ded9bfa1e0c6f64fe7a25a3f9c7b38e40a54b295437c8ee52549492e273854f24953c4637984e70ad63c425bdcb7b170a344a835d06b0e01458e8b18a1f1db9465e1519196992f1bf40e98cda9cd31634734861504ee1be274cc6db1f95489e6218485211f423c9134d5d8dfa424c7d34f919f223572793c6ef17a62f3c35583bf1e4d365e84f81931bd539e653a861314ed3b0e50f86f71d823b0c8c290a496db2db40e58bfe9c63056c7e74d5b8de60ddc6ad4d4d8df2304467f8d4c9e5b169c7964c558dee07440f78dfe9afb04c494f4d8b920a376c967500f9ee6478283cc38920c2189a859c76719c53efe37f87671f7d35166a28cae9aeb0de46ba4b938de601cc5c98e169aeb08c46ba52839c023082731d1991c5941665b08f02992b341464a90591cc53b067608a1f145543ee1ba90faa3931bc48e486fe9ebb3d74941870ca393472443e8ca3216641e4479900f1b16472443e8ca3216641e46be86ed06ae23cc3778da320c21d3493b886918aa2254449907308c638c46d1874d1cf21bb42b690611b2e43ac74c84b7096a1bdc1a288951126038c2318465085a4b542aa91e7218612b4780838706b20d4c08f8c9718ba193c61d8d05068a2f546158c4f03e63e5c91e90e51df231fc73686fa9877307c6138fab1bc21be48728ef91c3a49b437d8f0d1a8235548e88c3b251e1c3262ec74d1b464184376838921d63a6473c842d1b2e0e141c3835906a615b462e8d731e6a3774615902d1dc2313c37c81f318820ca470e500f920a403c6dd8e8f10d24b6c73c4e6d9e1a3c547364d8ba39221f465190b320f21bb473c856d1afa23cc5b58b6d1ebe3f1443484190aa64b528e4c8f30dde368c8e4887f194642cc83c8e791b163dec6958f59084241743788d8b0dde472443f8ca3216641e44798f7b1a5631347ac505d8de6057437886db220d313696d8e789b17472443f8ca3216641e44798905201e36ec6c58f99189a39e496d86f0a5071b1c6c74e318de636f471851c98dee47249418869194a42cc64b86ef0de224fc4a4905d0dd6057437f923716c237844c0919d20b61d2c5c386fd0546361411d81d104da2ecc7ba890500820d146ff4f758c9a42cc83c88f30dde403c6dd86d1080e34ac94a92931eda3dd48d18cd51a5a166437c85cf0bf947269418869194a42cc8e4919d0e9a2602932c6d109d64992941d28320c21d348ff86f0a32f307465f9196a5071bcc0ae86f508321bc42a9856d25a92d86151807b03a22d82807c6f111e61bbc8598dbb1c6236fc6954b87970e1bda7c0cca51b752e1e5c386ef1f02048c37f4f81970e368c37a86f11f0242cc24d900e9f0326048ce91c920f22e1c7c08f990de20d5c37a849b0dde368c37f833d1b42047c3a1928324de45527c0c6f11302467437a88f30dde368c3758867194a42cc83c91c909363e0443f8c55112a) (q (ReplayFast.packedGroup 6 0x44b463291a714b247747b58c309ccf1be474f86530cea19e43808b131ae6255c37f91570dea1954819929925aa1bdc37890611bd212648bd86eb222237948508f2b2492143c2868e4925522b141bb927506be295449f848d11e6329c769850712da2e6c75a8ebb1302478475e8ec31a2221a465283eb19be309c377849b07122a1c1c3838515e238746a08329218a399c6ee858d19fe34148c6908d23b625244af8be31e6e1bb443e922f193a075c68e8a6522f246aa5f1c6eb0652309c37c86f506ee1bdc5f18d050dee48bc0eb926d180632f47008c21020635da5f1c6ed246e04245f14f6b830a3daa8eecac514aa1be45e591831d924a9483f8a6f24f23f9484591dc9e6f0ca4375819f246e3cdc7ef81331b65392637f86f90de23cac9248cdf184e1234377849b09320e1c830838507120ddc37b81611b420d4470e92c91a820ca48628ddd19fe34148468e491cea48dc5de86ed245e494c7ea92cd04e63ec46f88cd302d6469296ac6ff0e020e24543906118c24a6437c893f0de2194c32a91570dea40cc4c08a5512ae0ddc50f86f70f2215b4376887f18ba3b4c96a905d249a2f3c2788f4d2492471c6f286eb10d2337c1f586ef11e631b428785070a1a3e6464190bd1946282c4b68ca9195e3f64896895f233a47848d38a151b3a394c7618a592432457453792791d9a422c6258d931b4237840848ec09b273a7c37f91570dea1c041bb8a1f0dee35cc5788b1321ce498c56290c5208233fc74c908d1fca3c0c60e92a50212460c6c98c30a49b4a6437f87010712418474f86f922ae1bd42b686ed20ba31841bb8d731e2a4934927856d0dda1bdc6d38de0a49f3b041748e149d831bd42b690070dd9417638086ff0df2455c37a8655184e4a1c83286eaa5ab1bfc37c91570dea15b4376870120c20e2494c865525aa309c94390650dd54b5637f83250e021be474f91570dea15b437b86ed0f22418463086530caa40cc1bb8d7325aa41743778f2903a6385296ac7010dfe1bdc37686f11d3e455c1bb8d730ca645ec8e386eb0dde048491b81d31c29455e1c58700a5331c0437b8d73162619e432a86750ca63a7c94c815d0dea40cc9268f1520ae4424376856d12ae3ec437f86f9127e1bdc884887d18ba3b4c0eb8c030dda3474532815d130236846d186f114aa0ddc57891570dde23cc6518389070a41841c392d51fb23b745438ec1220e37a492790a123c20ca43758869158a3b0c6888ec720fe4b6c5fe8df11f3e3f541398c4102d6334c79952998e021bfc37c86f106ee1bdc32a865325320e2c83086f5206634ac37c8e9f0ca6195433c8701162635cc1bb86ff253249d49548d1d0dee075c1c586f520662604562835f150e0e1c8308385127e1bc452a895715e219d472b8f152222415c5329109180621f462e8ed322f615b48c38c691bca1bac43486ef11e642846518fd91dba47847618d111d8e41fc88986f7221221f4651894912be1be40eb8c0314ca2b1452a8a1f1fce1bdc0eb8b8f096a04fc7858bfd17863a3a7f3c905217246ac6828def095624647f35113a5b62ff46698d051f3e245c889824f1ece24145c78b81236134ae376910920ae176c3d184991bd234ac89486eb250e369c6f04fb18dfe1be449f8eb50dee442443e8c5d1da63aec0eb86ed1a3a29940ae89811b42368c3788a5506ee2bc40b4817312d63ec47ea8b9b150e37bc8f08ebd1d86344476391570dde23cc83091071bd2493c375886925b62b1483f524d979e1c0437b86ff1b423a7c37c8c251e06074c329815d1b460ddc6b9906124ba38ec3768c611c2b1bdc91882a300f6381c01b8e1502060ba49264e159c2a453c17a4ea38d563a8a695c6530caa1c0437f83771d3e1be41c586f520661bc483086ed10fe34ac24c8de9127e3174769898124ea358494c92a914aa255c6b987a51c3a35046999129217e189437588690c7a3e646418ea30dde23cc6518ca9195e3f644af919d23c2429c6888e5b214214e491190291fbe38647fb8ea1026616346d98fd721b5488e38086ff06ee3a7c37c838b130224fc62e8ed30de21bd4329865520661bdc6959061093237a46b98e1d1a824aa494c92751d4623cc6518fd923c21bbc89486eb250e318461289572446307408580412182364c91c4e5b8e021bfc1bb8e9f0df20e2c4c0893f18ba3b4c37886f50ca6195481986f71a56418424c8de91ae638746a092a9253249d46b091091d4623cc6518fd923c234cc31286390c6242fc2b2917d12ae19dc33a87a51cb63cfc2d885b3189a3a847b184f91fbe39ac911870d096230e279fc7010dfe0e2c37a86530caa40cc6998f3f1a7648c2735ce6b0c1a18246114ea38932154479283bf1d4534ae38086ff0df224fc62e8ed30ca619541bb838b0dea40cc4c0927520c24aa494c86f114aa255c192849b1bd234ac4828e6d1fb23b748f08ec31a2241743778121244723cc37789050ca6195437a90330e021bfc37c86f10dee26045628d61150e24fc52a8a1f15e22c4c74f8d33225242fc31286eb10d23e6494392372446074c8448f071ca633fc1258a0b14ea284c51391611d9241fc6268473227625b427c85051bc944ee50f8a2711e632bc4828ac514aa1be437b912d2276296453792792116410474c8fe5254a460c63a905ba52641ea626c6551a66194c81986ff218a) (ReplayFast.packedGroup 6 0x3f567ea842d1b75457e37e81d7055e38a495f8d59067a380295fd2bf22be1bd421680730dfa0dec157833d1dd21c047d38d4f03e6368465f8e931faa36ec37c4fa78dea4b2436d91870de14afe8af86fd067a0abc77492bf1bc207cc1bd86ed05463e9c37a8c25084237e4375817100ce3a5465f8700984b1bf461292bf0db6353c3769115257e1bf419e82af1dd237840f981ef0dda0a8c1bd8fa72086019c7f881711d2a32fc3805115a22a454a95fd2bf070e1c026fcc42121463fc437552bf8dfa075c15792bf1bf235947e783850e012dd66d190669acb1bf419e837b00e61bb415181d704da0abc7748d65197e1c026fcc6ed054601cc37e837b03ae0abc19e8ee9212a033c0cf8df916ea3cbc37682a3212a033c039819f1bf22dd437e82af067a3ba47ed8cbf0e013f6e13a86f921461bf40eb82af1c520cf47748fdb065a0b443778f0520863d143784fdb84ea1be403986fd03ae0a8c1bd82610b9e0a1c7748fdb0dea4b2494c86fd1f1633fc80a86f0a533410c60e86eb171a4a648b686f09e5f09b465f8700984b0e2438050cb99fe40526b2c6ed067a075c0f98d64a2bf0e2c3804ca5994a476c8af90cb1f0139267d68e489a63294c37c8ad71a61395649f86f1220646746e48957237139267f28de714f5477e8ed8c6f1945463e7b4918f1f953ad632486310c59303e8dc8c6f195d38a637e833d1c51362637b8de121992fee77b827904fe42d2932c6f716cb2d949328bfb1e2a194c32a8d890e021bfc1c586f5206641846078eb517ca477c63085191ab6392472a85cf1f81395638086ff07161bd49328e5517f63c5475a8655181e194c81991df0a322d946128be518c2356c60e8f2f1d3e074c1ac8377067a385437c4e5596ca2fec78a8c250e023ad45f292650caa1bfc6c48c0f0ca60e2c37a903323be14646308d5b183a074c797837720c23a7c69991530c661be465c8f431caa092c70351df8e020e2c37a9061093237a43784b658e0249945fd8f150ca619546c486ff07161bd48199061181e3ad45f2816317362d943808b9b0dfe0e2c37a90611ae52d963758b650df2173c7e04d739a6649125cdc37503ae47ca932c6f30e021bfc1c58bfb1e2a418480186f509ce1bc2829d2d320a63ca2728c6031f6e3942724c33d1c91356e0b08d5a9e5f31841c586f51bc215a43798da11ab52fee75a8bfb0ca619546c487010dfe0e2c37a903320c22f946ee8d050bf20dd40eb90fd1e421bc27cac3750546075c87e4c0f8dda303c78a86f703ae1c041ba8eb508062fec32986551f2a2f94830928921fa3c843784c0f8dda303c38090610ca6195479752098e0236849544f2f9f2a302c3784c0f8dfe0e2c38052c38dde1aac9614d898dfe0e243804fe19fc215646c44eb59d6a303c90086f0981f3ad438086ff07161bd42b486f29d6b1bfc3808eb507161bd275aceb50ad21c0483086ff0716194c32a90331d6a303c79784e70de1303e38090610dfe194c32a90331d6a19e433a86ef181e0c9408f8f3120ea3a0c90484bb0dda34ec9184c0f9d6a303c27386f0981f1c0483086ff0716194c32a90331d6a1bdc33c86771bd639742938f2b181e1bc49328507221241ac9244c0f91e6329c43e8ca321a6194c38086ff0716195481990611bd63cac33b86ed0cea3ad48578c271cba19e42938c0f0dde2e6c4c08389150e287c37b8d7315e22c4c74f86f1127e37248ef855524ca14bc29585050a0e142463c900f1ee62524375886914ca492437c8a5523c241ac9548d1d1d862b146888ec720fe39f40f48de11416452c8db911b21922f2c7e28a6d220629fc509908b144e41048e98b851d3139f637886ed0caa194c3d28e9f1c3a35048628e7d25224b446fa4e498dee2d84844c1d70546358a5cdc70120c21bfc1c586530caa40cc75a83770dee35cc33c86771d3e368c0b0835902c636840ba86f117361bbc6f285530dd615a429385050a0e142479890e724c6431467f8e7d211248dc3768fd51be92e6e2b48f2e9d6b195438086ff1d6a2e6c72486530dea0e2473386f118f22f1a733ce670dde392437a86551736194c8198ea30de12f1e6998da30dea40cc37b925d0dda18cc8a94e678caa3ad47248e670dea34cc63c86f09ccf1bfc38083891d3e195437b8eb51736392432986f52066399c6b986790cea36ec5e3906324b24134376863322a7188c753906b22114136826856d22a52f1e3808dbb1a0a0e141c483770dee18cc3118ea720d6311c8849275184a075c63f86ed1c023e7c6a9911721c22f1c1288bb720be2efc0818ffb21aa34246b78d59178642647858c8c9ccf370483585cf188e44243768c0b0de13926380838b0dfd2e6e83087009d6b1c0437c82311d693a8e37a848d1bd23a8c8e352d5a1a63f626b1c6f71bc2358c60e5299833e06140378e169d6b194c32a8e9f0dfe1be48ab86f52066260452a89570e020ddc50f86f71ae62bc458986790cea1bc449f8eb525324b541c4838520c20e1c5438de9091a126424d8f2b0dde23cc888917b184e49246538de50dd621a466f83eb1da6428428785070a1a3aec4b68b9b23c23af47618d111c9249d4954835f1cce353c0f48de1063a18848138a0b0212452c682911b1b6648bc0eb8c031aea00ac8228ffc9b671bb443f91091f3236cc70c8ca3195232bc015895f233a))))) (q (q (q (ReplayFast.packedGroup 6 0x368c6d0926e9feb40dc38086ff071210b483082b70dde047c19683451a7a331c5438385070e282c78486f906ca08c468e8a5524264a6c56a86fd11e6329c6568b131302299437989551e223724273856b24c22fb475c92771dfa397475f90d31e7215545788dbd1efa3fd48f0863d052a42943128d11143e193c763911b22ca2f2c5368a7f2116312c8c78ed51fca3ecc6318ae923a62b6c513904114262b1c8e482db1d2638841b690b4a0c7139c2b58efc9e131bdc37f83450e020adc377811f065a0e2469e8633206e10b48308e870baa174c8a84f178d4a3cd281bd213206e1bcc91286f6a06f1bdc38086ef1f7e26044798ca710fe328c8699213244a36f48f08bd50dda1bf481b86fb1a922b146e48f17150e3e6456a8b13141642945788f09084221a46548cf3142631c4612906320fe3b547d98ae915b641048458ef11f6a44b449f914a9e131bf481b86fb1a922b545628f17150e26044798ca710fe328c8699213244a36f48f08a0b0dda3e64273870120c22f446798bd5214a284c6388c2520c641fc76a8b131f662ba456d904121163bc47da84e710fe30748838868983b26046e4912d127e452a81bd0370dfe484c38086f71c831bbc19686ed023e1be411883651bfa39041c28387008242f4151909b235230740798e211e1205240a28ef7052a1c2c0388bcca5173c0c89b50378dda40dc15186f6a06f3c5c31986ff0dde0cb4380876720c2047c37b8a1f068a34f481b909f0c4617542e9920ea06f1c0437f87670dde047c81b8a0b130223cc653887f1946434c90992251b7a478488d8bd5214a2bc494d90611b923c5c54386ed1f322b5437e8b1314ca42046228fbd251610844348ca919e6284c8318a2723a63bc48458c4b231e3f948559183225a24fc8a5528b8c4617542e9920e97a3328c654910710d13c5e37f83890e0144c637d86c122623c3478b52138db6484c37587010dee1bfc37e82c10842154c6b486f309ce3792909d2130ded36466c88bd122212e6649f920ca4271bac38086ff242642b437c82310842154c82490611a4e1c048058b98a4271c0483086eb0e02108488384e70de60de427884ef1b46154c37f8d33216249d46b092130dd610848838da30dfe1c0427386f306f213bc2788d33216249d46b0863b0dde047c2a98e9b17c21bec9458b9919ce3cb47a58f1f1e563c5478685871c1a3c6484385011abe338461983c723f54a2e37d84f10dd64a2c72f8f911fe63832909c6f907ee484c6458c1497331bcc3768b99054606a403d913e97331bcc376804105462e62663c6490c6218925eec6eb08322f746634ef194ca3bc2628cd05054231425ccc6ed06f22e646e78da31bc92fb65ec8bdf1aa230c45f68d0104ea485c81c4ef19de22dec536506394ca3b2c7638a6d1a3a294c6724b7b96f6486290dcbdf17b246dc3638beca55f2dc45b78b690dd6024c9574bcd979a0db490d4f6583ae0dd47b2920097c301cc13a902c9b531bf41588da897b7257c654929123752dce5b98b7118892f665ec8bdb1aa12f7e5ef8be11aa12dae5b48b6b18894b1637c86fd056243c49624e359c6a28525f5ca0b1f6a367490c51278df2295468e9126a07718e481d4eff8df208c414b8031066a391c79c8efe9beb1bcc51a91b7208e37d25f8cbf117d616da751c23119aa40b265ac52d19692f1e37b86fd1736330c6c44e67820248e26fac6c91cf54b46654900111e54a4694990c8970b0cfc08f8140a29725543798caf1a4e23ca802c2a3200a4a2273ecca51a4e23ca70ac3f10ba23f4a6c6cc471b193a7e2c6866ea41b483472a4e4ba2c629628efc90d23bd331e5ef8cc69afb04146be8e4a9bef4a1c91b4efb9df637dc60e4e359fb644b25ddcbbb1c693e2e8e992189b871bec2c88dc2a53307041b28b969ceb1be414b80691ce93d167299160a287440c8a18e5499cb284c6724f05a376483277ac6ef0df203cc7238ef519a933966388ce4a2bf46e48af4fdb927e46e27f0c6ff056e439287cc2bf21f1391e37c81c106ca391a73ac6f903820d9473a4bd197a22f4c7f05277a4ee15b44348eed11e63292777c5010a063bba8b0cbcb1f764582797c6b10981332e2e78ccaa24344846224fcf86e20dac3854d65838207da7f8cdc714ca29a28c3c6f5085a461a70bcc610ad2385a94dc6ef065a4a6a718c917123232ac7188feea1131bdc19e90889877284c61d51158dd61bb47cc886910fe26043778ddb11e21bc49058e959a4e255a5c1c2630ec209a25d6cbad1706308274dc2b71d2539c637d86531ce13df637786f9065a4a6c7be4c7d8dde154463e4b5f96be3c0c74d4cc7998e1baa5bcca151b393a0e6a781f10c4941ce65791b920e6475a624cc491d061bba5c1cb8316f234a26fccae30d3e2b928fcc37523f1311662286f6984b2dec8ae4d8b994a362c479510583ae0dec15191049f4f01ec7034c9f9b3a327c8b08a591a6139b64828e6c9a632b5c93d8d3099cb45845bdca1f144d34663768075008233040478d18a2a70e2c380515f99622df26c6cd331b1a307a714ce2907161c0295fd1e1223538a637e81d7055e38a495f8d59067a3ba41bd86f50e02457c6a781f31bc207c46d08cbf00f23a4c36d86f90c663f5437682a3006e454c8518b7b19c9457e37e86f522be0a8c376842d067a4b2436d91870de1) (q (ReplayFast.packedGroup 6 0x33fc6844d2186061c2a8eacc2723a92ed61ba823117c20b045c78ea3184201e45dc8bb51bc2348401f91d496cf1c041608b6716be05847fb8bc11e853c768cc90d70e022fa490986f70df6164437f82c106ea0cfc377811f03ae35a49128b8f16ca1a4c78e8e051fee350494b8e211a7a050c9655199a1ae1bdc37f86ef023e2fa438090f724264a6c19682c106ea0cfc0eb9225171e34f496586f9046248247f052cb885a41843198c512596445c8cc8e979bc2380286bc6f70e021bfc1c490d70df218cc379906117d20b0419f86ef023e3a5c2168fab1c821bec3608591241e41ac6e09079247e3c6c69292631df211bc6fd520f8e021bbc5f486f321ae1be437f8e971f5610b472086fb241e164436084e720c236bc2b582c1067e047c63f870117d21bcc86b86f90dfe3a5c21684e720c236bc7708dc098ff498c63f8c0d18a131fe37c86fb0b221b040eb863305820dd463f826b04c234ec7d28be51bde37c477c8bf91eca44c2720c6ff0c661bcc377842d05820cfc08f832d1a7a390274bc1d70dfe1be41608375067e1bbc90986ed008242f41518b9b1d2e1bec36085911e42483c84f90811bfe36e408382f51c2238dc1608375067e1bbc08f90cd178e3154844831d24ca470c71082f50d2640aa907c6ff20c243346e085d3241d3a5e37682a324261bfc37790bd0c660e141c382c106ea0cfc08f832d1a7a390484f90811d2e40fc5fd90e71c4203cc6dc4e9786b23a5c65f4e418dfe0e2483086230baa174c90750d78dee435c52a8d1d1302282c4798ca7195a25543798dc91d723afc27387010dfe0e245438385070e41845f482c1067e1bbc589921314ca39045cc842d23fe418c93b886921a636f48f090a51a223b1c7ca887d15e24744562870107122a1c68e8a6514aa260450588f3194e32b44aa86f31b923ae475f84e720c249dc8698dbd23c242946888ec720fe15ac1188b131e223a1c5f68a1319ca29b453f908b20823a647f28c6323a6287c51351d1a1e24adc49f894919e6284c6728a6d23a23674896914b112a224c8f38f5f01c636928e8c6f323fe21a46e4898114ca49e476d8c631f6a474c8968bdf16e647448a54b998e022fa437990d71c822b1452a8d1d1302282c4798ca7195a25546e48eb91d7e1bfc1c48a8720c21bbc7bd8b1324262994376887f1f32328c2b490d325b236f44348f5923c232a45cc8e35214a33946888a6d1d8e29fc83f908b20822bc474c8fe518c63ed4896893f22953e56118837500820a8c7ce8f95207e495c05880b51cce480a720c2310dfe41841ba86ef023e484c720842d20c63ce47be863d1e11435e37b87010dfe18cc11886f309ce0e1c8308be905820dd419f86ef023e484c0eb90d703ae1c0411882c106ea1bbc08f8041217a0a8c8f98f9d207e495c77b8251049a09bc1398ce31a12041c5cf90371709435e376887d085a47fc8318daf1f563c2437d86c10b22435c37d85910d82282c3808a1f130223cc65386f309ce418493b90d31b7a478488d8cad12aa372475c8ebf214a15ac1c4842d1cba15543198af123fe21a41188d1d150e0b045898a651e223a1c5f68a131f7a289c76391d316f629b47d792652306326c7ea926322622fe444a8c1ca1af435c6618dbb1a9e3a0c6f08c5124da3e7c0348b8904923a2a6ddd2631df236ec606cc0d1a653f56379856b071210b4319906106ea353c7418fd5198e193c5f2927c9e13075c19f86ef023e439c94d8f391d0633547cf50379c4206846aa503b8dae40ea5f4c6f70e021bbc7df86f71302282c4798ca70dfe2fa437c870124261bbc37e8ad5206e3c247c2837907122a1c11886fb158a2c4c5f091c111e6329c3809037127e3b4c50590611302139c93b8f7323c241bc50f911aa0df1bf478486fb1a922b5456287010dfe0e245438be90df234745328a551302282c4798ca7195a484c81b8f85127e3b4c75d8ebf20c2139c93b8f7323c242946888ec720fe3b544a491ff10d20de41188be1070e2c4c8378a6d14fe422c8208adb15d22bc47d951c192ae470443e8ca325aa47846a486f91a3a299452a898111e6329c656893f1da63aec75f90a51a223b1c83f8ed5194625244af8a1f22362bc47d98ae915b641048458a7f14da33945e59121220547068e08b611bed41be1a2870106f208c4377811f1ef623cc6728bcb23922e648378bdf16e6311493a90f323a203fc64e929f10f93e16505870107122a1c83086f91a3a295437d8d49158a23cc6538cad1626260453286f312aa37242738eb924ee3afc8698dbd23c242946888ec720fe3b547438ce514da29fc845904115b62ba45788fb29d0f33cc49f894897d33c2437d85910d821bf437f86ef023e1c0483087670dee18cc1a28be906f23a1c6a785a50b4e498c7c290c51b8608c47b085d518f240148488be523013a1e37f8701206e0e24216863320c23a1c2e98cd71816444266bc7010dfe0e2481b863320c23a1c2e985d524b92fa637f8701206e1bdc1a2876720c23c2437d85910d821bf4377811f0de6139c7d58daf17d21c0483083890c663b847434be99a9e2fa42d2926319ad3c2637f86ef023e1c0490982b7065a4a6c78486f904623fd40188eff1cea0a5c8c481991c8e3bd41378273198a4aac9694ff58dee1c0437f90611e121be4377832d056e40dc1a28ff5226e) (ReplayFast.packedGroup 6 0x3f3c7c69275208648dc1c38b8b1eae32247164da98df21bf45b286fb0dda1c0437b83490dfa36a41ba90f10546075c5ff80711ab13d3e63b8f4f05fa323a836d19920da193421686ff19b22d9437d86f90e0233f436d838b1bba176c2ec901f1b4644da67ed06d16ca1bec37c86f32332481c6938cfd0df941b637b92250de61bfc380838b1a4d4806762908b20823a7467a8dd31b322ba489c8ad524022f948364e9f9d3e3e0c6cc8dd31a3e33d296acc5d21a64b548a384e725a131be63792cea4ff374c67a4f8d83de3e32658c95512be1bcc6e486ed1f3221fc658893f181d36566518c6f1b29336638083890dfd34de3778d3708e2336473b5191a082464266dcae919ea36646e94d1f9a3e4a7e76c904119ee2b5276bcac91d3d3da67b48ed698473da456e5041a0823b5a74fd04115b9476e5378a809d9729b47654eb994da2a02656ccad1d71326664c8eb89d7732b475d4e4399323aea74ecb131d393abe5898eae9ba72c4c6e94df399be37ca731ce630df92d765ae8e429ca317fc7285277a4ee1bd294cd2990df1385670a86f8996b32d437952c3856e1c025e7cbcf2585320e64186f4a0630e243804ded9bda1bd26adcd5b0de53f166548fc49e4b10d47924f459e8a1bda654cca51951379e68a8de697772eec8184b6596ca1bfa6cacd9523b53c367868e9f184545466888ec89acb0cd46b24c5998b244425b2cb6507121c025b2c6ff23322d9467d90110e0240cc1c586db1e761bdc91291509e77302c7cb5151a3322d948088cfb20661c0437992150ad23cac1c586db1bd12d968cc86db16ca10b491787010bb2176c1c5915096cb2d9437b8f3b0e021bf419f810b023e1bb494f81430352010485e82c119b649fc64b92391a323c0c037923722fe35f410090e89e774664379870109ce3cec21686db245e17642ed838b1b613cee379856909ce46643808d150dee2d9481d8a870dda21fc7cc8c5d1e7644d43c18435086610844c0900110d223cc6418e7d1952434c8a3928f19e6429c5898f7b0966125c25b8c7720ae34cc61f8af11f7e14a429790471bea282c5098c71184a287c93c8f17199949e64c086ed1f3221fc37988691cfa23cc6548cf31426289c8e98c5d21a6451c9478dc90df229546728a5914de49e449f8ecd1db6452c89792a49ef73cec3c186f309ce15a45b291351ada4664589887f18ba10844348e7d21a61bb47cc900111e632a48a3928f1906260467990a7213e1bdc02087011a2a1bf45438af11f7e3dec5058a1f0c961b3c509911b144e3d3c6128d5123a62dec81a85cf246648c27bdc87f18ba2d9479d91350de63dec21088691cfa434c3768f9909ce1e0c80088f31952451c947898119e6466438086f71f7e282c5098c71143e289c81d86fd1a2a01048678df523a62dec64190a7184a2bc42b48d6d1d9e427c1608a87070e0e1483b927b0d8216442e786331a622b149288d4f180e1bb408f929b1985301e91a8c07226534c63798dc912aa2a1c6988a5b230644b449f91b8a06b1bb402086fd0df2295493d910b19ee40d2603c6a5180d49ee3768041023e1be452a910b14b240d4537929b1d9a49ec15191ce9e771bdc37e8701067e1b6c1c5887f18ba1bcc27385691e7623cc65190d31b7a1bb47cc91990e0237245b2903b150e2604801910724c237946f58bd117aa47844348af11f7e12cc24b84b719e6282c63b9057187e284c853852f0a12411c2838ddd18e2309449f8f1b20aa333c8a58d330d4a44b48138f3517d62c4c7d150778de62b8c83b904f0342051461a8b850a624ab26fac6f31bea0ffc6a850d1885a427c868501fa03e4a327d1ca55143e469c52c8a6f24f23b3476d92a523062dac5ec8fa3193e4b145624cc38dfa010466182a317d236248d4807716d949ee37e834915ae29bc93d91931b522b126fcd033238d41de83b8df9186e35fa5b2c6ef0aa211d48cc86db0dee123473b84cd09622d94377855108ea3c9c67d9011222235a25b2c701091a1bfc85686f916ca3f0c3769157230d2d9637f86f30716349a6b4d0331e753f0e37e82c1192e042c1a292871f864a7a81acac514b234c481a82a319d93c76196811f068a34f436d9244a1f343e437d528f8de625546e4928ea3331bfc8cc838b0e01484e84d92369b633cac6d84be986ea1c02731cc21039e398a8ccc6f70e0241848cc8be90aa2484c8059224a3332fa469386f297d31c043778be91f7e1bda86bcae315ca3dfc18790c897d31bdc37f8be921ae46643808f1d0df208c437d82c11ad22d945c7869316ce042c19f86ef023e484c50f8da5028a06745c28c0319f600fc6a78d3324c6309c5af4c038df61bfc1608d69171e1a4c5b2823103ae300c912810b070a0e1c19f86ef023e3fac5da8143183647bc1818bab0e1600fc67d8e21032e350418e8e271c0a374467f858723aa42da6d2ca0b130223cc65387011e3a1be411886ff21ae2fa449f8ed3220a21f46518f7323c2446c8cc8ac507122a1c68e8a6514aa32b475d8ebf214a3444763907f0df60b046b48b8f0d262d940eb8c0306ea2f849098385070e418419f86ef023e369477b8fcb183634827e5c7010df208c468e8a55158a282c16086ef162631146108bcb005629b453f8af1211641047e58fe518c6474c5138a1323923d0c6b0835f1c1a35547ff4b5f9c0a))) (q (ReplayFast.packedGroup 6 0x2de47258a689d6734747644c8595ce3212748c23b1d21419681190651eed3ab67568ea5142a3aca637ceb118de362a8efce6d18ba477a6ebcaeb1bad32165758c849d5f2ba47574ecb95d2375a638ca1518e13a765788e9c9f7b3ef4765515da2ba3b2a688cd111d953b1e7de8ec6a28f45747634ec9a2ba3b22654cca9228d46ee8dd9146a2c7458c90c520da2c6296a8e9d1d314b539de630813f1ced3b7e76f86f69b2b36549064fd19fa2359a914c4e724512dd65ba86f496d32da49574e3d9c7a1baa7e2cfc50df9381e11e8e06981f303c6a24b6396c62d725e9cbd3179d36566ca923c9e3b1bac37f87011e3a1bcc8ab86f50de24184210910709de0e242788d7321113c7637f87010dd635e4378527383d20cf45cd8f899e524b4a8b8c6f90d8245c26bcd06107164b627c7c6f90d82174c7c750898dfa0b0437b8b9b16c20cf477490889957245c48c8cab1af137668d18eaa9b2b36546c55093a1264b4a8b5c6f312aa37248b550659ef2343a887d10f0de21bd438086eb0aa641946d1842120c23792887c7010e9a41926aec1f31aba378284aca651a3a3d6a691c6ed1a4642540cf910f1bb135765d18d5c995f219c37586ed10fa3f34657512794ca449a964c33d259141968328700a1a7080c1038e1c994b3ac465290d31952451c8f08ce517963e2493950a39952257a7e2c37b03e637840848d5ca0cb41848324e0786ea01dc7034dbfa25a36fc905520da41a376c6df88f31f8939ee37983ff0a5a39ea914c6d1090a15a491450658dee419485186f11e3a38cc37592bd1f361bfa95ec421220e45ec2788bd6a0cb0e2c37f4f1d8dea0e2c37f50a3a1461bac78e8a870dfe295437c86f11416219c758876707160e141c386f513024b642108957220e13bc27890651ae64af48358a652332341468e913706f224146c5893f0df62b147ec8edd12924ad467491e112be23cc8528f811a223b1c83f8e631a922bc46cc88672332362c4a4895f17c2241468e8d0514ca1bac5438a0b220a075c376887d1fc244947e68bdd24da4674718920b1862287c67291a723063d6c52c91f719b5366656a8ed51d3a33d46e98d9915d244e48458f5b19ca48346df91029cc70de45f086fd211e0cf40eb81030212398c88b8e96a1471bcc37886eb0dfe0e2c96c4dc1a502422a78ec3890dfd37361af836f24e94b6637a856925b14ad695a86eea27b475c7554fc99f921bba66dca6919b52f5e5eb85d320c94a9e77292a6a50334747624cdb9d92343c83f8cdaa15f1acc85750758de6307c83a848118ed425e84b9280a21f2b8c5728d81237e0c54069910e9d3f1c048308ac70dfe2bc41c48e9f150e44f2873d0e70dfd2dd6210855916ea373273bcd3b09854a6e10d929aa1cf0cf48734d679ace39da942c6ed006e035c94251f5a52a47d476f4fbfa25a2de2887c0d50e153f864338fe10dd54a6e0178d64a35f343c83d91ae9d773de475d4f8996e62f7c8d14fe18dda21f47e68d449d7745cc7f74c239596308a856d0411db2352456b507d99ee41f26c5ceb11b153f668d08fd899b741045648e9d1846336a7e2cfc5220536a62e7911e98df31bc6524e3d997200a471e4b658e022d9437d86ff1b521bdc85686ef23323aec32685cf24663f8275dc70110fe317437f8da90dee42b44798ca321a63aec37686ef217a2d9437d8f890db64a6c0208a1f15e23e648cc8dc70b9e0adc8878fe107123efc78e898103de37049198a87141621a48518d051d7e32a496a8efb251e33cc761911b1426309449f86f31b92282c4c08ca919e6284c65192d5251e446c563914b225a3ed45f592c31d92296c83f8ec5211646442fc92049d3f2b1c74f86fa9a6f1bbc69b86a718bd4b0e8c18d1520f5464656386fb0dfa2b5c67b91909b532d9437d8da925861bfa6d4c7010dfe1b6c8cc8da907160e2491785db0bb23cac8c34da99b52489437b4da99b524664903906d11e6329c43f8ca321a636f437b86ed00823e644aa86f31b9232b46d491990da2139c37786f916ca1bec52a8ac70e021bfc08f832d253642f41c48345070a34f45438de70db649144348f5919524a3c6588ebd214e34445b88cc115e23bac8878a0b070e284c6728ec920fe43945b4806b16de10d4851926b052a481468a8d8f090a15a45f2907b1a2e34a40d08c951a46415c50f8e1b144e46b49004b6f96d241b4376870116ca1bec37783890df24664922838506ca3a9c31e8b6f011e08c45cb50e58dfe1bdc5b286fb20da1bbc380832d0dda42f45b890e503de047c94d8cc10df20d940208da9233230849218d9f208607ec6948be524092dc637d86f906ca1bbc5b88bbb248632e25cbc6f900d61bbc196811f0dda01045cb8cf903762e541468289246e03cc71090b5055206bc8bf4bbb8df21bec0df8bba9b532d9437d86fd1b520abc37f4da98e0246646d4864d085a1bf483686ef0df22d9437d8dd50056051c37f833f023e0cb479c86db1ffa418c3798dad20d62f149544dd5a0da1bbc5b286fd0e021bec8cc8da90c9a10b437f833f023e0cb436d8dd51c3a36b46a7906b1d4e18f47be4da98dfa2d9437d8da9055e1bfa5b7cb6f25754abe5b78b71255e4a826d4c6ed0dfa41b437786f916ca1bec38083650dee0d2437f811f065a0e1485e8da916d2367c01581472486088c11391891972) (q (ReplayFast.packedGroup 6 0x2b14945d09b25152ebe1bc81d717fe040c5d790d49d4f18cc2e785910d823a9c6ee8d3318f217bc72752a9a55208d465c8f2921ed414e19e81e920a52dde37a86ef17a6471a774cee921113f766308cab0dea15a403d8d5b06ee15b465f8fdd02c6023c5bb4dc580f63712774c6f71dd238a437d4ee98dfa1bdc19e82c10dfa0ddc65586f50ada318487882a300f6320481781d71dd232fc01b8e2b17fe1be42e786c12299360e37a92451b06169c91652a9a552482484e8f02a0a341447949092990b3abc64290f4994b440c687cce516fa3d6c8d6908b14d2343a88fd29f223d4a0e37e8ad719ee4a0a95fc8f319561bd45b289051f0231bc6c586ef13023db495f8ca49a1f343c8ac4c879daa321c8a15273a4e61bfa712c6ef1c4a478a6b8cd71236a1acc5f74e4b92aa1bcc8d68e4b16e62f7c6ec519b9dae466a8bec6d922f9456662591eb23373da488f50c9a0fe422c941ced5228744e488fce9d223d40868458c4b21592e4e65586f50ad21bb4151807b19561bd46308e17200e40bc5c98ba52041447e76590f59ba633d684b8cf49aa732ac37a8b65120a23cc43e90b91cda1bbc4c08d52a28342e46ca8b7d22813c8e5348e9ea17732ac37a8b65120a49043768f9910fe260449f8d94a28346b49608b7317be45025bbc6ed00f632ac37a8c6116ee401a93fc70100f60de4816825124e9354e4ab8d52a15b29a484b8e551a923a7a640ccab0dea00f40488c809c93392489c8ae3215a49fa71fd1b31f0e46148d64dcd9b9a1c0286ec2970062437419a8cbb1c7e42ec8858f2321ea428c1219050a2330ce41a08207040a4462849d0930dfd382e23a86f90d5618cc2c88e0b223d376e4ab86f3120a1bbc4788ddb2172450a665cccb0df12ee6063921ca3972ec48e5521d805a086c90e4e9183d63a426d4cda90df135d649f8d4499571c041c586fea147031c0628cd09c17382c3774f4f8dee1bcc5ec8bdf20f635447aa8f4e9fd3362c4828fe92145416e4aa86f314163e1c8d6905b1d55387e70f8ad4a52b4a549498cab053a35d26a9cca31cc13db68dd8ca925263db2944cddd2512354c5dc92829edb3db486452038dda480c81f4fa990fe39b448292412147428c7d4919a996b32d48ac8f50a0e7241485c8d45218641ca651cca31eda466a6c0cae315ca3604809831500d609d46678e8501b21c2a8dec6f3237a3ee479e8d330d8e331c7db4c5b8de642bc2738fab1a66331c88e849918b6492c3588f5c999f01ac1448cce9c170f0c7054ccb8c66332a727c63307e217b2841cbd32561333e06d8e84a1c346348eb858b23b2438483590149a37484468d9165199e420c727519f94ca34748cf52c1a35a4b047c34ddb9cda241437788f11bb642e48cd4ec59d8a3fc48ed5159a42e4562651c87d19462f6c376529190fa1bb48dc9291181d39e637f838b0e013ac67588700a12707a419e90929ae329d453b8d711cf236dc30d86150d62487a938c90511e649c43774ebb927e3aec3784e5594d2476c8458c4b1a1e3da48f5927e9d73299488d8bcb1a2241fc76a8e9d19ea374c765913921163d6c75c8f7922e629a47f78e55235949c6687927114ea29dc7bc8ee30c36475c76f4eb18dfe1bc4758919907161bd2758c6f10dfe1bac758855b071641846bc86f50de610845e28d91226e48ac37c4d918dfe0e2c37a8eb10de21bec6c886ff0dd635e4379837907161bd421090610ab62f1424690711a161bb403d8b75174a34d437b8ea3250a41226c8c6f10dd6156c37c8f8f0c6e0fdc6c84eb18de21bfc3758d791d613b4e8a48c209d63241443388f31f021bfc3778eb1127e3b4c6c58f730de2299478e86eb0de6255c7a98c490df229541188d1d0dee0e2c830876707121bd44c08a870842154c80791e11cc22f14853913724761bec562907f1a92443c8848ad51daa3a7467a8dd31d9644e48458f5b143e3d12887ca651a3a219c758893f1da6362c7b9898123c2403c853923b20fe1bd488786ff03d2372c377833311e6241437886eb0dda21f46578fcd230e36fc9348c71067a2f2c56a9095255d312649f88671b16255c7a9890511e63e0437f910f0dde0ccc7588ed31ee61bc45328f1d0dd618dc1fb86f71b9607a462484210aa6377c6338bf317ae08e411e823b0462175c5438f2914a642c48a986fea163260480791e11cc2429c83087672162379470e8a1f20d20cf46088d4d22362df47a28ad519fe1b0427e8ec91cb22b1c4b6907f1812457c68d92ae97af1bac62484210c6e1bc46338ddf0aa61bdc37f838b20c20e246f284f117ae2f9a957d08b255d2f9e8308de509e213bc3798bc506f2307c7958c0b17ce42a483886ed18a231847f6807b20ce4a145c981cb21c5312637f838b0de93aee6878ebb2565390e8d08e4298df31bc8d051dfa3be468272acb7d1e0b3c1472a517d8c9645f2833c37900f6419a8afcf5b1d7229d453b8f7914d2186c8eb915f23593e1e5bc8e4a9d933b247c3915ca5672994687927114ea29dc8b98ee30c2a4acc76f51fd98e62e0a7dcc6f309d63ee2724d1391db23a7467a8dd31d96375c5728f7f1c923dda957d139255d3c7637886eb0e021bfc78e86ed1a161bbc1c590610dfa0b0488791fd18921bdc19e92d383d24b4a960cb7317be4b02957ced924ff3b2c757927e9acf3ba465f52199a1e) (ReplayFast.packedGroup 6 0x3c4c37b8c2b229a31cc6b582a3204a42f413191d91aae3ca491b82811da538ee84b8cab18c237b47009089218e1bbc37a86fb19f61b042c88bd31e4218cc705807b06f237a471d9033188e3c4c37b8c2b22e245346398d6b054648dc794850d04c6476416781612292407473850899c16422276ccec514d2422c89c8ed91d3a33d46e98ecb20ca375a5e9ce0b18c232ac5e991970ded2f4e118837917a64222700c6f904620de46308cab1c022f4c37b91979c164a1c03d837918c242f45b082a3232e41646ab8f2922923a8c84b902599561bd46f49187213e40925e9c6f50dde15446f68da309e244dc93a86fb17a611d478a8c589c034224705ccab0dea382c70086f90c66173c7d386fb056e0cb47328497091a31ac6a785a51a6649a48198c79182241e42f790ca98d732ac37a8e010df2173c31986f70db60e243118c6b1a85399684b8cab0dea2d946308e011cca1bdc8be86f91bd210cc21a90ef0b4a34cc8888c29090637b486785551e5e382c85e8fa70df60adc70086f90b9e4882877ce010df20e2465586f518c237a431985cf0dee350c635ce0b217a3e9c37d82b71c021be42e78cab0dea17c480a8cff0b0a31ac8774f2f98be39447975221a02a33fc8774e659f4e1bec71486f69f4f3e9c70086f90b9e164480a85f10be63c8465586f519f6399467792209f4f0de470086f90b9e164480a86071c161bf416086f7217a3e9c19e8d669eff44e476c8e9d19ea374c7658dd715c62b947bf8f771f5a46ba74ac90513023a9489688f31d2a3512700ce0b250e0de47008cab0dea2d947e2917d07122a1c68e92871c1631847cc8905130233ec81d8d49202240cc49f8c570dee42f484b8de91d4e12642468f2b14aa415c8888f97248a23cc6ee8e5d10fe21a47c086470bee17e42f8854f190632a46ca8a1f1a0e37cc92491e1214e31b42838f4514163adc8a891411e8e46dc9408ea52116460c62592a71ed23a7467a8dd31d963b5c8f58ac525522b52700c6fb1d36058490986f69f8b1bdc37e807b06f24a1c151908f1f8a0cf40eb81031c022ffa922c6f5248a10842d2917aa443173c91052b199f64ac2705cc6119561bd43778c7d091a15446f684ef09e234cc705807b06f232ac37a86ef091a31842a88ded09e213bc6d1913704621bec93a8cf11f922f4c37b90831ba2307c15186fd211e30ac0eb8fa7020604245ff8247049e38e2705c6f90c66173c70586fb056e4b1c6a185f1202a16148198c1f1bd21b5c37c86330dde32441df8da9199633fc6b086bb21b23f428c2d1b323093ba67298f451d5d31867cc8cab0dea31842b68ee90dee0e1c5c98c81212e48d437d8d37065a32ac4c086f516ca15a4482856d10fe39b47ec91e118ba3b745c986f907123b0c50f86f718c240bc01b8d3b158e173c6e3863314a63ba44ab87911f32360c6ad886915aa49047d48e611e8a454489186050c0217c492d918d1bba18ac61e85551c0643442d688f3237e30c4505920b1c7e460c7684c8196c20de403d82a3190240bc7818fdd006e401c70b8ad5174a472c11e8cbf1aae2e845ce8c2919561bd41bc8e17239608e483591750ada31848178d3b14ca1e442b4915b23fa0cb436d8385069e453c65586f51e4a37e28a7ce2123e238bc8a790d3170547f665586f506f2385c8e5823920d615b4630902f1a761e443778f25212e37e28adca8714a61be465589810dea2d94482887f1cda3f648f08c5d1dba255c37d8ac5218e35248ad86ef11e621a485c8fa91cc2429c91d907f1daa3a7467a8dd31d9644e48458f5b143e3d128f8c6f90c663c842c88d33202a188c8f891fd1cc937e637c863319561bd46fc85a50b0a188c8688c210396098c14090149bf337e437a4ed19d8a3b94768512387121bdc6408379246a1bec15b8b930df2173c65586f5202a33fc2c28d851e06401c8778b9d1852448c8198e151f82307a877cd851e0632fc8778d4b1a11496e2e786330ade15943c8925b0bea17c472886b118f218ac92f84be9a6f32ac4c086f516ca15a4482856d10fe39b47ec91e118ba3b745c986f907123b0c50f8a870dee318481780371a7648d437d8ac70b9e371c529856f0aca1e443778ddb1e4a3d148a88d5b20fe2b5484b8cab0dea1bbc2a886f9143e2a1c2e78a5316ca241461e8d831a6e445480a8e3f0b0a3b148e3908b21a244e48df911e9ab71bdc64082a300f62e4c65586f50ad231846ad8cbf1c56405467f8d092166352e6a58d61248d321e50f8f449da33b44643523597261be42e786331dd232ac37a856f0aca1e4467d9011207648d479085910d823d2481992b11a6647b48998c911ca23324345847d08e6391428384fb212e37925c9c6f719561bd42b68b930dee2ddc37d8c8125152e4e5b0837900f60a8c64082311e0639345c951859f1646148b14c938df60cb41b282b7052e07a40e08c9322564a6c87c8cb91b352dde84b8b769f773b1c7dd91469d5f3d6c84591391d96374c67a8eaf1daa41fc7598fbb1f792dde65586f51dd22d9467d90112066352437b8389150e4a1c4c08569120a15b443f8e6d1fb2478462e8edd12ae1e446308f9916ee360c85e8a1f1d8621a46ab92411f5239847538a551e8a0de403d82a3205e34748a88e4d006e24fc8bb8d45225a38fc940908b18962ebc56a8ed51d3a33d46e98ecb2272)))) (q (q (ReplayFast.packedGroup 6 0x43ac88e8ee11a9e4a22781cf21212e37a491fd0eb1dc248fa8e4cd9519561bd43198e0b0dda10b432685cf20f1365665586f516ca2414705887d0dda15b4216904b11e642e437786f71cda390c8ef89810df229546ca832d06ca40c454390971bd2302c96b90eb1e623bf47cb886914ca3db41bc8231226e3474714909b23c23af45f08dfd1b424724781893f1fde4b24853802915aa48ec5d48a1f1ebe3d1475290951c7e40826cad0970df224fc6ca8ad50df6435c6a482310dee0de471d8be11a3a2b1465586f51c161bb42b6842d20961bbc43e92d71e623bf44348389150e32ac4c086f516ca24148ef8e6d1ee647848078a6514aa1be447990b90dde287c761923b20fe446c76a8a0b1d3a00c4199829703d233d45d48dd3196e3b2c0fb9139037a422c7f790951e0a3d126cac6fb21ae352437c82310dee0de471d8be114ca34745628a5519561bd45b28e0b0dda15b4216904b0dde241443e91df1cda2604160833d07122a1c49f8f73201e478484b92d71e6221a49698a0b214a48ec83f8a1f223732ac4c086f516ca24148ef8e6d1ee6478452a86f911e642e4377911b1b2a430c8a092bf2502466a6caca550df2475c6188f0517962df484a91ad2337422c8cf919aa1af1be411886f706f238ec5f08d1d158a1bec65586f51c161bb42b6842d20961bbc43e86fd15ae423c160833d0712040c543893f188a425c96b8f3110d24b4c5058a1f14aa299465589810dea2d9448291df1cda3dcc8f0900f214a48ec83f86f911e642e4377911b1d722f2c86b90951b2a422c5be8f7e9c7732ac70586ed0dea10b41c49097181643ac7cb4e0b99561bd47058e3b0932125c82c8da309e214fc29e8d33258e1bec37b91110c66311c7cd8622a22332ac37a8b65091a1bbc85e82a30932444461584e712ae368c4798ca7093601ec1bc8a65120a260437c8a55250e08c468e8389070a39348828df71b9a495c6ab903d070e2a1c37e8ad5229224fc94a8c4504de35247518cc1259e00dc015900d1fb23b747a9921d1c4647847078a1f1416089c91d8d3919494b1e89b92c70df218cc6238622a0b332ac37a8b651c76123447986ef092e126424d8e0b00f60de45328f99120a260437b82a3217a41645b082b71c520cb489b86db07120e141c386f914a649dc96b8a87188e46844348a1f205e21fc6418ca923c23b0c5d8834f197e03cc8a490f71c422b548e291f124762b1c87c907f19fe2ecc80a90bb1e8a3d6c84590ad227238fc94f8e9d19ea374c7658ae51832468c49f8ea497631bbc1c48a87217a416489b8a530df20e1c1c2837924ea24fc1ae8cab0dea2d9448292772342260480788f31f021bbc03d82a3176240f471891bb23c23c148538a651e8a34448848ad5065a38a47cc887f1d4a38fc762908b189642b47bc9169238a388407b8f7118412d8637b8e0b19561bd471d848d0dde42f482c82a316c2125c24c849b00f60de437d8cd50c66311c2c886c124fe3c847a490151e56337c6e28f131e2a31cc6b5908704c647646a392371aae0a046168ed29b8b0a8c37e908f0212371266acac50df61bdc70586f914aa441437e8d49212e382c1bc807b1c7632ac37a8b65091a1bbc37b8385054642f49438d57046240f4139826f093641645b08df7229233547268a1f120a23cc65392571fde4b3c72191a1188a441456a8389150e260496b88691f0246ec8f08ebd1d860e1c8228bb9141624fc75c502f8c6610b491f8627089a31e293fd059046249fa7b8c02b006e0a8c03d8cab0dea3dc481781ad033e45148228d551ff94b5e96b86f4a4ef39b493b887e9c77425c71d82b721122f4c5298e010c66382c03d837918c232ac37a8b65120a26046f49187213e108421a887f10d239b49208c8318fa2b1c37b8a1f16c20a8c8128eed1b46139c277879522224b1c7ec8c470b0a2a1c8f090151d863bbc88a832d217a3fb411e8cbf1e5245241a79267176633046108d2921a647627f6ccab13021bd45b2887f1cda24142738fd923c20de46d192c7150e0a8c5b082b700f644241c38fed207a49d456a8385127e3aa4142827d22022f6488c8d2319be3ae45b1914d141544564c0918710fe39b44828fd923c2299488a8ddb19ba46cc71f8c711e8a361c8da8ea922ba387c72a4eed9c161bdc1518b6118fa32ac37a8c611bd210cc84f91871c760adc5e98e010c6601ec1bc8ded1dda4284377832d217a3c0c677823d197e3ca46758c2901e6378c6218d33206638841a7858524ce38bc8868bb3175a30bc8688ced1cee41ac80a8c1722dd33be65586f516ca461c6308de9084221a464189811f3221fc48291df1dda23cc65491e11d86382c84486f716c238ec37790bd19de2a1c7818ded0aaa433c1519025143e31f45638bd314a6380403d837914ca442481e927517622b5449f8bc9070e42ec71891771e8a3a546888e3f20fe3b14534908b1d3e44e47bc8d71253e46fc4ab8c851d763dda8a6cf2925a531f665586f518c237a421a84331c7642245e98e011c1601ec1bc86c119f63c548198c470dee30ac7398c7d229a0a8c81290bd20b231cc6b58ceb04c6476491b80fb203131f663e86ef0df23c843608cf10d5611d478a8f4107863c3271dd0971c76368c7009089218e1bbc65586f50df633ec3608bd31e42382c03d837918c237a421a9033188e) (q (ReplayFast.packedGroup 6 0x17d463d51718dfe390c37b8e0b19561bd437984e722e2126424b905718a632ac37a8b65120a382c3798dc912aa260469386ef0dee45c437e833d0582126c9698a0b0932125c82b8e43150e3454479856909ce3d3c84b8fe89e9f1bec56392a3253a0cb436d8f4f25923d7c69e8d7924ee3e5c43491a10dda21fc7d48dbd1966440c8528a55219248ca852c90512aa326475f90a510d21bf467b8ad70de62f2c75590c916d23fba629c6f90c66314c69990c91a853fa665586f51c161bcc37b91710932125c82b8e4309ce3fa452a863318a634cc8648d429fd332ac37a8e0b22e21bcc69384e70932390c24b86ef0dee1bf419e82c10936415c7f48ac5065a4b241b28d3d06ea3a6c95b82312192357416b862b00d240227f4ccab0dea2d948b884991c86125c7cb887f1302382c48286f31a4e139c93b91a11b7a478437786f70dfa0cf4160849b25a6282c6e492d910d21bb47cc89551fd2440c4798c991d7e429456b8a871a2a15a491390f118ee41ec296853124aa408c8eb8eab17954216434893f1dbd45c684b8cab1302382c37a8b650de645b44348d2711e6139c2b486ef1ada1bf41608ad71c862a1c37b8d15230e365c376887f1f3245c47a78cf7210a173c37c8a5520a6287c6095085a2e2382c65586f516ca1bcc69388f3194e26048b688691b162f544828c6f1b7a47846e491870dda3e644aa887f1fd2440c8538e43150e1bdc8428ac71b8e421456386fd22e2382c65586f516ca345437984e70ad20b0469386ef11e6329c4c0916d10d2362c5ea890518de36f48f08dc9230e1bb47cc895510fe3fa488190a70dee42f46cb8d6d1c86442c951929d06ca43749358c65143e454452a825504820924933908d1c0e48da8a8ca0b16fa2a1c672915120fe416c940908b2505371e37c8a531b8e35d450f912d1e8a38fc8a88ec520fe422c941508599561bd470586f30ad2139c6f686f7210a382c3798cab0dea139c5b290030ad237a421986fd22e233dc68a82c11e9e349c479898122da21a48c386ed1f3221fc37b8d971bda1bbc6b68ad71c862a1c8298a1f1826295431992a7246618ac87385a5024241d471e8507213a424479486071c0d421637c86331e92141c9138c76a54f1bcc27390c9a1921bca609c90518de36f48f086f31b9225547f49103141630ec5be8ca71b162f548538f8b1d66416c940908b18263b5474e8cf51ba63b2c8f592a7230644b449f8d44a2e332ac37a8b651c161bcc69388f3194e26048b688691b162f544828c6f1b7a47846e491870dda3e644aa887f1fd2440c85385691bd210cc27386f71b2e400c3778d6d15ae1bf47218a871a2a1bec56291710b9e187c2ec861d20ae1be452a9075210a414c2968a0b1aa224fc839912d17962b947e386590cb62fd28b8c6fb19561bd470586f30ad2139c6f686f722e2382c3798dc91956260437a8b6522da21a48c386ed1f32255443f8fe9220624146378dbd23c2287c27390030ad237a421986fb1a4e23cc6538d8b17aa429c37b8d971bda15542a786ef1ada1bf47218a871a2a442c8298e4914aa18cc66490c90de5332631585a51a6641d424085072122332472886cf0bea36d2728c59118be39443528bf1098539265058b7d18de36f48f08e53158a1bec37e82c1067a2b5c4aa86f31e8a416c759928120fe422c7248375244e0a8c0eb90f11dca31dc5ff907b230614b4038913ca2e31be43198f490a0e489c63b50c9a44e17dc2fc8db4979731c45e58b791f0e3acc94090c8a0a70b040188cbb20a5390e1c486fe9c171bfc65586f51c161bb42168e4309de13c469991711fb2390c6d191370df13f6665586f51c8613bc2788d331c161bb42169171158a1bec65589810dea2d94705887d1cda241472184e71fb2478462e8edd12ae1e546d186f70dda10b42b686f914aa3cec53283791a3a08c493a893f1b9a0d8c84b8389070e1d9c854900b150e126c37788f3252a42e478290a7247641fc7bf8d492582282c969833d143e2b5477452c1a17246e45438ce5212a422c8208e9d19ea374c7658ed7233e4b0450f8b7c9eff0e2454387671a3a299456286fb0dfa2b5c19e92d31416339484a908b1efe287c5be4f3b99561bd472184ef1c161bb4216909707123cea721c6f719561bd45b289051c1621f47368e4323be1bb4216856d1302412c37788f32172365431991c9056e0cb47818a651c5240c4529909707120e141c38de925ae43ac7988f011cba302c5438a1f1dc221a42aa8d4f1a6634f483c8f6d21ce3c8463c83f11de60ce4327864923c23af456a8ac7088a35346a991651d86225435d8f45236e3d1c49f8d111d723a945058e3f0062389472a503186f21bd42b6842d20961bbc19682b7046240c489b8b911b4237a48758c0b24de3b846998c1118f2093481c4f038dda1bd421686330c9a173c83c51c99b2a1bdc65586f51c161bb421686fb23923c0c67d8e4f1e4234cc8b8d0970712302e605911c99371bec360859119361bd467d8f211a6640ec319842d0ada302c7808e5d24ba311c8b88eb50c5a14343278fe29c9f32ac37a86fb1c161bb437b8d9523923c0c67d83790d82164411890970712465637a842d181644746238d3318f246547274f038dea15b421683891e061bf484781030dea15b42168389067a075c95b83790462425c5f08de91816) (ReplayFast.packedGroup 6 0x3e2c49f8eac9f77287c49f8e531f763514839907f212a44b48458f230546495c56386fb1a3a29948d991d323ea43fc8df8ad51d5d410e821910a9f3b32ac37a86f309ce495c92a92170a62363a85eccab0dea2d9470586f309ce49dc6e48955130242f4881893f1ea542f665586f51c161bcc6b684e716ca400c67d89811a4e345496c92770dee3e641c486ef217a3e7456a8d4920762a1c48291a11b7a47844798ca717aa08c468e8a650ad2429c50f8e531f764a4c43f842d1e2242bc8de8efd1e62316c6a88a5522c2343c7578a0b158a00c4199829703d24a641b28dfd17524a6c61052939956260470586f516ca24143798d2709ce49dc8d08dbd23c2287c72988f3194e2f548538d6d2006345496c86f71f320e2437790bd1f3a2b546a4903b150e0a8c4348d1d14ca15a44aa9293146628d45b98bd917be32842e391a31eaa3aac6c78f0f230a485c36386cd17ca3abc38690fd158a433c0fc81ff056e0cb493452939a2a347450f8cab0dea2d9470586f31a4e23cc653898109ce49dc5ea8905234236f48f090a714ca1bdc7298fbb1ada400c96c8f9907121bbc85e8f9d15aa35245438869090a15a46e489551a8a395494992171b1e3a04298925523ae3aac84291b323a54a4e37b8d15054608c492b8d1d143e32ac37a8b651c161bcc69388f3194e2604273927717aa24148d08dbd23c2429c5328e531f7635b480192d91f320e2437790bd1f3a2b546a48a8710d237244aa8eaf1caa2b1449f9073225a46cc8e9908523064a4c5058cb700620a5c0f48d649a8b21a48c2912d127e35127cecd4919f640ec54382a3120a46846de91e111e6329c5ea88690de612141188d1d14ca1bbc2b484e71b92255416083751f3a313c0eb8b9b23f240fc7f790a704c241445f28a0b1e1e34046da8c3b0a5a354433e867b0ce21b347638b79208e4254734908b1eaa312c6168bf721f6287c5be920d10fe10b41e68459097a192426b927ca41b0b044348eab210a48348cf8f691d3a33d46e98ecb1dae308c5629127065a0d941268ff89adb425c68a86f7256e423c5d38cab0dea35b424d86fd06ea08c470586f31a4e1bbc1c292d921ce32ac37a8b651c161bcc69386ef1a2a08c46b6849b092e1bdc4c089551b921bf41ba84e724ee313c160833d25a6282c48291a11b7a478461d8c991d7e429c96c886907122a1c95b908f174e2b5c68e8a6511e615a465a8cab0dea2d9470586f31a4e1bbc68a82311ada126c24c84970dee26044aa8dc90dfa0dd42739277189e0b0419e92d3141624148d08dbd23c230ec64c8ebf214e4b644348389150e4adc8478ba703ae489c56b8d1d14ca23cc2b48f9917363e741518e8d1fde09846228be51d8e3434296902316f242548458c4b1daa3a7467a8dd31d9644e45628e9b1746484a65ac6ed10fa32d450f8b7d1f763f1c7af85910d8246527afca5519ca343c72a8b731ebe392a873c6fb1d36439c17b83871aba2e2c5c690ed20593f1e37681d706ea08c48118fc723f209d41e68d051f412de661d8ce51f1629545bc8c47205e3822627cc4f220535b668a86fd06ea08c465586f51c161bcc69386ef0ad2139c8b68d6d0dee423c95b8ba7212e1bd48c38d972405345665586f516ca382c379856909ce34547219171090a481490a8c7722fa1bfc65586f51c161bcc8b8856909ce485472191e50932125c82b8d33240e295431991671a85481e65586f516ca382c8b892070dda1bcc69386ef0dee42f490a91e520221bec6bc8869253a4a8c56a88f3194e260443f8e6d17aa24148ef8dbd23c237247cc89551f52440c8538d15070a0e1c24b8d330932415c36d8ac709ce1b4473d8d510ad2121463b8531240a2f947218a8722ce36043158bcb0c66324c505517d8dea1be431985cf22fa125c7958d330b0a350c2f79014a2fb1be42e786330a521bd48be856909ce37b42aa85070a123dbc7e991cd17dd4a7665586f516ca382c8b892070dda3e64379887f1b9225544c0912d127e3512951ccab0dea382c3798d2722e2481c37686f720221bec15b91e50dde0cb490a84971a66126482b86db06ca390c951929d214632ac37a920517ca481c37686f30ad2139c8b382a32572405c95051e599561bd470586f309ce15a48f28e0b0de6372465589810dea2d948b892070dda3e644aa916d10d23ea4881890510fe477c6de91e11a4e23cc377856909ce121463b8ded127e41cc8968c71194e39b45ea90a70a5234548be8555208e35b480886fb06ca0cb415b8ac70da239ec6a885310a5e48145f28e43150e1bdc885901314aa18cc50f91b3230a3acc83f8d3f15aa45ac9088c5f1a3545ae76a8e9d19ea49546e991d71d9645ac89c91d31b81404e65586f51c1645c490386ed0de6139c69386ef1ada45b48858569090a31dc80886fb06ca0cb415b853120264954668501399561bd45b28e0b22e2481c37686f309ce349c3778d6d22da442c6e4898110d223cc43f89550ad2121463b893f20e644b46538e6d17aa24148ef8dbd23c23e647d49103214e345480886fb065a0adc56386d11cf6354429892051c862a1c37b8ad5213617ec92a901323162f2c7378a0b1b5600c40f48cbb1f1134fe8518d3f19a21c9c1248e84a0231bcc2b484e7090a31dc90a920522fa345481d8cfb20224ac48238d331e5640cc64892290b32))) (q (ReplayFast.packedGroup 6 0x3a445058ce51a2241fc5cd8cf71af221a41c383851f320cb437c8dc912aa410474e8cf51ba63b2c76b92710936125c77092c9205e378443f80f320e6388489691c5243149c684b8cab0dea2d9469388f30dde37244c0918710fe41cc8968f8714d2287c938513995aa44e465589811c161bd45b289050de6139c84b9277234236f48f08d6d14a6321a89cd13921163d6c7628a7514ee3de48b9861b1c6230c48dc91ad225a287c8d95139a2723e041c48a871a2241fc94f8e9d19ea374c7658ae315ca1a6c34c8319062e468c80d91b9215a44b450f8e3ea11f1bdc65586f516ca382c3798d270dde3c8437d8ac71ada294c37c8d1514ca23cc65384e71b92255448289810dfa423c95b8389174e0bec5439097070a0e1c6bc927710d246845ea8f811b7a47848538e911416339449f8cc119562604688907f2506422c7ad8ec514ea29dc7bc91c522ea38c430d8c31243a46e48d68a0b1f7d3a4615b8e9124e53c866b68cab0dea2d9470586f31b9225544c08f2122da21a46c58c05220624fc7a94c059956382c37a86f31ada3c8437c84e7180a1bb484b838920064972602cd150dee32ac37a8b651c1635b437984e7212e400c6028389150e0e1c1c28f991a4e23cc65389811e4245b44348d8b17aa24146378dbd23c2429c37c8a5314ca25547a0887f21c233ec78a8c1f143e36347398c2b1e8a46346398d111d5638fc7628a692116312c49f8a1f1a2a0a8c7cc8cab0dea2d9470586f31a4e1bbc875832d20fa35b4790916d10d2294c37c8a6511e637244aa890513023b7c9598ee31ed23a7467a8dd31d9647ac6118ad51dce0cf45cd91c51ac63ca468950e199561bd45b28e0b1ada1bdc84b8f4110fe345415186f309ce400c6028389150e0e1c1c28f991a4e23cc65389811e4245b44348d8b17aa24146378dbd23c2429c37790eb065a0adc83e8a530df229944aa86fd15ae4adc1ba81d717360b5c16c90e11b0a3aac79492731c42282c64391c51f0e344472a50eb99561bd45b28e0b0de635b4790916d10d2362c6e48955130243ac881893f1ea543ae6b68f210df232ac37a8e0b0de6139c84b8389200643ac65586f516ca382c6b686f309ce425c8018c0507122a1c69388f3194e2604790916d10d2362c5ea890518de36f48f090a70dee2b1437c86c10b2218cc5298d1514ca25547cc911d19f6311c79086f90dea139c8018f151935311e78a8c1f188e287c43f8d8d1ce63d247a2918d1a223aac83f8e3f1db22b54339867d1ce2142c6c7511d8dee34541518cab0dea2d947058d6d0de6139c84b9003180a0e245438d2711e6329c4c08f2122da21a46c58bd5120a31bc6de91e1214e2b1452986f914ca1bbc37e8ad706ea075c8708c871a2241fc49f8a5313021bcc790916d10d231bc6de91e11b92255469388f31f0246e48968c870dea139c8018c050df23b6450f8e3ea1d71bb492ed25d21d6169488e4f419e421be437986f509ce497487585d3071240ba602c6f90d8216447908633180a3d041fa85d31af6300486f516d8dea45b47c78f2a9adb425c6b68d15046234745328cab0dea2d9470586f31a4e23cc653856909ce37244aa890513024b6493b886923422f547c08dbd23c21bdc85e86ed194610b485790eb220649846f290a70aaa486c6fe8e0b19561bd437984e716ca15a46b686f7217a1bb4857842d24c237942aa921b1a4e23cc653898124ee2f5448291a11b7a47846e492d910d225547c08ca32206429c3778f3121d6345468e8a651a92394c15b8389150e316c8de8a55143e48ec7a29095225a24fc9485095a12a422c6258a551a3a299471f8e55233e2b547b4833d1d3a3bac67a8a0b1ba6460c76591271845394e65586f51c161bcc2b48d6d217a1bb421690af09ce49846f2855524362b1465586f51c161bcc6b684e716ca42f437690eb1a9210b46f285551a4e23cc653898124ee2f5448291a11b7a47846e492d910d225547c08ca32206429c2b486ef1e621bdc68a8d1d14ca0e245438c5b14aa48ec50f907f1ca6458484a8eaf21162b5482082c1067a3a749698cf51416374c5be8ecb235a426a6fec6fb158e0d941c48a8718b629546fe923b20fe287c7a2909521163a7c53491ad1c7e2df48968a0b1fde0a5c94c4fef9fde3f6a90dd21b0de5426e8cf8ed6a17b1bdc70586f319561bd45b292d910d235b468a82311b9225544c08f9907120a8c85e86fb056e0d9484d8f9d1f7632ac37a8b650de6349c37786fb065a4b642b484e7085a43ac6f28efd1e62155462d8dfd16fe03dc079904318413eee43f8fa9220632ac37a8b651c161bcc69388f3194e2604273927717aa24148d08dbd23c2429c6b686f7217a1bec377832d056e2b1c1c48a871a2a0a8c7cc92d910d208c468e8a6512aa3eec5b98b6b17b22f7c50f8d8723463d547298eab1b1e461490b8eaf21fe2b527ddccab0dea2d9470586f31a4e23cc653898109ce49dc5ea8905234236f48f090a71ada1bdc85e86fb1a2a1bbc19682b7158e0e245438f9925b221a41188d1d070a29946e489551f7632ac37a8b651c161bcc69388f3194e2604273927717aa24148d08dbd23c2429c7cc92d910d2121468a8d1d14ca1bbc2b48dc912aa485c1ba8d2f06e6363c7408ad517ca14c492a8d8123ae3aac6388ec720fe3b5474e8cf51ba63b2c89c908b212a) (q (ReplayFast.packedGroup 3 0x1bd470586f309ce349c3768fab212e0e2491fd23f230d349e49f8cab0dea2d9470586f31a4e23cc653898109ce425c93b8bd5120a46846de91e1214e35e44348f8107122a1c1c38385211e1bdc7908ac70df635b452986f91a2a29943778dc912aa44e465589811c161bd45b289050de6349c273909724ee46846de91e111e635e44348f8107122a1c1c383850dee3c8437d8d6d14a61be468a8a650dde37244aa8e9114163394688908b1eb63b1453a91731f0e38c48f44d1187122a1c7908ac71ada294c65586f516ca382c3798d2711e6329c4c084e7212e49dc5ea8905234236f48f090a71a2a299437786fb0dee) (ReplayFast.packedGroup 2 0xe021bc473690971cf21bd284bc6eb0e021bfc1c590971d620e2496b84f109de35ca736c6ff1cda382c3798dc91956260469391030dea2d946b686f909ce25547cc9097071235e44348fa91f5648fa736ce0b0de6372465589811a4e440c37a8b6512aa21f4736893f1ea5349e6b686f91956))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040008006000000080000000000008000000008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040008006000000080000000000008000000008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040008006000000080000000000008000000008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 123, 175, 205, 206, 219, 234, 242] 0x4040008006000000080000000000008000000008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
