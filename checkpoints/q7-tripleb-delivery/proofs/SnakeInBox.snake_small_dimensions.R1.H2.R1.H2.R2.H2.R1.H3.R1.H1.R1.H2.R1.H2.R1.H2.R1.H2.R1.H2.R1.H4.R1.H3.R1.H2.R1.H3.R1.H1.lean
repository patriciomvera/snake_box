import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23bc738cf)) (.fork (leaf 0xee19c2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd5da4346)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1722dc1c837)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10a60d418)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1a22c448889) (leaf 0x149862))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xeddd4254)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0xb6d66234)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x13a844)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15226444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12789e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63ac5d8ab)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x114e22442)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22e44c889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12f8ae)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xc758723e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x13365f27c)) (leaf 0x1f63bc7586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 37 4 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x104a07) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdcdb224a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xf61cc35863)) (.fork (leaf 0x1722a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10fe18268)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x5)) (.fork (leaf 0x13e2644b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf5de4258)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xbfd782ee)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13c8c8)) (leaf 0x1de3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc728e3)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11be3026e)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x103e003fe)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xced96242)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13866927e)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd9dac248)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10d613266)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2744c895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf1ddc256)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xbbd702de)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13b846)) (leaf 0x1ea39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19a2744688b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe45c124e)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c678cb)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x117e2826c)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x130830)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xcad8e240)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13f84e)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x12622c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdf5b736c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x111e1c436)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x5a034)) (.fork (leaf 0x16e27c4b817) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x12e82c)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xc357f2fc)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x12f65727a)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x11018f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe9dcc252)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x11fe38270)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x132834)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xd259d338)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13ae6e4da)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 39 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x114a27)) (.fork (leaf 0x1021e43a859) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd7da8248)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1338b6)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x110a1f)) (.fork (leaf 0x1aa2644a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x12b8a6)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb8d6a236)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643484)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13623445883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe35bf24e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c678c7)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1368bc)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xff5f725e)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x120810)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x13466127c)) (leaf 0x1d638c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 37 6 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12681c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722c454889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x110e1a432)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x4e01c)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf7de825a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x11e80c)) (leaf 0x3703e0600b916c2a04c038)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12d653278)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e27c4788b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe7dc838e)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb0d5a2b2)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x11de34270)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xbe15c0f817)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x151872))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x105e04406)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd0d9a244)) (leaf 0x1141bf)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x139e6c280)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 31 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 39 3 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdbdb024a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10e615266)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023fc78881)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf3de0258)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xbdd742e6)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12964b276)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe5dc4250)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6b8d3)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1378be)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x19222424809)) (.fork (leaf 0x17627c4d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1025fd3f8)) (leaf 0x1ea35462895))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x121892)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13766727e)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 34 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x18624c41803) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe05b9370)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da394568a5)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x113e2043e)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x6a054)) (.fork (leaf 0x1422644a889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xfbdf025c)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x13165b27a)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14224446889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12a824)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb4d62234)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x121e3c272)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1422744c821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10960b414)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd45a1246)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13be704de)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 39 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x124818)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xba15426845)) (.fork (leaf 0x16a2b4528a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x10ae0e41a)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xeedd63aa)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb7d68236)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x124e42274)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1922a444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe2dbe24e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394668c5)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x115623444)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4e89b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfedf625e)) (leaf 0x1e636c69853))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x133e6027c)) (leaf 0x1de3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 37 5 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021f43a83d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdd5b324a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e440879)) (.fork (leaf 0x1722a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x110619430)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12d8aa)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc0d7a2f2)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12c651278)) (leaf 0x1ee3bc738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x10f18d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe75c738c)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc738e3)) (leaf 0x1101b1)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x138840)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x105603262)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x122814)) (leaf 0x10d1bf)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x140850)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63dc79873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12589a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d452825) (leaf 0x185703604))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10de14266)) (leaf 0x1f637c6d89b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12c828)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xbcd722e2)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x128649276)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19a2744888d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x128820)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x118e2a26c)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x101dfc260)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xcbd9031e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x136e6627e)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x144858))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdfdb836e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11361f26a)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x5d03a)) (.fork (leaf 0x115197) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfb5ef25c)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xc4581300)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13065927a)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16224447889) (leaf 0x148860))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xeadce252)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x11a804)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x1398c2)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1422741081d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x152874))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x108e0a264)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x123816)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x13b66f4dc)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1021e434859) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd8daa248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10ce12266)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf0dda256)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x126645274)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe3dc024e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c668cb)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11762726c)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xffdf83ee)) (leaf 0x1ea3746a8c5))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xc9d8c240)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x134e6227c)) (leaf 0x3e8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 37 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043c841) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdedb624c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d22e454889) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11161b434)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf8dea25a)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xc2d7e23c)) (leaf 0x1161b9)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13d84a)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3ec798db)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1298a2)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x11ee36270)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xee15c1b817)) (.fork (leaf 0x14227c4d897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x106e06262)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd1d9c244)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13a66d4d8)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdc5b124a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd219c32863)) (.fork (leaf 0x1131a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x134838)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023e478881)) (.fork (leaf 0x10e195) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf4de2258)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x11d88a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12a64d276)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2b44680d) (leaf 0x14685c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe65c5388)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728e3)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11ae2e26e)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x137e6827e)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 34 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13224444809) (leaf 0x148689510))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe0dba372)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17a2ec568ab)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x114621440)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x79072)) (.fork (leaf 0x1b22644a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfc5f13e0)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xc658523e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13e8cc)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1a224446889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xecdd2254)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb5d64234)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x122e3e272)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c629451883) (leaf 0x153876))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x109e0c416)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xd55a3246)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1418d2)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd65a5348)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x20230440841)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10ae0e264)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1a626c49883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xee5d53a8)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x11b806)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x13a8c4)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19226444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe25bd24e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba354668c5)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11562326a)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2402803004003004)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xfe5f525e)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xc758730c)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13365f4bc)) (leaf 0x1de3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43d875) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c440871)) (.fork (leaf 0x1622a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x110619268)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x85)) (.fork (leaf 0x16e2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12d82a)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xc05792f0)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12be50278)) (leaf 0x1ee3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10e18d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe75c7250)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de3ac738e3)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11c63126e)) (leaf 0x2023846f8dd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1318b2)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xcf597242)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1386694d0)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12581a)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16a2b452825) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10d613424)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023fc778bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf25dd256)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xbc5712e0)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13b8c6)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xe45c1380)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de3ac678cb)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11862926c)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x12222408809)) (.fork (leaf 0x1762744d81b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1308b0)) (leaf 0x1ea3746a895))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xcb58f240)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13666527e)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14622c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdfdb824c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762b45588b) (leaf 0x2bd))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13583a)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x5b036)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x104159) (leaf 0xfadee25c)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xc3d802fe)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12fe5827a)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x12223c46889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea5cd252)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xb355f2bc)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x139842)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1328b4)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd2d9e33a)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13b66f280)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 13 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e43a839) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2b4548a5) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10c611266)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16a2744a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf05d9256)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb956b236)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125e44274)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13623c45883) (leaf 0x14585a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe35bf37c)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1a233c668cb)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x116e2626c)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11620c05803)) (.fork (leaf 0x1b62744d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xff5f73ec)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x120890)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x1346614c0)) (leaf 0x3e8770eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(prev h 37 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12689c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11161b268)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf85e925a)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x11e88c)) (leaf 0x1101b9)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12de54278)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x19e27c4780f) (leaf 0x1478de))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x129822)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x11e635270)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x106605262)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd159b244)) (leaf 0x2023045f8b9)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13a66d280)) (leaf 0x1da3ac5686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 4 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdbdb035e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x20238440861)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10e615428)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023f478881)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf45e1258)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x11d80a)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x129e4c276)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2744680d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe65c5250)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11a62d26e)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x102dfe260)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xcd593242)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1376674cc)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 34 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe0dba24c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea3945a8a5)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11462126a)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x72064)) (.fork (leaf 0x1722644a889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xfbdf03de)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x13e84c)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f63cc758db)) (.fork (leaf 0x16224446889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12a8a4)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb5563234)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12263d272)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xde19c17827)) (.fork (leaf 0x14227448821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x109e0c264)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xd4da2246)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x141852)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x124898)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xda19426845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x133836)) (leaf 0x1be3746d89b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x10ea1b)) (.fork (leaf 0x16a2644a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12b826)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb8569236)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x125643274)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3545a875)) (.fork (leaf 0x11e23445883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe2dbe37a)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3946a8c5)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13683c)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfedf63ea)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xc8589310)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x133e604be)) (leaf 0x1d638c6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 5 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3d85f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdd5b3364)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd219422825) (leaf 0x110e1a268)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x87)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf75e725a)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xc157b2f4)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12ce52278)) (leaf 0x1ee39c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023e4748d9)) (.fork (leaf 0x19e27c4888f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe7dc8250)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc758e3)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x1388c0)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x122894)) (leaf 0x1101bf)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1408d0)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdb5af24a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10de14426)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023fc7c881)) (.fork (leaf 0x16a2744a815) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12c8a8)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0xbd5732e4)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x128e4a276)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19a2b44888d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1288a0)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13783e)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1025fd260)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x121812)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x136e664ca)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14624c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe05b924c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762b45582b) (leaf 0x63e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x113e2026a)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x6604c)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xfb5ef3dc)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x130e5a27a)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xeb5cf252)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb4561234)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x12163b272)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e821) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10960b264)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x123896)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x13be70280)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e42c839) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd95ab248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10ce12422)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x16a25449815) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf15db256)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xba56d236)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x126e46274)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19a2444688b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe3dc037e)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac668cb)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11762744c)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x14620c11803)) (.fork (leaf 0x1b62744d88b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1005f93f0)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xca58d240)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x134e624c2)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 37 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x20220438841) (leaf 0x145e84506))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdf5b724c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xda19422825) (leaf 0x111e1c268)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf95eb25a)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xc357f23c)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13d8ca)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x10d18f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe95cb252)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb255d2b8)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x11f637270)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x4207c0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x107607262)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xd1d9c336)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13ae6e280)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdc5b1360)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xea1cc32863)) (.fork (leaf 0x1622a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1348b8)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023c460881)) (.fork (leaf 0x10f195) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf55e3258)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xbf57723a)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13c848)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe6dc6250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3ac728e3)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11b62f26e)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150870))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1035ff3fc)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xce595242)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x137e684ce)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15224444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12781e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac568ab)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x114e2226a)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22844c889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfcdf225c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x132e5e27c)) (leaf 0x1de3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16228448889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xed5d3254)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb6565234)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12363f272)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c629c51883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10a60d264)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd5da4246)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x13d673282)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 3 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 3 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ac44ee4ef59d62276a759ceb3139d3a9e75989cc9d7b26fc75e8ea713613bce75e89ac9de3228c24d4eef914e11b2776c8a308c13bae451845e9dd322840de4ee79142041a772c1b90c2222ea771c71f12a21c8a770c8ab010e3b7e17680cc9dbb1ae476dc74f0e393b6626d88810b7d3b5e1228e789b2b365473c4ed59d06123435784849da703444554ed196e63a1c5ba4ecf94f2144c53d4ecd827a22ba765c8ab019a355c0694ec99d061ab436288b91d8f01bc0354ec58f121e2c73d4e0b90f61f2a6b0c8b7041635841094ea393ca279c74ec49711613a7e258808b11653ab65358e8514d93aa65438a891d4b046c4574ea1952a3a3454b4eaf89a622d2760ca5714aa28a447a8a2a9d7728fc0628a409d873b0c5288a3f14823ad47618eb91d56294475d89ff141e28847618eab1d6e294475d8a53146e28e45148a2b143a283476089fc9d6b284c4798a149d77290451f89f511d627da761cec31d763aac5088eb914063ad44f98eb113c63abc7508ea51d523ab474f8e9d1a6a34cc4b94e9d9d3a260274fce9f131d3ab675689989d533aa44d34ea59d4a26da750cea1138d3abe75789d49d773aac75c8eb71d623acc5128a271426285450789ff140227d44fb89ef13ba273c75d8ea71d4626bc4d889ab133e382c4ce4ebb937e26e44dd80cb1d753b0e7558eb91d6e28ec51e8a2914563afc5108a0f14023b064f689e511ca279a75fca2b1452284c4788a149d7b3af44cd8e8113393af6751899e9d7713bc4554eab940a3a2c5034eb99d6e3ad44f84eb79d6e3ae47558ea71d4627044e189bb135e26c44d5899f1c12267275cceb313a13ade75889de9d6b3ad47598eaf13a53ad675889e09d67272474489ca9d63275c74189d89d5f3a8475589c49d433a9475089b49d4b3aa475289a49d533ab475489969d5b3ab47578d331a6225c2757ce9d12fd3ab674f898c9d573a8475389b29d433a9475089a29d4b3aa475289949d533aa47558d311a5e25ba755ce9d12f93aa674f898a9d4f3a8475189a09d433a9475089929d4b3a947538d2f1a5a25b2753ce9d12f53a9674f89889d473a844c88ea31d4a34ac69489689d4b3a744bb4ea39d3e2612750cea11d4634b4695896a9d473a744bc4ea1930e3a7e45289829d3b22844ba4e9b801224a40054e998012249c0054e97801224940054e958012248c0054e938012246c0054e918012240c0054e8f800a23640034e8d800a235c0034e8b800a23540034e89800a234c0034e87800223440014e858002233c0014e83800223340014e818002232c0014e7f914e228c4624e7d914a22844614e7b9146229c4604e799142229445f4e778016227c0044e75801622740044e738016226c0044e71801622640044e6f8016225c0044e6d9126002a735c891001539a6447800a9ccf222c0054e6590ce002a731c86500153986406800a9cbf202c0054e5d8ece002a72dc765001539663b1800a9caf18c40034e558c5e001a729c62d000d394631580069c9f18a40034e4d8c4e001a725c5f5000539262f980029c8f17c40014e458bde000a721c5ed001539062f5800a9c7f14b40034e3d8a56001a71dc529000d38e629380069c6f14940034e358a46001a719c521000d38c628f80069c5f13fc0014e2d89fa000a715c4c1000d38a625f80069c4f12f40034e258976001a711c4b9000d388625b80069c3f120c0014e1d8902001a70dc47f000d386623e80069c2f11ec0034e1588f2001a709c477000d384623a80069c1f11cc0034e0d8896000a705c4490005382622380029c0f001c22280049c0b001c22180049c07001c22080049c03001c21f80049bff001c21e80049bfb000c21d80009bf7000c21c80009bf3000c21b80009bef000c21a80009beb000c21980009be7000c21880009be30024217800a9bdf0024216800a9bdb10a40044deb884e00226f4c4250011379e21180089bcb103c0044de3881a00226f0c40b0011377e20480089bbb0edc0044ddb876a00226ecc2fb0011375e17c80089bab0bdc0044dd385ea00226e8c1e30009373e0f080049b9b077c0024dcb83ba00126e4c1db0009371e0ec80049b8b075c0024dc383aa00126e0c1d3000936fe0d180009b7b06840004dbb833e00026dcc19d000136de0cd80009b6b06640044db3832e00226d8c195001136be0c980089b5b06440044dab825e00126d4c12d0009369e09580049b4b04a40024da3824e00126d0c1250009367e09180049b3b04840024d9b823e00126ccc11d0009365e07f80009b2b03f40004d9381f600026c8c0f90001363e07b80009b1b03d40004d8b81e600026c4c0f10001361e04f80049b0b02740024d83813600126c0c099000935fe04b80049afb02540024d7b812600126bcc091000935de04780049aeb02340024d7380d200026b8c067000135be03280009adb018c0004d6b80c200026b4c05f0001359e02d80049acb01640024d6380ae00126b0c0550009357e02980049abb01440024d5b809e00126acc04d0009355e02580049aab00a40004d53804e00026a8c0250001353e0028023000d35360028021000d352e002801f000d3526002801d000d351e002801b000d35160028019000d350e0008017000535060008015000534fe0008013000534f60008011000534ee000800f000534e6000800d0005) (ReplayFast.packedGroup 6 0x3acc8468ebca1233a8c4f5508fa0e627ea846d08d115626e423589baa11b26e481389ba9d232d947488b66a1172e7c7478ba0a1132eb432a8baea10f421c4558c6b05e231a2843cc690ebe31aa820c8ad208222ec66587f919994106665900b19993eb67d68cf7206233d27d6c8bb1f5a33dc8208cf49f5b3eb445e4ef79a2e3a6468c50859a3e3a6c6904eff9dfa288c77f90731d7227fa77ecefd210a3a8c77b5085a0e627f2751c9e51162279c7518f6f1151420e55188b50a7e2a92840cb9303a22e4283fc165116541f67be8e7b0c8e1c7283dc8bb05fa3db283cc8b1106641de2888566a0eb3df440e507393ea3a7c4fb5071915e04f46cd8140a0df22dc22c873b1f5541b673f8e8b1cf941ae45e8833104941a60e481fd0349419e3028666a0cb164c2c88f4aa0c71a5482c506190d61f943e6505f9162144445888330baa15b282ec7d312a61f3282dc56d1161416634d8e7ea0af1f843e850558c721f7c3e8505385fe0d5c1a2505191761e644a3879aa09f41342cd8f90a09b167c2d18f4aa09708ac1148e7ca093129473f5047986a30dc7ec87031171411645e881d12ae209276bc2411dad410e0b788b2a0830fbc81888baa07f0f7c45e503d917a21643bf881ca0770a4c6e18298a073073c1a050378eea1ddc73d50358a9a22b2819c537116940c642288b0a05f22dc1098d6111760cec1998dcf1b4a39f2816c831117540ae1c68393118d40a6324864f1cf5409e02488aea04b22ec180833520470d4c1aa8e7ca0430c8418f8e78a03f22e430587310d5a20c480ec6dd1171406e1f6830707c940663ca88baa02f1f9c3f087eb117606d41055015995e1ec465850138e021c1473f50118e4a24d4393500f8f96403c17f83051c1622f2807c779117540361f881bb0f220cd2805c39b0fd222da804c8ab010602bc0695007838e0d4c802c34b11f60d12801c8b3022205e40b34fb784623eda800c74d0eaa23227ffc0d71cfe3a3c7994ffd91021b0c26f871c9ff7156c2ac88c89efb1b0c7be4ff9916a14bc2da4ff78c7a39ea7fac6c10c7a1c7a7d6ccf519ee3eb441b88b89fe722dc7a58e7f0bf219927f8c8b50bb616e27f7c5cb0b693fb631f87890f993fae3d987b511913fa63c187811cf53f9e56b8ae69fcb1d5c3944fe381aa22aa714c6e511713efe17f8fbe9f1b22a47c68e2909cd3e764268f9c9f8f1cec7e34fe1915e3e5447d8f589fbf14bc7eec5070a013a5666f8e9519c13f6e18383e29fb330d41548c369faf22ac0c380d69fab035c4554fd39cfe18143724fd1909a215c7c84fcf9156239c0684e9f81123a7c4554e23981230727decc751d2631da7e2cd011f893e66016802f00623a247cc88b5116e22b43f388a90e7618e4330868b0b963ef473f8e2309a213aa7e6c31107b13f2e48c83e09f930c1c1ed4f99916e3e644564fc789a2220431b87209f533ea46854fc59f5234227dacfb511713f0e3d587a911913f06429884911913efe1f683e29f7b22b42e58fbc9f7306ec7dc4fbd8a6a38d27ddc87710a6177c44a4fb98c1e22ea71ac8ad0a9a38d42a54f8d9c4e3e3473f4fb787da0f727c6c8b71f1a394c32e4fb584c624241324f8d9c4e3e327d9c8af07563d627d8c7d112ce1f3a7d7ccaf06ae32c27d6ccf507e233da7d5c8b70cbe252c32e4fa99a0a3a5c6834fa78c7a1b042fc85f69f333e644544fa58fce18e429a87ce9f473d3440e4f978d7e3e5a7d0c87511293e7e45b868f0fde19827cec8571191393e72788a89f3718dc7bf4f99916a172c7ba4f978d7a39ea7cac147115d3e4e2e888b09f231a3434788c89c9f13a449784e69c5322dc7148f4b1cfe393c32e4f8f866e242419c4f8d9c9e39fa7c5c67f129619f27c4c8a90b963dd27c3c8ad116e15243308e3b1e953e1630588310f293e0e45a887d0a6a16ea794cf2911713e061a3890f06913dfe35c874f0e4d3df63608e7a9ef718e43e74f799d2e10427bbc3dd11793dd6454873b09a213a27b9c1ed03ce39e27b8ce7f1e96185c3424f6f80ea126445c4f6d91760ccc19d8da506a639f27b5c8af02320e947664f3983ee3ce279bc06f1e6e20d445c4f69916621742c44f679d0a14142804f6582320d027b1c8bd1ec320d440f4f5f8aa6156479d4f5d9d0a141429885009eb70a9c1518e7c9eb305044574f5790da20bc3fd888c9eab16647a54f538b9e174c4644f518d0225243424f4f906a20e412f4f4d8f0a1e1c73d4f4b8d221a2c73f4f49916e115c34886629e8f0bfc1f24f4586223d0e1fe83d89e831d2c3a888c89e771bdc79d4f3f8e661cac4644f3d849e094473c4f299e521b8479dc6fb1cfd3ce60f88e789e6f01c42b34f3591660ff404081649adf22cc45e83d91ade0592799c0db01ba39f2798c847106a0f82797c3ff07b13cb61ec8f2b8496092473c4f2991721b7472786e09e4f08fc11e8e789db71a8c76d4f258436088473e4f239a4e34da768ced116fd3c867688b7c9e3f3b445bd4f1d9da22de278dced116ed3a867508aa09e333a8454f4f179d422a7278acea115353c4e7508a989d533aa45494f119d522a42787cea9151d3c367548a8c9e173aa45454ead9d5a29da784cead14e93c1e7568a729e0b3ab45384f039d5a29ba780cec314cd3bfe7558a0e9dfb3aac5064efb9d56282a77cceab14113bde75b89ec9d63)) (q (ReplayFast.packedGroup 6 0x422c5d24f17a1122eca768ced11e2e43445b14f179d222dc2790cf211e2e43445b04f179d222dba78fcf1f1e2e43445af4f179d222db278ecf1d1e2e43445ae4f179d222daa78acf151e2e3c1c5408f0e9e2b420c5555073a0e63c547868f0514fd41ce8418aa89df33be48398ea31dea3a9c779908ca3a3145445851cf88b643b445451cd8efa14248a351cb98be31748e58c5d05b6317a8e5c737117147263af82f111553ffe25788ab1d3e129c7ff4f2d917a0fec79651c79d0a04c40898100a19730d461b90472195471674386470c3a17da870c2cd21c1470e74184890909470674c886b11193dee3f38f7aa16f20cc45d8839106a42dc19d50c187f64302834ce8720d146fe74180a3010201aa8dec8b511024312850c83321413f6e45e83ed1fb53ede7db88bc9fbb3a147ee51bb9d0e06ac18081a49f433a0c037823300d53a6e74d8fa09f4f3a1c7d34fbb9d363eea8dcc1f303f23b728dbcebf0bc546d645e824d1e5d3d167a288bca3670a64487829a9dab137c76a51b19aee361414b51af853a23a414b51ad916215bc496856c9f9f3f3c7f14f8f9f1e22ea8d5ce8b014146a61ec88bca34f0f8c45e51a58b1622ca8d1c56b116146862b488b0a33f15bc458519d8b1a22ca8cdc5511159466612f88b8a32f3a1c2fb51958f2e22ea74bce9710d13a3e7478632a32702f4454519189d222a28c7c4eb115146362dc88b4a31716d445a51899d16130a8c3c6e31171461636f88b8a3073a1c0d251819d3e229c259517f8dc222e2749ce930ed145f633388b6a2f7199445b5179866622ea8bbce85020145d612e88b8a2e7098445c517184c622e28b7c267117145b613288b8a2d73a0c0355169818222a28b3c0b91151459605d88a8a2c702fc4545161841622da8afce81005545760a188aea2b7082445b51599d1e07928abc33b1175455619888baa2a70cdc45d5151866a22ea8a7c3391175453609f88aea2973a2402e51499d4a229c28d51479d0a14028a2c1691165450e0b588b2a283059c459513f82da22ca89ec213116d44ee10888b6a273083445b51378f3222ea89ac79b117544ce2a488aca263153c456512f8a9622b2896c79d117544ae32f88b6a2533a6444651278cc622da892c8211179448e41288bca2433a6c44a511f903a22f288ec5bb1169446e2b388b0a2331e4c45d5117904622f288ac81f1179444e06788aaa2230334455510f87b622f2886ce83090944262de88b4a21716dc45a4eb58b6622d2848ce9b08553ac61ac835d118d43b601b88b708ba22b2783cf0721da297c5308a5714aa3b0475890ed14be3b0452a8a5714c213dc5208a45145e42445098eaf14293ac645480e3115628fc5228a2f2122284c26e8a14a1db43b47588a41147e3ad47588a3f221643b488490911462285c77c90731d463bd4753908d1de626a446e89aaa2173ac451f90ed115228ac517910921213ad65148a2f1d6a4242884ca1301522852883c8b50b963fe2882c8b1092a20d42898566a2071cd42688ee2a20307f41018e78a08b22f442d9044a1ff100408c9038a1fb02c40568e78a1f71c744a68722a1f322ac0c3804101993e167c288baa1ef1d5c31b8684a1eb0c2c73c50f381a622aa878cd651cf9423684689bc9d633ac45244fad9f5a33ea877cfad19f143b67588a4a9d473a8c4f45073a0e627e2875c8b3010e061c83f50e99162124c87250e78cc222da872c8b10b2615aa871c7db0fca3e72870c8b9059e0b4c45b860b0dc9437e5f2822317cd437658e8597163d436e45885910a1615ba86ccc350dfa30da86bc73b1fea1c7c3218e7aa1ab3b2c73e50d39d1e39f2868cb591d7e2d5a867cb2b165a2c7458f8b1112022c22866cbe50d262f9a865c6ff119143262c488b2a18f22f43df87c1103d431626d85b2a18717142da50c1839e0d2a85fc119069142f645b90bb8426236c10750b99b16362476650b7836a22e2813d02708d622aa85ac7e120b942c645c8f5b216142ce3a6871ca16322e411682cb04cd42be7a88349121e0d1a856c2cd05be3df477150679e96419c73f50ab828a22ba854cebf0bb622bc45583af008e3b32853c115115d4296417882b1191428e246848f091622e445482cd0171428645d8835107222e40da8332a13f22f47ce88c91056208a84ec6f90dea23227a1cf431179426e45d81b106a60cda84cc8a90182236c05e5097917606d41f68332a12b100483f4f69916612bc7b4509388a6197a780c5310a7239ea75dc88708c53afe45a8ebf031e22ba75fc5e111553aae25784f49d7314ec29e8e7a9d6f22ec1838391066540e61d790389d873a042264efd916215bc49d856a9dff365c6df8e789d5b1abc3558e7a9d5322ac76988e901ad3a8615282a1118d3af639089550e39423e8478ebd1d423aa47848a851d5a3bfc77e8ec31d6e3ae47558a6714aa29a45098ebf1d7628545098a5714aa27944f380b309ca22a275dc9ed14023aec50a8a1314ae29544fa89f7018613b44554ebb941e27f45068a23146e3aec5264efd9dfa28747808ec114653bfe7808ec11dfe28dc5278ec314d13af68418aaea11f2ac455f4eb3a1062ab2784cf091d663ac4527908f1dfe28e2759ca651d62292451f8a4114c6295c47b8a549d63423c51a8a331d7e424677d8a18a11f3bec77e8a1e9df73bec84790911d62) (ReplayFast.packedGroup 6 0x39f2969c34f118d4b4630d85ff0eea465a967c5931cfd4b2e45b845725954b3645692cb8fce4b268738943224d4b1e246910ca58b0d3c1d083489c73406471c912c9c3b387481a52c3916e1f7c7e9c60b1c3344ac70c917c9e5322e47948f3b09263f4a960c8b708b21fd489552bf8956443295ec39d07114aee4598401023243aa818c847206222e295cc8b9092648c295bd11b1c4a416a95ac8bb24e23bc2946cf5125194ace77281b711714ac6397873f1f85416682c85a10b4a4ac282cc59d0b4a169c2d0905911914ac634e8e7ea55f0e9c1d5867ca55b180c8e25143a28a23e48a152ab82ba056c91d52a98a1e1eec88c52a787f6100c88f52a5900e4482951c7d90fa9498e1f69262a54322e40d982a322dd4a7e75a893d23194a762288ec2a5370b9c05382c6a53314cc2978e7aa52f15142a39018a52b114c761529386060c0473c52918f1a0c7445e528f822a45da946c119080243fc342868103a20ec41a0528b917212344219230a5133584943c7f911594a162978fdca46322e43059230a50739fc7a586190d0d3bc645d912d226a181c2878e7e9ca344d47289018a4d322e49348ef0a5031dbc3b88e7aa4ff17fc8cb527d8b8a49ee29a85bea0cf419c45b5279915a17148199108a4bb1dbc92e5277a0620fb488b4d639abe358c8b1527587fe101c88f5273829605447ad52718f5a1ebc73f526f915a40cc7f7526d862e0bf418888bb10664452935c3bf24c549a603a92679d3a22a2932cebf2319410e459913f11da410a931d0312229498629a87e10fad497e0f980ab2485497630091c4a1eb0c2487a525b8352460a92cc1cd23053efe7df88bca4af22f41ff91a924ab05740ad8e78a4a706b48c152519d7e3ad2927c5d90b824632926c11322ed492e18d83191cf1492629a87e720b9491e1f683e4a06340c41f888baa16b14d485a5245917a20c43b99114a48700cc099915ea483187430f83a5062a48ba91fc4d5221948f616f8745117148ee10282071cf148e63bd877d1cf548de30d9196a46b48d439b82db117148d639e88b69dcb3b9430688b6a467310c6228fd91852302c60a523191721cc480e4f578d42088c45b4e998e723a642e98f56a2d322a48b488e322c948be2008117068148b60399192a4573244652522999223282751cc8518c23a8a781cc3b189947566088c2aa3b3304461251db97d630028eed08917a93c765e08bd4a1172f045ed4e919d22422a78dcb23166d3c5e5918b3ca3af474c58651e195ee2c328f1caf716253c2e7858ae6a3cb2ad45655083a1062b128f3cab51589477e8ef91e7189d477e8ef91e51879477e8ef91e3184d477e8ef91e11825477e86891df1805434684090d117d94206844908117ad422684491d71e2e3c6c5c45089a1122f0a8ebd1d71e3a47745a751d7a3ae476c59c51d7a3ae476459251d7a3a6475c58751d3a3a6475457c51d39e16474c5744f0b9e163c0c56c4f0ba1063c2c5634ec79d0634fc7938ec6a1073c4c8418ab6a18722d409a90c31159489e69d8d391d02010c7b9802aa0db08ac34c869f045241b27efce850efa3f7a912c5d31d321d043fd88411119488e3b084b4a443202428e521f9112179a90ec8890b55486e4448564a43322242384fad910e158a77bc887093941061d981089df710841594f079e0e3bea839cf07148a41cc8208a5c9e273c1c7898ef7148d3a5674a8faca3db3a548f651e9a3d247b290bccad197948566568cbaa42732ac65d521199163272907cc8b1935483662c8ea6a41730cc624520998623122903cc33188d48166188c46a407302460f520197c22fda8ffcbe317ed47f65f18bf8a3f73c145e64ed196863b428fccb451da147de58d8b2ea3eb2c6459751f396362cc2784caef1605423e8478ae09df729147894f079e0e3bec50d4f07942e28c2791cd0f1e453c466868f229e33343c6894eb39a1a344a8f8d1f11599423e8f8908f159d3c5678a8ab8a3e347c47598f191e223c1c7848a82a3e33c5455e51ef9e2a2aea791cd111e453ea66818fa89f5b33cc7d651ed99e23eb2877ccef21dd47ae67690ee9d2b332474a51e9998e3a52846ccc52119421e661908c9de733047794ea798ce3a9a77acc651de93ef66318fbd210e31ba7decfbd18f5479e61c91e59846478e60791e197fe477e5f490d197a642068448bbe9e0b2e3c7824f0d971a3c32787cb8b1e1d422e5c38f16a1133c6c844908b170a42045ca508ba1162e8a844d08917613b465aa8ed09e432d4c7904f1f96a23c7a748cb4d1e393c6e8ee8f1b1d222d2c8688b5a9d233a445b451dd966a476e59091d99616475e57a91d595ca474e56a8f0395863c2e8418ab29e27296c8395083a082420c7898f0b14fa29647815083a1062a9a820ca431def285c5164ef993563be2842c9a91df13c8e79190851dee3472842d0851a493c8e79190411dee346a820d0851a453a5674a8cdd2082334a74ace9519cd42368468cdb20823342846ce9519c93bce7798cd92082333a779ce9519c53a9e753908718e53a9e7de8c7e9deb3bd48438c709deb3ef463e4ea39d46421c6364ea39f7a31e2782cf051d4642045ce4ea3a1162eaa782d08917713c367868f0521022e6a782d08b17513c368448bb69e1f3c3c786908117313c368458ba69e1f42245da4f179e2e3c3c8408b969e1f))) (q (q (ReplayFast.packedGroup 6 0x45dc45688b528225054a06940f1b423a847ad8155115d505645a85352239504e3f387d6a8231714458540fa81a49cc457540d9d7e42aaa05c8b51d7e4a7aa04c8b51efa14cc8c55367917639ec91c9366a80f22d42e288a91f12134439d848b23163fd494c5405a46a1cc48cc540389a2138c6b15401915e3afc85393a121560d046ac8dc31cf94ffe01e93fd830e3b329fdc4db11553e2645484591f114fe63b693f790b2209a7cad18d1d7e3e5298ac4d109b64c544544fa78c263e9a9fac5c511594fce6ac90aaa7e3370c6e891570eda0d2a9f7ced31aee44429f6cd3b1a7e394c9259176a7d713847be53e9a7be3b2c81d8e7ca7cf02a426e88aaa7cb2f445f78bf1219a2ef478e4e53822a22ba70cd17d1c32394c73f52bf89ae4afa9f1cf3306ba4f4a9f0c85b223d4f7e45580db00fa43ca95ec38b25794f760438292a7b720cc7a793d9836a22ea9ebc8b7036a0e448b053d5916e06bc89e53d381be0384463525b845e073492d53d19ba239f29e7c8ad0a221f8489753cd8c964ef29e5c0851f413f2645e83ed1f914f2664f921323d23ea496c8ca7196e421c8f58fc510fe4e0a7d1c8bd10b63e8a9e3c2cd05b20b7c8088637116d4f167838f1326da28fa9e1c4d90a6611a494a53c1916e456c488913aa77f22e48ba891723314ef63ab84db0e394eee91a91c9056a1c9a6d6cdb11b5a3d629dcce8d1cfd4b561a0834b1b364b52751d11d126a4422906d2b3116d4bfe7dc92fd232d4b6696c92fea5af4b6496b51cba3964832842d08523963a8a779d2d91de53ef68e58fbca3df3b3c8f74e91a5f23a42844cecf25f23be48448bda9e1f4be47874f0da5f23c328fdd2f923f53c567678f14a3e33b3c8f850819d9e4be477c9080a3bb3be476792f923b9475e7678ef923ad434677c8ecf25f2434460050839df23b3c8414f0b9d9e3be47854f139d9e3be47894f079d9e3be478351d39d9e3be48e98b129e134e0478451e9a5b247a274ad2d91d2947b696c91eca11b4b648465087a5b2421a908d0852421483e842920e9deb472c77a4ea7a396316c75353b7a10a321a9dad08519113ee67728fb911714ece26484cd1d894ec61b8900b1f614ebe73c8ed7275b073414953ab823244fa9d4d0cf15e22bea9d3c5a50b4239fa9d2c8b10b263bf2985c61d261545fe8c2894322fd4e8e35986b51cf54e861d281151d994e7e45580a721e54e76456919b127240d29cdd14d11fa3e529ccc8b9045a3d6c7da506d97ca41b45f353979ede22c29cac1ef03ea39e29c9c8bd10ba447a9c8ca5709ee2952999c8b9181a3f64999538f9166100408c9140a71b22d47f885db127a16ca9c5c5d1225d4e2677c8ecf15823c2a9c3c74f0e514e16398871ea47b3ea48f58fc527053b062ed8ec0a5fb18d431d8e7aa5bb1f9c96e52e18fbe1f52847c5c511614e067678ab12702423a842cc812522320a767c8ad1d9e22c296cd2d9115d3be64568ef9239e421297cd2f911724b8497e88b6a397317c62e9351239648f445b5351a6a222a29c1cd151e454e0678a91f0a6ff0e8c1a0537d917a0fec7df537b8f761ee473f537987620e943e7537785aa0b744635375a64e4a8473e537390b61dfc4135371a3921d4c14e52a9a55222ea9b7c1c7054646ba9b6ca5701c629529b5c8bb116e181c8be8e5522314da616682c6a6cf17fc80c4f5d9cf63fa428c8f5ca60f22dc3989306a6cb21ec3b988269e0322b473d8f010a0a385a9b1c505225d4d8645e885d25e94d7e42e840305393a7674e84951f693bc67cc803b22bd380e45d88b11c02380c2878ef11c7e416a9aec3a507114d6e45885910a1e416a9acc7f726af402c45d51c18fc647029aac34702c20d2a71bd11b1c6e468a9a9c1cb23054d469a8874905b622da9a8c74711714d3e8118f80a69b0d041a481c71b5239f2979c8b71e964bca978d2f122f94d2e1fe83e4a69301e497253478716231a9a2c83523453a6e42a8e9aa68709c41379004a68317ec8cb533f84de3ed299ecca319654cee568815715a54ce608783551f014cde56091e6a66b22c42c9849320e54cce60a8c29187d41ce45891a1126e468a760c4a921913c1e7838ec120e54cc61958348a65f20cc458532da1da11648b34d5d95a2155c56951b1a326459c8d88d5d1cf94cae65787bb19614ca68c98d5d22cd4c9e45c8073054e3ed2992cc35055e30da991d2d311754b2e1a2890d0691387622b8e1d25954c86456850b0aae44c298fc8ab010e444298ece9f21914c6e20183fb25e94c665798afaa62f189414e531581ba22aa989c7892615404e61a9013186d38ce8ce8e3321913a6e4038e9aa6231f9c3e6530f9162142c2e7905a9c4f38a4713901ca61b07341a0530b8bfa465a984c3b1115d4c1e7728e18a60b08040fd8e78a60701ec8d55301807a453297fcc9f1f5e484c6538cb725ad4bf65c08fb917054bee7438e78a47b317491e8c5ea5f32e047728b82a5a70d4496952f78c161e7a97ad11712ce4492973c58f25cd4bce73f90670c0a4bc6495917aa5df295c52a80eb01de39f2976d1471cf54bae0e69004a5d3185c37952e78b2a2322972c06d22d54b8e6218c54a5c32e049598b829c2f44bc70b9130a5bf1f6c3f288c8a5bb3c043e652db8c46201434352d999aa0ec466b52d7a3d2421c7d491eb1d663f1478852d59d62) (ReplayFast.packedGroup 6 0x50f674f910c9f87356c742841f116a22141de83cd078e0f447e193eb09b6138426f88ab1cf6391ca1b50bb90ba209aa1bc647232e186c30f91ae9c8f138474284df1cf6136c45584d111524fac9598e47283e18042fd85fd117650ec45b8103020a50dc1c888b1115a124c36c86cf22ae171482d901123923dfc14c91af010e37144598e7d0b2250c27e1cd5b1d0a107c45a8885077a0f447e18f7d217622a4a1e92b31dc950f685d88a91d0a107c7e18f7d1ab622d444283bd07a23b9485d841f1ab622d444283cd07a60f44a1e88ad24ce3ee445d88331161499e45a88a92892510c08288b1280e441488d88b71172241474e543da80604c44574ee59dc6440c91a916ea62f0a6448582969f730c9c19788b1216e501c45b50bb9f86356c20f88b5110a0ef41e890bb1f7222c445a8e85115a17142899317223622e49cb90ad22e13ee61e683d3280604c445752b3a5663ee445b540d8c8e4ef2a0fc8b922de238c8b95317915e22d494f85130b8a3a147be94472236416c24685771cf622cc328871f0d9e49048cb50bb883e3f0c6ad88b5110a0ef41e683c707a60f4485d8835116142ee7428f7d11724cbc45b90fb239242ec99788b721f6472445a863d1fea48d48b78fb91162465c41988bb115a423c8c588af20664c5c85383a528060c9c1a450bb9cf642b445a9171272e443474f8299095a22b4459929f1d7e22bc089907ea62f188498b532f917250040da932f11753f0e45a888511625114456540191720b648b754459bee37cca2288b4a84748d438f5443a88622eaa15cdf320fa193438e93bd239222ac04382989ab70f4c1e68d5b280604c44574dd5826222ba9f8cdc927e1356e6ad8dd52856508c45c841f116a22141e683c707a65044a0092350e6a1cc445688a9117222ec4188d891b161ab445a8885253e3afc7e190bb283e39f4a068ee528861db4a1e540191721ab4771541f9b12368ca0f913f0eda510285dc8b71b86374485d83450caa1db4a20871d116641fc3ab80871155503645b8d61006a0dd49e08d6728193f0e45a929f117647446c48d8b0ff244d43b6941f287951262e388b09ab722d44429423117250ac6ea8d5b07a60f344089449282222ec40b88b90d5a4d92a08c8b5286e22c4246944511595126a018131115d356e456942b083e508c45c86ad116a22141e683c707a6356c32a837507021c7c9de88ab28923624a0888310da63f0aa08d41128824a7ca0f9400a89351248bb4d5ba892356a9cbd39724cd4a269bd92879d1239f2a08d0eb115d3f0ea1b88baa89304544574d5b879a0f4c6ad9177026222ba6adcd5b1baa50ac20f942311721ab445a8885078e0f4ca24885b10a64a7c4598ebf20fe021c45585d91dc61ccc3958fc3117650dc458848d2889512645c86ad116a2214a2388b0a88b171494c918aa88f20d441353ffa7fe22ba6adc3cd078e356ca15841f284622e435688b5110a0f341e383d3288e3b94305944522ee0db41bb83410692370c1b18e7d1ac248d4771544791721ab445a8885288e3b8ca248da528220d22a24d1d1117220c445a94490d9250dc3f09018a89322e43988735115248d44188d43289222dc8e88dd11bc60cac73e9019006a4a1c94491391dd2375c77d81bea8930d241d288aea88f45dc09888ae9ab722ec1ab8349074a22baa22d42b083e508c45c86ad116a22141e683c71b16507ca2283411b8639f477188b7246a1cd445480352782356c6b3915ca88b22dc44283651dc6440c91a88a91ac242ec73e541f9b4a0d241d288ae9df73bec1584dd5a84622e41e683c707a63754328941ea887465449c912ca883216c413543f9d120ab473e541f8c0237dc6fd92390d5a465ca0f8131115d507ea0f943f0c0237dc6fd92390d5a4712a1fcd890c3e0d041d288aea83f429c8bb5403a14e45da6ead42b083e508c45c88b5110a0ef41e683c707a622ec7298dd50f0a500c6c58103115a50f4a0f5403a80604c44574dd58ca250ac20f942311721ab445a8885077a0f341e383d30e3e465c91a87311baa04544574dd5917622dc1c891c50c3e0d041a2837706ea45dc193902ea807429c8bb543d915e0e94a004e5391761ab4723943b0e3e1b3ca1b542ba84622e445a8885078e0f4c26d84e109be50ac7a68e53116150ee2fe8ee51d6e22da729c8ab0d5a20d4413885b1166394c87588ae9ca7044c457542ba856508c2098419079a0f1c1e988b509c23a1426f8e7b1ca648e4a1d8115115d394e45a84d11152394c9cb943d022a22baa1ec8b509b622ec45583491bc6408c1a7943d1b1622bca0b940302a23752a1ed177026222ba729c8bb116a22e4a1b8e53026222ba729ce5322ed50ee45c86010d5a0d040e88647232d37566ea88c6a87304541a05437820a22b445885c5286b20d488d5433807a39f2a18ce891cfd50461d288aea17737246e690baa847508ca08542f916e22ec0da902ea85b18848cb542b874a22baa14c39f1d41509e4198826a84b22d42e29408a8470e94457507d9dba1d3c326907ca82322d4442841308320f341e99410a8431714458541fa53e22d2a0ec4d109c64c549f6541b8ef65052a0cc8b3227e239c8a25417915e457446f90aaa81f134439d871ea82b18f493f53ed915200d416c91629b1f4adc9bd5411a82236246c793eca823504409888aea823)) (q (ReplayFast.packedGroup 6 0x43caa53c6530ca239eaa52c399072e231aa51c835222d528642e9116a93f0c4c18a8e78a93b2204a23549b88aa45eaa4cc5052235525e30588b6a92b315477a4f63917a1e2c7b15493a5221dfc8875491808a457aa47c8a90066458a9a9d24b26a54d8645e86a7106a4d82a44c6a7291152362849146a5eb4bd445e548b908244a2a44cec5106a42eaa43cf5d1cf55216186830f1cf1500ea0188baa9071234854548185d20b1a7aecdf91bea3d72757d1cf22554f9e9f38eaf11514b0630592c0a8ff4a64751547d915643cc46f8fe2a397472c907547b915643cc4708fd4a02b1dac4029260a457323445d922b197247b47d493831f8a47ac8468cb3196a405464f9228a8f330fca3bd3b718a23ef2a3ac5cb231551ce1458c20a287450c45954718da21b5480c4e3d9c7a39fa977cd4d1a96295c52a92ef01ca22a49c888aaa8c3518c771873128c151be2ed88aaa8db20f489452e3985a4b8c77a4deb9c6a3d2a6f6cded1bd643caa35cbe5122a2f9a781cf03210951a61408c20a8cf22ac17680471fc5518e3589462a8cb3af4a31c2311171518611888b8a8bf503c7fbc6431fed517627084df1fd1516e44288b4a56314ec3c187caa20b22d475a893122393a7607184f9115140c681888b0a80714443f09018a50f08c445c86b12205513696980e901da408a8a2cdcd1cf947464598b0721ba4ab65888b26a71722b422c938a9bab0e941a3890f28a94f164548a2b2789502639888b6a6073ccc9814e53868237141a454119162174486d542b9176143480c54018d6e1aec73d50a98d7612b488650a7a14e42a272bc1a903ce4d4a774c03322c14fce06f80e11d623cca9a3c38f268d433e59690cf160e2c42723c23107fe406aa12c1c9045e494a8c7c8a90ba2463a9c2c6ad270950861899258a31f22a439d8459231d499e39a871ea74f2c749d38b1ea8930db41b28f58a7ef3d349fb4efb8a2622b2a28c08322d53f0e05180a51cf1356e20f88b5110a0ef41e683c707a2356c7e194511df6512493388bb07225084a1284e309b6391c45593f30206041445888ad28b2171477492b720b64e5c71f835722ae06d40d88e7d1e663a2401a8e7f22c6395c91a8e28a7e70f341de8fc32892499c45d839106ae453aa12d42111760e44a1288bb116a22c49f9940128b23ba441393970f4650ac45d88b52822394c3289196a85722e416c9170a84b0d5c8a75459906a4cbaa10ce85116a4faca105267a89251447e18d5b1d0a107c45a8885077a0f341e383d307a2499ca2c942527d64fcaa12c77307a20f4c1e383cd077a107c45a88851ab63f0ca28944924ce51649f98e8509b6138426f8e47115650dc73d5459a8b22574a12944112ba50943d587a928b23a1445a88b328563a1427084df1c8e5022a15d42b1dc63754956895d28b2209c42992350f561ea48e88d89228a362479f944d1159451645c9171035e4e5c88691a11d3e38848a292711b464a1a956d2ad1cf5375641388531dc63624a0f8f3f115a513645a929f115e176487588aaa813471473d54259d0a22d49f588b1284a22b2a1ed3b5192d499e1e983cd251e22ba7fac1cf235d51266ad841f116a22141de83c707a222dca248ff51d0a5084933943d1cf5508674288b5115a5084a0453718b921fc4894543da1f64724771874f28960a649cb943c9feb51241e883c7077a107c45a88851ab65144360863d1fea43ec398944b283e4e5c959937110221dec45d8ee928994dc68cb9437115607449b85449883e22d426f8e8509c239ec26d88ab07a20f1c1e683bd110a356c72393eb1f8650dc3bd878511760d5ca268d8928aa22ba77dc41f116a221477d83cd07a651246ea94029df722d426888b70e763a149338f7d1df5512645688b5289251446ad83bd07a23a74882932e9d3b22d4a2494511ab60ef41e88e9d083e22d44428e8509a25124a048d8928a23f0c6ad83bd079a0f1c1e983d1231a50049f98ebf104e214c42d907f1166021c77d92b111553a7645d88b11dd2441474e88b9120a507aa2cc831265d514645a888528a1501e4829170a8a322d445484d12892462c29a88ac9df713447714ee5874a0d02958c5d9256151561d283489f87356c20f88b5110a0ef41e683c707a60f447e1881128aa3f0c6ad841f116a22141de83cd07a60f447728efb28a1515645484d11baa51546c49449231a22bc75f940711761db41d293a106920d048558da51b8a515e6ac8e7ca80f22a445a88b11dd222b49cb84951d3a501c45c9173120a22daa2acdd5214e45daa29c4e109be39eaa28d28f115d513e45c81b3283d51361e683d3251e22ba889d11111de444a947c131251d512e91a873122e14f8e45a84e128893bee40d8811116a3bec27084df1d893bee45b88b51df648d4398916f22e24acc9cb8ee911764f8c3fa88ac9df7190438f4ee9916204144568fb98b8a446a9f1c8bb23a24462772cfc31022356c45a8885082610641de83cd078e0f447728d891b1622d4457940109a2138c26d84e109be22ac7a6923911760e940818105258a0d24a0b88b1115a4f8c1a8902302a2357c2e288c722360b5c9cb9162a8034fcc3c2876d1176504445c81b528014fce4578d891b1622d41d28349068236946e28e7d115a4a7c75f93f32171499e458944511593b967728131115d3b961e683d32805) (ReplayFast.packedGroup 6 0xe48af510f917a469c47f910ea59f1644967550ba34646b4818950aab4b3bec88d55a38e6a220c2689386a1a32b8ca7495692102476cac190d0a47b477c8f6923cab431f8429a87ccab3f1004a7f559da6120e94705559b95c655a45588f0a9e2f3c5c78f55998eae543aacbd4f30f99565645e8833222954bea9786ad22d9564e3ef87730f995646a8788b6ab1f37446d58e7cab1b176c93e558b9b0a35948a2558985d642429c2d385116d561e305955cab0b22f435694a2ab0751ac5e851df99fa100c67f50cf962e433a939d27323be3a82ac0c3ed117a40c49318965222d55fe2cb817d116555f6a2d918aa75322cc5848b1527514e4645e824307fe4e427abcbe51eae2f9a9c8c8bd272246a2abdd43d194d55e6323864d1cf53ba616c8ee8aae70b64ab94e91917606d475b4f1b9e363a42abbc8bb036a55da8e7d1cf115955de1f69156aaeb06d489e5573806a0852ab8cf5b046209a2ab7c1b522a955b658e8179163d55ae73d9401232d4f161ff90ea9e2755a478993c4aad3284c9f38a14aa232bf45889510aacf4edc5ee556587da0c1c7e488ff234d558e31f86451cf5558673c80850525557e45d87df22594e4648f903e9e273c4c78393911481557645c87311c5150e692581cf2871556e29d91469e7b04c40998f3caab322ec73e81b31ed94f7620093dcaaaf0a9c03e91b2aaab3c7c5938b3aa7732f949dc8be6aaa74f9c91a82b91dc555461178e78aa9f369c73e554d8462531a96bd477192553266c18e7ca12f22ec17f9096a98f3d6c9b7829900fa39f2872d0e5298d3c868cc8d8122dd551645c84952a893c7ea758f1ea10b53ac8424ed1a9d647dc58b8ed1165647ec59f92011e42388c9db920517ba472c5f99213180e532496b4e91a9d63a42aa5d4eb1e4147e6a7591f8aa9353ac7685081a9d642028eed4eb23b94346a7590d0aa8f22ec1f682ff22ad551645c88352039550e263873b0e51550645d929320463e3aa9fd397221954f60e09182aa770b6445c55398efe20143ea5537a1ea0e441c4553585320a5c8e481d10d0d54ce058804122bd54c60e790c11b3e0d02a97c2350d6222e2a69d4d31ca238fc73f50bb8d7242eaa96c119069954ae28c8ea51dca22baa94c29d1af60a4aa93c3fb0806448aa92c45911593d8645e86ad1ec1548e45e88810d72447aa90c4c50b8e16fa9c1c7772919482e60a8c2f2416472c90991e91f524e0c7e291eb210e32dc653943d292a310c91990d918414c6659590cf21ba4c62a8fc7772169547645890652359546e45580471d51546645e887710ae445a964c8b71e96419c22b92c8aa2f0d841b18e7ca017402c3c7929122f15456568855d15a5544e5f2869f17cd54465948af123c14a261b192889c7b385c71e9130a6b30e549ac88b6aa1f1cc431b9010aa1b466c4959130aa1745e477dcefb11615426458848d2235541e2e185cd119141f64408df51be6138483e528986c24a229bfd37f0746367c1a5550591763adc1c895039b4a455a7eec77d1fb954067528fdea8832204a2054ff82323b92a7ed309100a535aa7dc519228d53e63258edaa9ef0ebca6b54f5917a530488f54f3a01622ec3f088aca9e3021c1738292a9df22cc42794ed8b2a4692a75cb4929762d1a8f8d1f115822b22a74cbfd17f608d435888b8a53b133494e52eda4724bb2a73c8bb0a22182ca72d11912ba4062a11c2cd2845538e16382d10592231aa70cdc11b8645b2a6fcdd11b9645b2a6ec731246a512c6e49198a9b722b42e293cea9b322dc1c881ab22c1535e1fe8f64a9ab447438a91089a733f0c69c54d3917646544a29134a9a3135426c8e7aa99f23242ca883b234553363ea893f0f953b2e45582e71d95532e81c83af039e24741a154c9983232dc6168ca718865254a1e52679d5a499a890c85f2241531e71b8e7ea98b4f9c7be871ca4f721f42ed84c524f5530e61f8c4121b230848ec54c1846a1ab445c54bf99664232782c6ad23e5477e0a681551eb547ce4189114a3ef47dc8f98b1d163e2c545848901160d3b3e45d883320313be639886ad0e5148464588833256d3c3e26a84d91d894ed69f3918aa8530ea4a145363915a3a048af8e7b21da4d8a86ac8ab1dae0b9c81d90d49d4f3a9c9da520f9d4e483a78fcf1f1e1d47c68f88adea76b4ed490852f9a76a32627decfbd1876314a842d08525f23be476791de9e1b3c3497c8f05179d52f67868bcaa76f3c345e44fbd9f7a4eda77acc571de952ee45685d511614c0e29a85c523154d4e6a09352a41b37f43c4902925fe48348cb4d4d9a9a4c0aa5cc8a901ba3f0c8b15425a20239e487a9424a93b1ab4a4e528784864a1a997d031265d50ee300943a9d473a8c45a5459a06251629d5c85d116610149d5530b8c6a4c2a9d0c13127414c4e31f9312a5a318fc96854b78722402c456853520b9493e92788b4a96b123491f54b3917a20c43b6881ea48707dc9214ec78602073492950bf87fa42fa69ccd391d8d3d766fe8f5ca4b707c4189925aa57f1aec95f53b98d32412c34f93b8a8371b04a0d54b1861208bc0d69068a51f0c54947517fa2fe22e29cdd39b115d52be24384a322193b0676088b29d371d6c74d52c9a59222da94fd29f116952b6282852f228d52ae2508487247d4976355925ca3cb47bc8f2522da45a22a2a54c8ab00f6)))) (q (q (q (ReplayFast.packedGroup 6 0x5747a256699156028cb34567ba59e15c2788ce3b1e753ace7598f10acf3474478f51898926129c8c456779e0e479ab3acbdd2ce72fccad556718eee140c28b955aaa275844ad695131e3a4e9c78d5229991a48a2b37cbbb211559b63b69440acd71d3ca87566981063f8ab33d25d28a559966178c42acc700f48115661a8a6595ab2fc1d120095976043947ca117422c8669610a68b057479a52a590c24a926efc0db01be03746ef555d8e6255748c3c92d230d3cd645981871e69480e2b985709e3332bc9448cb09e1b21749b254399a7e34eca1c4d399a7e350469c527b8b9649ea933cdf324cd47e68fc8f0caa93552478651fbaa9247ea7d4cfa91e313ace7d48eb2aa17542c9014f6faa16306aad5d50b183147c68f895aaaa972d04aa555a995ba56a27d0c8b122d63e847b79345117143e687c88b2aa6b41cc4565317a62e54d2970d2e11155431686288b4ac6b58d445a55ef900a57baafad5f5117148de3529236ab5f56bc45453c5a78a22ca774cee9116d5596ab288bc9e0b3c1445e520d9bf648326a6cd4b1a994bfe6fd8dfd25fd49ae948926aacb752ec0c05619ac3222d2a46c771291958ceb1988b4a44f029491353c38c764f0a9d0d3a1115d4c4e3599312acb31dc428c92849d8f08bc7634ee79df63b9aa61d4c32665563e6c3958ea2a7454c45d56578e624e1a827c8ab27a6413c463546f814e51bcb1956559106587ab29cf331da553e644194f8aca317a48db564f9106192c3e5551196663c7a89fd07f1af244fa78bcb271e2d58beb179510ac9b22ec3ef860b2031592e3a792da9fcf3f9c8f1564990f6591e39886410e4d43bea1e8c93194e328c65b8cb3210e43bab22c76b1175534631c8eb929a219649bc560991564f7c9f48ea91cfa020c01c8e78aac7558cb0a55ad97e256b2ab1c7df0a7614f4ab19608ac3313142ed9618ac873afc88e56419e6651f287cc3fb048622aca7881cd05ce021c9e2815b02ba43f487c93aeac7f22f47629630a5b350f496c563da5220bfcb184ddf81c2377ab1dc4df294d377e45d82ff24163db2b17d62f164d379e6f38ddf118d3f1671586e6ac3b4814616961ca1df3a547798fa921de3c647e28f22ac170bb4b0552679bf2499ab1cc72b0e9a1c9ab1bd03107da40728c6c29327d207447468f4b0d0558ceb19918cac6b171cb0c963392824422b18c8bd10fa5742a67d4cf11613b8677088aaac5f4374584562da22622aaaf4d5e9115558ae58e8b1f2b7b05e4ade5629830e4442b13d25702ba3bfa889c087030e444a9f2c8830c965852862c5db21893bbe8138eeea2a7454c48f9154a1132f945f39513211151aead6946b27c958965ec9610ac47588c053946eac474f9c75a55c1ab8222aab10d3e71d69582681b9608ac3f1cc4320871eac3b310c8e59495287a4f22b0dcb3f2a9558662e3918ca75b0fec73c8f2b2759585e56d95a8ac2b1f3c4af87caaac33b5cab053d584364f528f9c8bd0ee647cab09d43f1e05582e125960aa6a73cac9a98e78ac232fbcad64ee1830e3b828e1c4a32385583e39894531dc558368e482bf2021499e2659266a2b3086c8ac560b81060a4ab04c7d112821f52b03c11321d558167f38afcac07402c3e756019fce4782affd0ef1f8957f65f2822717cd3f067e08826aabf182caaf4f1f96763c7aa94c29d2a524f42afdc08721f157e60e49182abef375c46352e1815a020c88850558ed64154402894125c141564029054abeb182c4188e26abe7514ca7c508584925082a61cc171852530c8428c3ea91b1464a4655f180fa51f2921c041014a490aa68d4d11cf611a476155ef8efe21f4a09c5352825413e0c28ed2a09b41348275219a4321192834d0691cf157b641a9372abd73a1ca2952278066489aaf4c0872225579e44187c728ba1c7aaf2d4530e3d578e3a7864b202157862e288b0abbf1cc43208728abbb210441d88c8a96b12aca5a55db9e3a476aaecc5fd2859575e304879eabab21ec7b055d3a22622aaae8c8bd106a4452809cf3f2025573e45e82392ac941de458884320ed573658e957f163d572e45a887d0a6a462a97ac82925e9572630a9340ab8f090c167929aa82718e4a0955a5a2ae454c81895a4ab8b3afc89f4f2f84863cbaae1c8b5110614d48c555bfab7e22c2ae0d3d31d5156fe4218511223548de3009236a97f484ca1e94beab7b55fc73e55bba64a39f4adccc35055a30daadbc7df0c721f5aad1c6a32b45404e8008728a97f329c6498cb7194652fc91e543f986a30dc992943f202556d67458e7eab6711a434055a79f32569a8eed1dd23b556c661a82ab186d56be26784512321422634c8e7ea10b3f6460555698b26164497386971cfd41a67959068a3d747ac7e2520b87ce0fa446351dfa3be482a915d1df245553a6a74956915c64212768d4e923be3b429e4d1df27914e26571956927114b668ef92d8a3b753a48ed54eb95c655a4a759088a40753a49014e23a9d2388a840d56915c642028eed56915c647728ebd56915c6475a841d56921053c2eab48ae31e153c1eab48f069fcf2b8c7f351d395c655a48e94f0995c63c229c0cae327022bbc5824fa9a3be3ea27e2d1df1f8956b6a748c04ab572b8c57655a995c62baaa85d4e9180d568e32595a29dfb3bf4a854f55917a0f9c1fa91a6a09f413c7aa8f90ab4f) (ReplayFast.packedGroup 6 0x3f4e7e988b69ff71be47fd52c1916e1d0c96088b6a9cf210ca7350459162142c8988e3b2359371e28596809d5f1464a5650939c7a44d2b4dd2b32d3622f4849865503fe07ac45b86ad0e62404433992f0a1275a6c849929111623d8645e88811ec1539e45d87f529cd424eb4d88bd21263abc87f86ad11623b6645e88352d713abe29a969b117a22cc8498eaf1db2371c3bf9044a63b3afc98e4dc7875622ac17680471b8e5a6c84992b3039e5b0c455804707560bb40e782191b8e5a6c84992b323e622ec99c90f111560bb40238f332c46519ca8d807d2816539438696e6a1e322a42e590f0ad87440c45496c31156011c17691031152073c45e83ab10623f7478291170ef6100cb07945326fe22dca0595e729c95b0e45d93392d863cccb3496c124f2490ca728e7900fa429cb109466a1e344148c58ebf27ce43c276cd69b117a22cc2ed8ed90b8a22c2757d69b0d5a22f2878d3ef21e23b4a7eecfdd0efa549ca9552e191761fd4283877d1f09424eb4d887d11795286a5088bcacab0464a2a5537829e39f2a77c74129dd3fee37a8f3b08ae3feaa51d4a3117953be437882d2251372e8e49010a513043c7995307ac864442b4dc5352d3607ac45888b72dd2171498395e911065ad2983c88311621714b4d8db903d622dcb7488b30756195498392891156011c1769667060e4acc39892f1244a22ac17688b30b8a462c88e93e71d7e175c2ee96532ba63b346e58e9f1d4a4304a778f90accf22acb4b96c11d7e020cae9528989b6176c44185be9dc336848a75307916e1cc445885c5256622ec42185110fea539c9b59019260e4a44b4090ff11655a6e29a83ab2d3622ac02382ed1dc25b0c6e392891162523645582ed008e516c2e283ab2d6644749da88a91d7e574c04196c12ca55b0e9598db7035649e2770c8bb0a6a5a6c45582ed008e4a24490945b116217141d596b3231644749da88a91d7e3b84b6188b32a625234b33569b8a6a4a24a2d88b10b8a5ad2b67c7db0fad539673e8f25007e0862944c8b125664a2494883071176210c28887e120314a2694488b10b8a4acca7288b109b61714ae154e591560bb4a7296cf2d3622ac17680470a6a1714b4b8ebf2a6e020c88893e72b8554de09992b307565b04a9b8db724f15a6e95983ab07124d6448388b70e625ba4b4d95e911663d74b2a5279916e1cc4b735697ad2e49e2a72c3ab0a6a22c42e288bb29ca1f84421851121fe430488c88b30f724cd471e528991624acc9449291060e22ec42185110fc24062944c2e3048622c42e292b307564a2445885c509b6570a944c8ab008e4a24b6790930b8a570c09888ab008e14d4171893509a21c3488e88a91d7e571c9708eaea1274af41c4888326b20e3c483832d116e5ba4af49481014e22cc1648f5d212657b47aa91a707f2413a944c8ab05c622c445d94e50fc2210c288907721824adc88c8495251222a403e80db2ddd5b3e45580470756430499c83fb064a532cb678389027213449f396c311515bbe053947ca9cb22ec3f088430a225392b76c1871ed5520e26f9482add748f499e908c9e2346b48988e171e214cf664f8faf26795ba645484951f115b5e26d96d6a30f4d1c8a74f299e523cec8c356d78bb649e2af3c07d2ba5595684996552bce5b5ab60c1332d815b9e45b82190c6e1a4c97856e59b3e36a4a0b52f1a5e222dab71cea51d995b862e288b0adbf4b4ca2a56dd8b8a3a8ab6dc555213945ee45593d3118e0614a3d4eaf916e011c95983ab05d23abc6db96cd125645ea757c8b71cf219043f381331d5e54ca8bdc8b707565afc7d5894f22f55b6645981872d954cde5589336aa630feca9856d789c2137ca298ead294e465aaf4c8ab008e061caf456cdad9a22dab6ac5d722395b4e0879454ada3043c0a7939aad9f14d4441918a9ff73fec81a501591064052b66c2190c6e1a4c8be50158c964052849c8b712aa1abc7568ff7212556261fc9588ad9722cc1fe811920fd5b261fe952cad8f17148c552ad95f64ab478f5337a3ca4cdcad44eab8bb63aaab29c8ab20e2594ab62c7311fee5832b61c8ab1b8e594aa1cc3fb2871371e6e08dc704314b2e0878355259557a645582ed2bd143be61094c3246651dc77a90eeaa6f06aca9b96c1826239e292fc04524bd5afe02382e90d260862b5ec5c52d695aee3c2930aad73445c4b29114a95322ac06d94a8ad6f22ac05388ab030e021c17393e8ad6b462c499911cad67171cb58c4d123155abe593954aa407210c284920327055ab6a4288baad574a443e556199e0e3c4c5209619145559d69db9674ad5348647775635898a58d29f2ceb927c95a9e45e88812b095a965f9950aad47074433e569f917a0bfc1fd8f76a3af22c48eb969ead4343345de569fa1ba3c6ab01d6030f95525ea4b912aad3b07ecafc569b916e18dc336917cad332f4486695daa017363480555698d2a55a2b4bc93522395a560f995c6a3a32bec8e855458e865512791d4c328ed3ea67d48f22ad27190444187cead2301f47f1568f9e9a5102b46d031106a443a8dfc15d272e46fab45c1d10c4653c2714c1d10dd20a72713ce271c3238a27f2c4db1fc94a0e7a5928308ce3d42a40c0a729015a26a5e8bdcad0f05748df568589be40dab41c5092031581e45983ff02b6581ab40d2cf235959fe0ad8f44acfb)) (q (ReplayFast.packedGroup 6 0x51f401e8e9f1d523afc88e90c9109a215ca8388acade757c4a04562f821e505c6d48346a3a73c4c8f78ac92c2e2bf48e9962f11615bc60e683132b3d5bbe65b923da10e48f2b10c8bd11021ab488a5481859a520271ec7e10f9945fe9cb806f22fd4bf697e9236a9371a44a4d55f19156036caf8562991560204b144fdda5220c1c89255339cf248eca995667808239e2ac4c8ab14824db48414eb39102583ab4ccbbb2d3148f68f6923d23d6516c759564da5220bfcb26528b91721abc945535185a64d4293fc61d24fd54de1888ee4a6772b4456988af267654da85ccdab1b3e45027aac8b3021a43aa9f0d3e11179373e6cc8da1282d40f645e887b0d7240f2af3d4c10546507aafccf5b283d45ee8e4867c9b37366c6d39140ad9b4a4c80251a1916220cc8d054099156408c969803d030a039c769569b9dc61c9cb75c64728a548ae64f8c95194648ac65c96eaa8db1ccca365229993e32546518cb923da3acc8f5908d267a48a465a5363a6c607ac45881ff116e220c32a87312d361c7c2e294092d9a17f433992f0acd720d4b4750a78a86150489554e7a9ce22eab4dd3630d5e1aac94c8883116217148c596cd89b65b3426d88ab008e137c9f3929928a64c1c742969aad9b0bb445552bd87f6073cb059100adcf136cb73547b916e1fd4a4b569b81064402828c3fd1eed4d8e9b188b120a24a447b05051a6c622f4458888320a21ab476c5051a6c622f445885c520a2572a93cd023038a0d2aa0ad2992d79414682884d1115141469f393631162171482888832b0a136c20188ab2596401c1768f330a6a5232a98cec52825539631b9656a0534b7c81488050fad4256459811921294d8e441936311621714a7293e72b85539629a94e52a6222c42e294151156011c93c9051060e220cb4d83ab28f65394a9888b10b8a4af4a0a88ab008e220c3f396cd282a0bb445556cda60e523406396cd214d51ee45b8391217a0e2410d821d0442106420983b9223a5acca8291571d7e3ccc73e947b2cd64b4a9b1c8a90b96134429a918aad9b3a7c76a8731008e0eaca3082830432086cb6685fd28a64d8c7428f2aa9cb54c409981311e5554c645885c52a624f9cae15531aa6222dcb4d9051072242f4110821b07560c1c29a94e511621714a0a88ab008e49e4441917b2a6222dcb4d9051072242f4183853529ca22c42e2941524f25a5c75f95f9043a088410d83911156011c18383ab05e6085c8c196c12bce5414905814b1b9e45328bdc3890832104c88e96b31d7e45ec7aa90b91e66460c10b948ca2f70874455804707ce482c8bd93d32cd63c94ac4814b2cce454ab35cd751b5a426285cc8ab2486011c1d58f551d6e579c85c8e789b9f367c6cc9152abcf22ac7998e7d00ee51eaa98c8b10b8a4af4441953127ce4f8caf355319162171495e94151156011c93c905111065a6c1d595311b9e54c445885c5282a4144183969b206657e26e7c535260e52346e780df01c2031cb3590a7038608646e68225053a0fe49054dcf9156011c18383ab260e523406f80e1018e3d5479994e3038608646e68dcf053a455c1fa83f9268d429e45580470756594ab35c6a32cd53d56ac491511b42599e6cc8148abf322ac02395f92ccd54c6a0a82ed1155540ea819178abcf462c2978ead2bcd538e351966aab1336a46cf8148ad3b3d34a7d52bda82a22ac02388830a6a0ba405388b10b8a523495e94151156414429a82e91162171418380472d365a74b3352bda60e031c1219051060e107c1d58389072222dc1c792bd1156037c05382e9008e5a6ca4080b720d25624a7195312bde3d52990d3211eb14dfe285967aa82b136c45885c52b85523645580472c863b4a93cc53524f1579e3988ee2a4f34144441969b075622c42e292791d465ad48c596b3115622a402395e72dc652341d588831162171493c96b51156011c75195e72dc6107c8c584df27c640dca0a548d916e0e4485e93830436514c743948ca82b137c9428ead282a514aaf3d2791162220cb5988a90b8a462c26f93e32d6a104c20c9051060e5a6c09995e7250254c2af3d27906da220c45885c52d6a5acc4549051060e5a6caf388b7217a086c09881331e5657e4a4655e791621714421851120a20c1c1d5860b0fea1e7c70b95e6a4f322c42889051060e220c1d587e124f222c428883ab20a20c1c3f085c5225e210c9bf90a71162220c86193e309be40dc1d59051060e1f8445885110b8a385c42192b7208a39fc3048fdd0f3d429e1c48391116e182c39884530c8245f48538e171caa38f4249967b2bd222ca853c79f206e123483b527991524e2c45b839124de0e22af3d2b71fbb49c47ee537f9162171426d95c2ad63172cb58526f89a249baa0ac7311fee505433b8726adc73afcb714f059b7a5b02834c0a522bd50e63fa88b6a0a314d482855319156011c1d582ed218254c4a1c906927e659a2828d051117622c42e2888320ee12349f190369fbb22c442192b71c2e4dec860505191761f8445d88b11086144472890510b8a4adc71e56e78bb616faac6c4db2b195a76120969ca9cb0e3410f90bca8cf4e847e150f1831a4242a21c6d50da2510ab66c04705da5b32a77c5cd29dd47ce2469076ad8717142889130a8574a6470b54098caa07aca0490109c3322dc3058831292e386422992392855) (ReplayFast.packedGroup 6 0x4fcc8b491631b5e48d416a93bb1d6240443a79608a4df18f493f548f82ae4532b96c8bb115239e47cc95c529725cb48a74d99a8464662ae2cf9900720db41b59068accf51c445488ad07a622d4b33880f1a7240acae296ff1ab636627f8c8b3010e450a815d397211e446aae2c3d328e222a4b338d39101e0b6445683d1077a22d420c892128b622c42e2905b2afe165c6ad88b31e7205e40bf81752b8a54249f6826920563a1c8c192991b863fc48c5502b91520b647e18e792056562ca4753ed915206a40d78fc31cfa3ccc9f6502b9e7222a416c8fc31cf2523c01980e11e6640ac0d782149b33496c73c9243115d599e1de974f1d225d0ca2d94271161571645482d9233206a4ae24ff1a83a39f2a38c8ad28b622d429a96b0ae9f22d4ba788a9115a22c42e284d12b855d3e45688b511621714ba784d12b855d3e45683d3077a0f44ba794711fe2599c6cc88b124de50e473e8f331ab63f0c77390410306104cb8f88af1cf25b040208f9922d236b4b2d5439a8720a8ca0f55c5ad0e45c48cc8e791b9239f47cc94b8accf516c20f83bd07a222b4ba194711fe2599cae28d871af2360c6bf9171280e22dc91a88af1dc64f9ca3e86412775571645688b511621714ae280732dfd571645484d12b8537068e493c6a8bf22d426891070916517a767c8a900e622d4ba183d1077a4f1c1539170a8734acc0d781b328723b3aad3d71f1cf2569c7ad8e7d1b82507a937c3a5115d599e45a88b10b8a136cae14ff1915a22d445885c51156136cae14d99915a22d445885c5078e0f4ca2d8d991b463fc41e389211b32369445688b107a6516c6d188b5115e51546a58d5b1b4217149f1974f2e860ef4a0c94411d5e20ccb33836d06ca373ab33d1572566599c45788b52d8249bcb8f88a8accf5cc4b9b8e832ccd3fc645584db253e3fc4ae25667acce3e52816c8bb036a5412ba8cf332e7d5cce83e9732a8e35d3c20f945b28e222a4ba8902d286a22d4ba1841f28b6503445586471bfa22b436b86db2d363dfc8cb86692e424bc492188aea7af4e5ca1ad435116140b645a908f1159391645a9743083e516ca0688ab0c8e37f4722861b2e4151c6b9788b4aea322b4a2d9751253e5d0c45a841f28e2462c2e288b0a8e316bc77186d70daa446aba8c8ad078e0f4c45a84db09be514c4559299228e3a9445885c5293a3a8c2bf8ebf1166021c83f54fba28e3a94a7d952b115e3714a2a574f915a22d4a2d8e872e9e4a7c26f9299223a1714458574f9d7e5d3c7439743078e0f4c45a841f28b65d44a38945b1242107c45a83bd2e865d3c456902d27ae516c45a83d3078e5d0cba797511d7e3a1c26d94530b6222ac8a388271d4a15fc459808720fd4f5e9c28ee3246a1cc445b83912e5e22a49eb80350dae5d4cab85471917651c427084db09be16c445592ed104e3a942bf907f010e22caa38c8b5115a3b8c39586d728e2510c72f88271cd6398ca83911aaea75c9c4585571916e5414a1780732ae15d4641a88b0a05b06b48169746ae9f5d3cba881ad117620cc4585751915e3a1cba188ad07a20ef41e988b5083e516cba88e87115a0f441de83c707a622d426893e709b6137ca2988a911564a648a3941f1d4a5d4c8a38ea511565d0c1e883c707a622d420f892128b64f1cba691c90e9e351c6d1971729f65062ba9d199272e423c751919f0ae643aaba8d29f1dc648d48cc9397211e462c94c910d2e933a7c9cb8ebf233e15d4b65574f915a22d4ba785c511615d3e45788ad2e8e3a1cba183d1077a0f1c1e988b5083e516cba788272e92136c26f945311564a648a38ea31d4a15fc8755749916a3fe48c585332e9242b48cc574f915a5d1c45a88a909a25d248cc92351dc55d3645582d9116e48d49e38f9b23920a8cb8c8f332a565d2e13a947cae934e5c88d5747a56606b40d49019287350e445d5745835a45e2ba1c8af116a22b436086c32532204c40d83c707a6516c45893e30b8a5af47be8ea311561414a56905b1d4a15cc87555e78d5a22e40d995e6ae7f22ac7e1973eae83516c75193b51d7e3aa2b9fce7900823aa2b9ec365282d5c861e883c7116a5cccb90943728a55cee08c818702e15ce6813867cae6f138426f9730ae6b14447675733ae3a0f441de83c707a6107ca2d971f2e4239e414c8d5b239201cc3908ebd246a45c2b98cf4d1cf63df48e24dc19b8246bab97c6ad22055cb616a92d2ae5701ec83f52e580ee4b92b94c8332472209ab8ec07d01065c72b48c8ab01b65a42b93c5c520f134e60418d38ae4b020c8b55723916a138426f923909b622ac35683d1078e3a146ad94531b0e1804a1b572187a65c7c153971cae3f020c69c502f9e4240bab8ecd5b1cf14fe641993f8ae3735340b9817b118d4fe635c93f8ae3322ac4598087030e3d549f4571787a20f1c4909085039a0dd41a0834b1b3e54a29c2c65503e24e12b8ac6371df1414682888bcae2755fc6a6571192c61f32b87c8b70c6e4b226bbcd851aee0a62a03c8b9280e45cab86cafb27522c5c98c570b9a96351403e8f5b05315c263a7864b0c4619f2b83d3090752593ab82c14f115d5c0ea5d918aae0308bc0e691aeadff0a9c03e80db23555bf645a85db09b64a7c45656fb892a1d0c37356f9836a09a2b7bc401053d4f7676b93dcaabf557c45d56f59d4a22acaf88f331cfa))) (q (q (ReplayFast.packedGroup 6 0x453aaf2d44b286e5792ba4c18525a5369eb3388b728e23becba188ad07a20ef41e388b5083e2484a2d93971f1201bc03988b12e4e356c28293e30c6e369cba491c921f65314a298e87115e5d147d391871b515d2645783a512420ef4a388efb115a22d4b3388b7083e4e5c7c4806f11625c9cba2945b2e8653ec45d850500e6356c1e883c72e920dac8bc92b30366095c0d6943727ae514ca05574992420ef4a388efb115a22d4b3388b7083e4e5c7c4806f11625c9cba283c707a25d0c2828da728b653ec0398d5b211e0f4cba488bb116a572c9f394532e323a1cad393392dca5cdc80694409b53356c1e883bd078e0f4c490917922a20dac1b296e52b4d3e9e45797490c360dac97f91789b4f096c759943b286d4f5e7e18e790082594aba4c6371dba538c9f394531d0e186c73c92ff1de245e48a8941f06ca5b949e85667a8e23bec45683bd1d2214444585471915a22d429a88b5115a4eac455945b2d7a22c29d5c8af28b622b49d59471115201cc6ad974307a6599c45a908f11624f8c9f38fc31ff24a7c7438e7b2e9254fab33c3a52cce22dc20f863712420ef4ba7947111524eac03788b5116222b49cb97272e8a423c8cf945b2e8653ec81588bb00e6356c1e3841308324f5c6d38fa7077a5d3c45a947111524eac45888ad272e5c9c0378d47117601cc6ad8da9008239e40d690249b53599c45b974328b6107c8e490fb0c6e24841de974f28e222a49d5806f116a22c445693972e4e5d1481588bb211e0f4420c8da920e2514c0c2943903a21874b175439a32e4bfca47900d22f2374c6f193469f4f5b948a8914f201a095c0d6935907163d247bc8e7927a601046d48fa6a7af516c490841f078e0ef41e888ad2e8651c445493ab116a423c45893d728725d3c03793972e4e5d148cf9667116e53ec0398d5b1e6639f4744803d1b523e9c8e490fb28a63a1c73c95c522f2461e9598257286d3e9e7698fcf281622cca298fa7259d4eaeb3388b728e222a4ba188ad07a20f1c1e988b5083e2484a2d88af2dc24eac45d88b129f6461c9f3974106d60d9431b904f293a1cc4a718d392c1a5c2cb8c8d5b10b64ce476394c72b8a39e2827d667116e107c31b88b5077a22b4ba7947111525b849d588bb2e820e2c1b2836d230e4f9ca2d974329f622bc1e8841308322484827945b083e0ef41e888ad2e865d041b288b1116a51c445494392cce22dc31b935906da461c26f93e729f60f4cb7093ab117622bc0d6832522e24acc45a84df2e8622b41e3892128b63afc46f911d1b524a64b9b965f25fd45c68b8803d008235e494c945322623a148a38e791d4a4b94b829416a2e30d941b693e7077a22bcba183d108261064a2d96531eb24eec9399170a09f4544a0f91991bc60b549dd904f007a49cc7ad8d9f282d5c16b828e7c9af35d0c6bc92fe9b5322d429791472dc63a8a722d0ed22c55d06b3388b707a20ef4ba0944b246a22d4456974f28e222a4b7093ab117624848bc81ad0366453c8c393e7115e5d0c1e3841308323914b3388b707a20ef4ba091870e0e1cc491a88b507a622b4ba7947111525b849d588bb124245e40d681b3229e4f9c457852f228e3a8c7528ebf1b523a1401e80411cf24b948114da9a73636a46b18ecf1cf93916a2992ff03a235e430d8e45074a0d3c1aa91b1026636b4750544d9b523ccaba0c8b507a60ef4456974f28e222a4b7093ab117624848bc81ad2566453c20f918709be516cba19667116e53ec45783d1078e104c20c86371f36583480892f12e1619a4b8f8d5b232e39e494c80412e82037ca265187a8b622b445a96e10a6a462ab90d74328b6107c87d91c9115a53ec1e883bd2896253445688af28b6502cba183d1078e0f4c2098419083e3b74b8597212e3e49cc6ad804127365cfc6cf8f32ae7b42b48cc4d9d8e623b8a6d3cdab1b4e3674b9e914eae8b22ec1b697452d8137966f288bb01ba0384ac79186a91f4acca1d941ea75751c445493ab2dfe22c4abf883320b54eae45a88ad275614bc29990332cce22dc3fa88af28e222a4ba183d1077a0f1c1e9841f08261064490945b1ab6523c6ad88b5115a4eac29785332066599c45b87f5115e51c4454974307a20ef41e383d3083e104c20c892128b622c44198d392e8e53eca148187281622cc26f94532cda4d9c2ff926f283550a6a138833115e50a49f394531d5217fca0d80dd0f3e07443d18dc0a85350a46d98fe0a91f22c44198d391fe25d1cb36948f28163f84939944b1dc5523e26f945326ce17fca0d926f8f3e07441ab9004a9f722d426d90fb09e64a7a6e0d51720095d1e2978533008239e4743974728a6583c8569198a85343ec4a888af0e3e512ca1492731eb135e674380411c894eaea3888a92cce22dc45687f5225e43b4ba188b528b65ad475193b51d7e4eac06d91632dfe35e46e090f2a7573a8c75f841f116a516c8c584df276a5ad4b3388b7115a1fd48978453115e51c4454974307a20f1c1e98413083224846ad93ab1d7e22b43fa912f08a622a4876913129f622bc31e941b03a249bc6d5927f200953ee75f84df115e514c9768ea529f63a94457858121d553ee459965929f654aca2a833d1b5639f401e948ea75722c441994271a724eac7f8857f2cda52b497693671d0e0e949b793392ea149bea0d81d10c7a3a1c454926f200a) (ReplayFast.packedGroup 6 0x51f48a18dd32d1e5154b338e78a10b356c73c8f39210a3a1ca2981ab2a5622eca8090eaa50b54ac8c15667acce54ae74381ab1b6e514c45d952b0efa4a12a2ac3a502620454a2a94171bc637746d888c6accf39e479c9084a91f22b41e883bd116a2484a4788b72cce20446e684e109a2137c454923905b2468445d902d283a3d6cb7c4dcda91e22dcb338811115a0f441de88b51b9a490c16c94071ab64684b9994071ab6523c45b8dcd2486517c741925b1cf1517ea038d5b291e22dc6e682d92cce0f441de83c7083e2484a2d945f227a22b4a2d93e3116144f691c88bb205a06d41c8913d233255649c2803529715cce13481a91cf23a0cb9951a1a72e423c8158efb20f23a42a03d4071b9a01cca4788b724860a9cb99c2d92cce0f441de88b5083e5be413488bb035248e43269732a80f3734039948f116e0b6492188ad28b64a7ca05974307a20ef41e9841f1d06501c77186d7221a3a7c15396f904d222ec0d48e79251e5b2c77d85752341501e1e883bd054e501a6e6d45f115144f645b8391285e44f46b0876d1b9a5b4aa2fc8ad116a172cae1548fae8622b420f945b291e3a0ca2f90d7291e0f4cb8f50d79152441c86b545fa91e0f4c45a84d12e3e22a2991cf4d24724c8c802548fa91e22c420f88b51ab6516c456974328be5c2c2e28da71df65d3c408905b2afe5bfa6d3c3d3251d523eba188ad077a22d420f892128b6523c9cb908f1b4e3e2440894fb205641e44588efb0a0a3a44b6292531b3a543ca2994d51d0e457aa2fc8b511523e24a2f88b0ae174e5c0398f88a91f5d0c45683d1078e22d420f892128b65b149298d9d0e62543c3a78713291e0e94b8584d11152137c26d93e709c2204440b8f4d247222ec9b793392da63ccc744941d007a51f47698fcf1d3e3afc8648e33233a38bc97994531c56389472486e6a4a75d0c45a841f28b6494c1d29743083e516c45a8637281e248420c8413078e0ef41e888ad2d8a51c49d594fb102240acb9e97451176569c9eb874f1f3641f476e93c71ffa53749f391991e9a36e473c8d512972458c06d96d2a7af205cb8593d705aa554ca1184e109be3d3480393392da65bcc799803d28aa42fca3e96531d4a4c729ebd199254236e473c93d71d023544a0594b909be3d34b6955a7883e18dca2d89210832104c45a83c7077a0f4445697432d8a51c49d594fb102240acb9e97451176569c31b874f20fa3ff476255a78a6a5d0c45683d1077a0f1c1e988b51242516cb8595a723324a840d693d71d7e5b84751525391521904a0755a7aaa6508c27084df1e9a4ce476395a6ae8b22ec1b683812d8223f4ba29253035a45cc8cc91572e964a449f8574b9b4a3cccaa9974aae7b22d4456902b0efa1deca29940b2e7a430c458573d874a43ec3a7973d1eb2505c01e810f298d51c645694710a2222c2b9ecee324e6512aa38d4711df65b14ba188ad07a20ef41e388b5083e2484a2d88bb2e7a3a44ba28e2d29f636a47168efb2e8a22ec45a9397211e3e2403988b127c653548af8e87035a514c73d941f22a245e4a9f8dd106ca3a7cb7294332ba536a66d488bb1b3222d26d4ce79008218dc3a7940f2e1622a4b708fc329aa36a475481b31e66429c1b2914f1b3e4e6ca268ed2a14f22d4b7094d527ad457eba288bb1cf23f0c0208ed3016a457c1b5837522f206cc9eb54d59c5a22d475f940b29aa1c1c38994531c92429aa38cefb2d8a5d0c45683d1077a0f1c45a841f08261064490945b21f6138426893e709b6137c454947111765cf47489745102238b47a694531fee3a1c7249011074a39e402096ed1be222cc96a8ebf2e5a4e5c8478ea3116241cc2a0854320ca449ab96c8bb28965374b9696d31b0a35eca3e56d39cfa408cb695471915a144445856c5ae8622b445a841f23925b14a8788b928e21e2cb625471a8e2141cb9e56c5916a107cba1945b239243ec26888a909be136c9f388ad07a20ef41e3841308322484a298ff72d8a3a1cb068e792d82490c0208dc310221dec3c28e4911760e94b7688b31be24b5475f80c91bde04dc08795c11ba64b4c9a155c1917222d4a25944f272e423c039902b223a39f42a085431d123e6489390e50d42452a6f7d45505c24b4a6e1c41f116a5d0ca2d91c921f6137cb62948f11714b5626888a909b64f9c7ac90711d52038498a8f3301b64b546e1944e9be337c46f781852b81523ea3888ad2e7a1444458573da8e222b4b9e850511615cf6ba1841f28b622d4b3388b70c6e503c4548921077a51c477d97451176369c1e883c71b3239e4b9e948f054e516c20f88b5077a0f44ba19667116e369c45d8d991cf22484a388efb2e8a579431b940f11523b747d39452abcb5d0c20f945b116a599c45b8637281e22a40529743083e516c45a9667116e18dca0788a928e23bec1e883bd078e248469e95e522f245446d483652b8a5b94759943b1eb650daa47d48f286d5cf674088b5077a369cba1841f28b6599c45b8637281e22a41e894532c1e5794b9e4d998c6e503c4548e87035a514cb078d98abcb599c45b841f0c6e369cba183d1077a0f1c45a945b2566579445d81b32566010469e9743083e516c45a9667116e18dca0788a91b4e51c477d88ad077a0f1c209841912420a84939972125664bfc8e281d1200a5d247f05721a8a63b8ca0597212892)) (q (ReplayFast.packedGroup 6 0x41fc2cb8315238e3bec8d685c511594906920941aab5f22040f988b7040e08140ff88af057a0b04162865524763a0c042916b272e56bc455947d2c52061c6be90271aae51649e58ec91172407c45888bb106a45fca90965709c21c5cab093f70dd21bac95795851fba4592ab0d56121aa0a640e88e8d0e0a4b92b2bc8af1156061c77c965721865cac86a903b0e0a04348c681712612553aa2cc08522d64e5c7c488aca2cb408c85f52e59e961a12a90c40307fe5612ad7c0851d0622043ab84db1df222e49e588a911621cecaa185c70d824994ad78e7b2a42176c84a55219162220429d9520aabb557445c4fc1a14a3f02b45d2752d154d5681193551f02071c0888f32a993401cb9d9339299140767be95429b2b36fc6aa8d949b8b22ac0438ecaaa0b1dccaca5707ae0e4242b37d66f116d35861c88d60adeb5bd445c4fdf916a17148c551838b8a22c2b63c8b50a6a5b1a942d6c71169553e8558d592a9d5b7eb5c88bcae474a4481091149d6f22d4991d2992d8d3e7e13d827d228135d66bf8d752281361e6c38d7b228142169599198a27320cc89151cfa39e44e2ad2c8bb272e01cc81195a4adeb06a48cc51cd916220cc8e6850929c315cc82d522d81b648b2a6fd4df29c20d1a6ebc8b9059a01bc8cc529d8c8a3ae494e5635ac6a22d2a28cd871af605c2afbd2b322d9386601a915aad1f1dfcb474d59a156356476655f589b61d5c75e4ddb900a5174b274f99a0464012b88d7110f9d58263f088aca37707348dd55298ee65682a84c8b511025b1ab5dc8bd11021ae4a5089612725449641991249bc720c4b105211916214442e292109de301bcb43572f91025cba83cd39720f15c762be905aaaeb22dc1c89574a62314d498856699fb2310a8f9d1f311615a3e43d88050c965332ac3cd431a7a3cac1ff8292a6af1fe49ab4d5ba06220cc88751059d7e4412970cc9f25f2329c91555999156038417090f2ae8722b445a97431156136c45885c52b9541de45783a502323dac85f8e53215636aca2b5279a4f239f2ba1d743115d523e3009452a3a7474c78f5743ae8622b41e883c707a622d420f841308322484a2d948f11725cbc4549077116e3674a8786372b32538c9f384df23925c64af892e11ab6561c26f84e12d1e20d44585587874a071cac393392da63ccc01e947d2cd25c74b6083831de1356ea2d8921083e106420983d3078e0f444569743291e22e483b92e1116a22dc6ce93e729c65664b9788a92a1e4724af88d5b2e32137c27082932e3a378cb5d950928a5378e02091af1dca40140878dd11bc64fcca9496091f32061409b8ddb2295561e45c88b70e6222ec41887f52b0e57d470c4ddb9bb657da970c8b5116e36749f394e32b325cbc454950f239257c4b8c874d09be138431b87311d0e514c94c92e128a2073414980872a123b9480290072da6502408793f3007a375c76996f5026e42147cf5451839a46ba842d0ed229554267a68eaf116141dea4788b928b622b483b83bd2a12523c45c945b083e22d483b90852e5e22a492183d1078e5c74b95864b1d795cae8e4874f053141de83b908528b6107c45a948f117224841e883c70826106427093e709b6137cb959451264641dc9cb945b083e22d4a4788b912425cbc9f388a928a2036c84c84df09b6138484292432e860f441e383d30826106403e95f11d6e46ac8e482e11d0a5c8c6d7969b11761b3cb9881152dbd4c8e8d7885d272e5cbc45480db213201f4af891ab05c236bc991949d11615146b95841f20ee516ca4788b9124222b41e883c707a6356c45a93e7272e5cbc454924328a24e5c9218eb6a8a3514473c8f3925093ade9f39451039a39e2b95c41f116a41dc9cb908528b6523c45c8921115a5cbc454924307a20ef41e383d311665a1cb958e791d0e514c75b88b5115a5cbca298e8523063f7c75290eaa30722a445996871e72490c73c8efb030e22d426d93e711760e440d59157230654146e28f33213252ec45891ad2e2639f401e8ea89d6f374c7ef8ea521d55cae4598187078e0f4c6ad81132e5541dea2d948f117222b41de9077115a22d4ba988b5291e22e445683bd1d6e516c20f88b5291e22e4456972f1152490c1e883d3203a22c42e2883522363bec9478e791f864b9275bceb71df650d645885c528694076959945b083e22d4a4788b9124222b4b9788a924864214ba183d1077a0f1c1e984130832356c73c8e83203a4594b9788a928b222c28b2c8b10b8a4f8c88d85052e61407645a88b92e5e22a445d81b12da600d49218e7925660e4480e94591161407601e88a901ba3f0c45d901d246a52e48b28d6929765b6488d96fd1df651f47ea914f05c25d22842d45b083e22d4a4788b9124222b4b9788a924865d0c1de83c7210a4e5c6c08d5b1b9242149cb945b291e22e445683bd20ed372673c8e8311625c9c2e28f3727c620d445d8e371df6141475b92b31b924614b9887050e0250c4b6950779d0e22d445895090b8a514c2829434a10b22b484288b511621714ae555099d0e22d445885c527c620d47fc8e7b091a542483b8efb1ba722ec0d58eb6a287484c8775085a91e22e484288351161421620f83d307a25d0ca4788b9124222b445a93e728a2516cb9788a924860f1c2098419210a22d426f84db27ce1384454924301b64b946c38d7b2132) (ReplayFast.packedGroup 6 0x36fc7b2887b1ef622b2a78c8af117a0ffc45a88b129e2220c26d930311593e9644193091f4a22b2afdd5fb11554b6645d8c8f25b153c64418f651156365cb2e8087030e53c4888829f0e9e409c6c2928d1f165c2434886ed25d604646e890232b1e39f445d8f9f1d1a558c7b884df295d534643d88af1eca533445653af9d3e4ebab7bc8ab1b2e597404396f6a7bb21ec35c86c30e223df49ee88ab29a256ca7b2d309100a10047b2519390f63a1c4579193116222bcad794bb262a570c45655af90f63a1c6a095af10f63a1c6a080872dee3d3c1e194fd2b0e466470586b90a7659827a7cf6111723d3c88a91230d72101ca7855af9156136c3ab9715117245b48cc8f4f1eb60f0cad7877f0ee65bdc45d88ed06aa5b328c9d65d09b61d5c45891930b8e550c3618eb92315464e8c988ad0a6a5c0ab2ed65d115556be43d91150d863ae4ac987cb11764c244029338adef1dfc3b988bb08025bdcb668d852045589e99488af057a0adc16182c1058a195445888b51106589cad78d931156021c0c3911128fa409c9e188af2c4e22d445886551ad63bfc6be8535115935f66be88b511065acc45488ad2a525a3c9f18fdf1176137c9aa8ec52b394f0e9e188b50a6a22b29e1d3c3116a220cb5988a91d0605746c887890f163b14a298ec32e06459a9e1ce791d0a056c6c8878928a63f7c4565167a1da459a6c8c8ad116a3d8445c88830b8a4c448c588b70e364f6c88a4d93916222d426d88831b2614d44564d939fbe22b2ad7c2c105864ca445782bd056e0b146cb95af116a136c44188b1115e19549cb8d6b1cf23bfc7428d931b22495c9e1877f0f1243fc2008ef90eae356498493f52c66462c29e8eb91efa4afc91f8e9f09e25a8c14953c3916a220c77c8d592612533445655af916a136c45894bb2b8622b2b13d62711794ca645a8207040a0b0c1609329115e0464ad75329917a0c4492b54bba976171c99455af9162220445782c52b5e365c26d93c327ea49929e1c8af2b5e22041628d9709b622c486183791ab13be675f929f1159365e45581871b8956be45682072b5e22c4955888103e622dc0ff88af056e0b0432a8e9927c617146cb875709b6493c77c929f1ff2177c7be93c31fca22a439697232a423a347f996b9105642947c888010d0e4a0c30e94aa9fe749b47f94d97ab5e22c42e292ab110207cc45b88af057a0adc16082c51156021ca3e8d9724763a0c6b5901d2dd222ac15e82c5115e021ca3e865503e656bc458888127c63a348c78d97247635ac74192ab116e0adc16182c105fa22049f18ff324823d34aca80df1e9a3d847da88b9010e22042e293fb2d723e8c93a968b2b023d3c8a092ff1b46379494c9706a31f2204454918f09a2441ab74d3990d5a5744b7492911f0d52aea558e7aae47220445893e30b8a136c7fc8f7d253e177c45790c327f63a6445d901d1066144474196b920b65c8cacf904d1ed6074481390f6aa4322e499393751cfa5604935907ea03b4f8c45d88330fea144491c911526ce1c6c7fc524191021b0438d92991fbd365e0f995af057a0b1445788ab010e51f444088b127c64aac15b82c10caa3a146cb8f7d2482142c288918f11763e1c7f995ef116d4906ad7888111624f8c7428f7d1b2e0af416288af1156021ca3e85c527f64aac0f988b7248256bc44088b127c63a147be8d97057a0b1445788ab010e51f495581f3116e4074a908ed92dd2401c7f98f32a03b56bc44088b127c63a147be8d8d1b2e364c16282bd115e17149fd88ab010e444481392ab03e622dc0ff82b70582195445c901d1d1a352c6a7910d24ee560420396d2a21b3fccb5c882b1066443445b939723324accb9884872c5144368cf8179221a3884959900d1b4a45e2710cf7d116e5cc4b9b953f1c4258a2886c88127c63df47da919925665cc4b9b910d253e160c7108e411f3e16a49119180a48322ec92088332e4e39ec88b96b920b6122c203971d2b3e22a480194269f0f3ccc83f8ed92d7240c49ba507f8802401aa13c1c71e6536961b396e4a447488c2d656299e964a3438492f09fe7353c6a584012da5463e45b88a91f121cec26884590922122c8c78e7b09f63fcaad7c88103e622dc45782b705820b1432a95af1d0a044c09896291b4a19540ff81f3116e56bca13907f1159369645d830b238e22c477d8103115a17149fd8da52786371480e4da5915e220445885c5115236941d28f86a03b4e646d293971f114f0e4408757278640729fdc18727f536969cc9375206240aa7c3cd5927fe4fee9fd9264a0ff22c43a786b91d0a22bc92094530262044c440883327f21714932840124da0e947b5959f1ab242ac813828f269a4a3483f8e8b26b63d2aa13d5af1d0a22bc0ff81f3116e4904a29865505820af41039629117204c40898881058622c441988ad2422171428887f52056499482d9427116e1c2c7be84531f0d509ea1392910eda471cacf8dd508020e940e38da51ab239f47ad807f1aee05f48d554278b8a20cc288905b115e3a149209453110249943fa92110262044c32a94270fea14442e28833115e04c469f8e8511020dcc19090f521565654a69855d1efa113c8995427a84e565493a971d1c8e4f148218e0329a622acabf8f4b08ce1d5c7a89076ac53220435687311fca22ac04381871162044c440952102e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cb61f68f46ac930e449ae513b9abe44ea870d03107da495a72ec3ed04620ffc1f256db917208b49504fbb9e9a3eeaa4cd49911613d7e7af96da9cb740c498d505f9106192cafa52259d7e061c8de88aa9f8b1fd488c53d3916217148f953f3a7e60d6c1af93d29fdf22d429a8fee9c7f22e41f69374a28743448a155098d821b0c45a92992a113996459811327894f6645c903110664f649df4e5582220d22a4bc8b1116a220445688b50a6a5af2a89cbd92c22544c5f35415a82a22d29dec65503e64ef2b77cca7242a5bbaa59c6ad29655bb6457813300825bb2961d45b116a136c94f555f814e4f9c38e55179cfa401c0e388bb069620c43b995172abd3d1e1fd8f469cd322bc0e68f649ccf3ab4b074fcd87f63f32960c8b70c8222dc39888330d5a22dc9608e671cd2182c28887730f3e4b0ca4b92f11caa399471f8e7f09263f12732c60b106614443b9879f0d5a39949cb88a9244a417c72d8e5d21c2592282fd05f2659489641992250c1614443b9879f1caa1ab473284931cfe1edc73088c910661dcc288860b0f3e39549878e7e9cd31dcc43a88271cd2498445a4e67916a171429a887d276948969128e672381399673086e70ae2399472e8f52a49705e48d64d5388a651eaacac8bd0eda56528c4d2cf1e76462473f4fc18f025762a9cc6412a71493e25386fb0de53f9605b80b5277d4ac645a85350bb65b72a9cc53511065c42af0c8b52bc25ad2adacd5d2b6a4cea862c8b5110643128e8c8b115e24742ab5ce7b0c3655aa6f4d03724c13e963b98fa49bc322c441a8495234536be6d78de11bd2231aa2bc74f0d46591a769ced327be515aa64c3fb04624dba765c8ab01063b2a7d2c83324ad56de81b95b6a94340c41f694a0a7971ffc40392e6aa6b0bf41d293391156401cb698f33294b00f4754516ba4ee071c9af524da062204c8d357358fea5cd26e8c8b70e62525a6dac239083e356a9a7c2fd269d394645d85110fc23942994c8bd07da0bfc8285645a9e65c443eb83912c894446888906ca39f473c99452a38efe20143e551cf8a7a22d2994d329115a54244584ec3916e19f43448ec30446473ab9ad73511753eee42c911eaa275844a89869917c9365e984867ca653138445a4eb59d7e3ad2835c8bd0ee641aa8d4c8ad253244ba83ccea52789474e43e8ec526214a763c48ec508d24a72b8ac7572e295a7620e82e52121406eba1901a9e2b47c45588f149dd722a48768eea9ddb22a48768eec9ff73fec456553190fa54c2794cf29117137d66fa969caa675b04a994f0b9e16474a822d04511595a06b4088b09e1b1ae4786546fa7ce51ba94ecdf32539423e8479078addb5bb4457527f8ede49faa4dd49b116d5af6b5e88b4ad635ac445a54e58d465392755ceab11555aceb5988b4acfb59f445e567facfe22f2aa2d5451171576635295d89f9722f47e591a8a4af22f4891895b22293bc611f8ef0adff01ccb7f54ef8ff653ba82ad45b27695ad6b5a88b4a96b1aa4a5a53919a92351499d51119a9e352c99d564dac9a42fab13c8b50caa589c1619111272222ec82a88b703ea0b040f7925726524a4444195a11159444688888b510f622b429a96bd116155be8188835214222e448e956ea22322d416282bd115e22ac0c380872222409cb2e8d9720aa22dc0f481ef03ea589c99482c10caa3eec45d84012546360c6da8dd126525a3c4564dd18232408c6e8929120fe3e048028e7d261204ec1d681d102ee368c0bc88b10cfa4934b958e791bb245aca529397214254d26e8c8af1156021c45d965d2546360c6cb9023023221eca5b8dd10a6a22b26e8d59d1ba23e0473e929305fe368c0bc88b122d63d849cb88b9036a4f2c8aa88a92062171c8d14fbb90f654a44564dd1838e0d0c6e8829ea0ab4ca432a905510f622d47dd8655115e4ca4b138fa511560b146cb82bd2cba415445a94c911593eee45d952911594a8e45580872e75532643d80872d1e14d49888f7b25224c2420094c8a0ab589c99482c30582195445e83ff235222d49488883262222b27d2d62726520b0c32a8fa520aa22d432a93291f4a21ec3bf92a309b63eec40295390f964ac43f1853d1efa3f94396924f116141569c888bb20aa22d27ddc75910063eea951c7fd2545493e9278fc09f4b3e9445a853f26523e9432a82c10586589c6a9887b115a22d4b5e88b09aa710048d49391252222ec3ef8d530f9a220c45a4d538a7e22d27d2c4012c4e4ca415e82c305820b1432a88b511063e946a9924b116a220c32a92510e621ab47f25251915e4ca445a84db1106046420082b70caa22e445695290a6a4c443f388bb24a24a449bc90ab1ab24ce49a6970b2731492e45e91a9272240fc9259291117640c4741808522d61f7c9cb87cd0a7614f475c9231010a1d5c8b593cb04b222a4aa191b2a46322e43559230aa875004aa14dbb9b7636fc1a04fa5a65222d426d8883115e04647d28ecd1d7e4a7c4565627a6520af416296271aaa354c0fa88b7115e57ec45a84db110604647d28ecd1d7e4a7c4565627a6520af416082c50caa589c0fd8dbb03de36fc45b94f12652589c6dd8dbf03f607bc45b8db9057a0adc16082c50caa3614a6888af1eca350c7438d410efe1e2cb7b840102320d0445a919327ba3ae49cb92bf275e48fa6c2d62703de22dc99488af1b76) (ReplayFast.packedGroup 6 0x2f445ec946aa5c7323c90391cb25c64b629a5c73b09a2434aae5c5c52b95464e455818723255436a8688aca85b1924a1652aba5564d2a6c9c6570cb6404297fc8bb116e22e40da8239205d3dce32a8f732bb34c4445b519b916222b42e2850b235a38ec8cd4f979d063d343118e7b1f2e576497f8dd6a7b722e416c93db23324acc0da9402ae6f3cfc7a09010acd759ac26d88aaaa4b1a2c74753a3a746511aa27d44f117159aeb35887d0c961dfc40294cd115959aeb3584d111514d6645b93592a4a3eaaa27c2a3289d50160208eccacd759ac45b95ef11594d1e0c2818d268d449e45b912721ce4acca02566b916222b445792432cd622e426f84e11e9a136c44082d904625d0cb9b8d9327ce3abca2993eb1d0e5104b949031265e4f6c45d92a11d2201bc12b8307072239e4a818d8d2bf23ccc1f2803d04e209e47f1566bae6e22c441a966b1c3e21f49b9566bae6e22c4270966aae6f5cdc45754d1859a5342b9bd2bb11665cdc6fe8d9309c2137c7a688b1293a0f5c1e183d509a222a426d888127ce20143258eb90fae41e49ac88b9010e4ebcb0488bb035a507ca818f5b1e664fa283cd737116613444549255248622dcaf788aca7d300f47eb4dfd82ba056c1eb83c307aa134445484e109be3d3426d8dfd1d0e1b049f49254ae6f5a3c4564d939b2613444544d939b26514cb9b90791c8e136c9f396eb24fe3d5445b527f90b622cc40c896524fe4c2a7aac85910b6100c7aa881910b622cc45597192b2239944575591ae8622acb138f2b2b2222bab8cc85b10b2100cb8c88ae9eab22e41189719115d5cde7238d9309b622ac40c881523920b9ca2997372d363d5411883c1117250ec3678efb286a22b27aac4db11560b9c6c982ed102a2064b7591c92d36514c30e90791162216c459880f12ca214c424840327ce3d5442d8e65115d3d567aa8ef12e4a22e49cb95c90e6622bc7f88eff1162416483988ac9dff1a1c4008eff1e7d3d5626d88ab05ce205440c8d932dd64eeca298e8720f2391c42d88b308064f9c73c88af030e3d54b9f92432b224c5445b8e3f27853bfe2e0859d23454f0e93f88baa0f3216c459815d02b60f5c1e183d51c8e364c26d881912ca514c7439255115e4fa6a298e871156021c9f381872e7e57ec9219599262a037c17382ef116e5bac30e959124fe4bfc45c95f9283e22eca8182a5268d391eb4788aca6174c2c45d8e471171364e9f384db115622b429d84d11b264fa41eb88b112ca216ca569079115d4fa640c880f115e192c42c885b116657a44558187010e25944298849080622c428294ad0b8a416c75287a50f4e4504925859d2d6e4fa48e490110d0e1ccc79f869720b1364e6fc885b102a203c42988b10a0a171488d92b720b644749348e41093e487c8db5591915657ec92191c92b2146d635691b4ad9b22bc0ab9300acc314d443e96bca60322bc0c39300ae2b136c4409714abf322e411895f8a4534be464f8ca725c2516c9145587a1da44ba730ce6111793d1e1218f46a213447449a91089c974d641c8917ca4a3170492852378ede48dc725930aa61f4c3c33e55d5917a3b14aea4e27995e32c43dc83612b6a22b2a35d46b2c21391eba18e469c7338e47135463a8c6530445e54fd8f124172b7ad3d3206d3c7681f974306220f92ad6d6112b5a560c78e553baa765bd27a7c8af008e0ebc9fe54f7839653daa5dc8b50a6a51d282bc76b20ad526e3a1949aab5f07cc20f8388ab3f074430e959e9f1322a42488f88a8eb22d42689474acd71ab4b354de7917a3d844b296a69bb3081476353b982220d541a24e9d916a5424a5693eaa0433bc48104df3915a37dc6f987f508a646a2977ca5714aa4bbc74e93b8ac4722ac17396232be145b68cc916d1bb2379aad9cc350dfe30da7bbc8bd0d4e528a730c3111cc15bbea1e96eea123062c84852f5909a4bd2aead5d51179589eb1395c6a07f40fc4908f76a32722ac8c997392ba5598e455835306aa3ccc1738ea927be598a7a1d2551e85558e97394f1254941d642d877f1eba41d27cfd1c90eae574aa4fc3a5293e07341a64e0b9d72382a8ffc535115947f68fe91ff2b062f72aa6c3fb2a9948fe578970ca75f22e40d38d4ea3cf3c4c8f352bf882a106c46353dd91065aca8c9c04705d2574a8e8c0db00fa03627dfc2391f7d4ff6457811927f9353e6a78d492bf222e2956cb0915e22ccc9565511aa2249548e856f79d5a543a6a1cb332c3544b689688baa9a3589c94d4d85916e07dc77454f18bba4b9a6dfc4df09c25bacab5534d9ab24d3485551599a9e35248ac50ef91564fcca3e56699842303460a8c2f2cd2483c9998ef5287a48548774d619ac222da797c8af116a4f9c05582fd2de23cbc45888ad0b8a572aaa1c277283d3cbe45e841f24aa3cbab19c8b50bb658ca918cb15165538f681b8e3ca7332f448669624a6fb22f4118937cae171ffc7ce52518bae16faadad5152b693d4e16c88b9246a1ab439151599eb606bc8ac4fcd9f9a22f28e0c8bd07f63f2a760c4031d4a058c76056158232409c89b8f6b2c294c3e70986869cc322f41fe8fcaa74f181c73f5597a5220da4acb5137a04e4c24766512da25a24ec89b50d38e42256438f4fa59f4a22f2951c64b254555b6ab690d3274d4e2e45692990fea14449c555398fce54e2a07cf7d281d)) (q (ReplayFast.packedGroup 6 0x22a26eecddd245222d26eec8b31bba22d2914c8b124521f040f983831f9a440c45488ad0b8a3cc27e6c6ad28c63f32798c3830f7e07cc7b0837f24520fec79887c10f8657d445587c50f7a22bc3ff880703ee462c88e93e709c2556c77d928f1e5a3cac79c86ad288e020c2bb8fa0aab7175c82d85950ae63cfcaad91291d5a4004b4d52298f821efc3e2837f070622c47b083fb24521aaca31924d2a2217144565511a3164474a2994e1115948a645892290b8a22b2914c7c10f7a22c491487bf0f861f040f981f703e207ac40387ff0f8a22c4b1c911d0bae5774874918b09c257d4520937326323d84a4f8ddd2462350c5e895112d122ccc83c94bd21ba4b9c86591ad115a1414b598ceb1f3a4e8ab59d1ad1df61f143e0911d1d7e07cc8c584df09c24f9c0f587c32bea22ac45896b311524db451588050f7e3d841fd8af1166637745838a41193e2b044578bd118960dfc48885112072141428588bb191e426c6058e7b21123ebca9a8e232ce657c48cb92b323163bf49f386cf1b9657c28cbd207239236fc8cb91cb2c8e2ac4610861324262ef48f08c2d2b6a42045e28f1b188653a496c94951e455386458850529c252b2914c73329153c8e79192289bbb07c40fb87bf1bba49547b088b09bbb201420087bf0f8207cc457837f2caa4c243e195f511560e1c08c94171bba061c9a683832122021c7b291b52e7651448818d831afe22a44588f6121321efc7b0808708021f0445787c32abe5cac9f382432c3e22dc6b982492d820c442008119279a440c45588a9010e061c7e192431c3e056c8bb81711df6165c8d685c511594266af890992b3209fc6d78f1ca0733bec28888bb07da3a42b18d03327f9529645580dd2949576632a81e92bb14c1645a9305045a22e412182472c62090c45e887d045a22e412392910efe40e420194a3116158c6b1888b0a60b0ebc0e7822d1172090c45e8245048204549828ed721fa3c9475f813929225afc91388ad1152172c7c156bf90fa22dcb5f8639259a22a4882853511593c961228115260a011c08c88b3039e0ebc1768219021e090c45e887d045a22e41208f251fc622dcb5f86392b5222a496688ad2a664e3478792489fc70bb40238247048622f40e78119021e0914120811521fa0ebc982821911663c9445b8fe311663a9443e93ef00fa176c06c8f692b16036c14a88a9254e3b0494e4fe39fc608b445c951b1dbe35941439517252208b445c8243048e58c445855a9a4f622b2792d0fd008e3c9445693ef2cc222c2966c8b721da4b32789cf132b522b048f351df981622e464f91de9e3f2bc445895551e3e43745849600a4e3411495b8e7f24e2575ab04d5ef11694c665588f06aadb2ac48f0559b9cfa053ca8652f78fea4bdaaa4cebf1eb1387e45992552db155ae4579273282d354e6a988b6ac170fec0e7960a9f73469c45890310a223ee2b61d6c311594ea6a4f93a8a1230bbc8484ebd883e516c75e4edf808e3b7aab4d569259d3956305873122f93d667ac88aea80b50149398f59a1563d64087803d1eb550164579701235e39e419f94049f231d3c35d871ca7a322dc22c873b21cd45468e482e721f5453e8a7890722a155deabb950327a139de58896ae9ce304647c0512588060ff489252fda5fa39ea7f7c8831fdd3c1e78395a9158259da8fec8bb115a536ca018453206d58d69b991ef148258d45155079a3c6527c8fb923120f159a6b3488b8ab572fd4ad54f6f97ea3dbaa85cbf52a15476e5f98f6ea10342048ed54bda97a47f29c0d4bd17bd4ede9db91fcaa972ca4aa54f1f96523c7a78acf15270147c68f88afea93f47c458051e3a3e24e029c4d38923c547869c491e0a3cb4e2457e4f139e2647928f7cf1323dd3c1e78391e4ac2b585445756198fea5862955c913255535066a0949ea0eb21ec83a5697826a5a5a739ce731ce239dc45b8f910c6e4bc27a1cf4311793eee7dd88bca17322cc85c8e54ac930bf4b2456ddadba22d2abcd5792ad555beab788baa85b1e04a16535987224d6297ad2f51179526ea4d88b6a7bb4f7445a54d1845a53426f1cde3117944e689c88bca7b320d49ec53d5a7aa22da996c23126593d4e1678f52a45b48b44545371907e4dc2b9ad735117552cea5988bca24b449445e5505aa0a22f27f1cfe31179572eae588b4acc3598445a503f917a0ffc0ae824b207d4cde81f88bca2b3070c8ac4fc18c7e3f027f7cfef14564cdc45685c50a6a5ad299bcb331e2647bc8f893371c3e5524b0d959b2ad9586628892710c16210c3cf53878c6e4e1a7f7c4d11fde22b2b4ac41f2d29566e56088ab14824db4acd52a196663c544598b0725425864aa4933726314ebe9d788acaa0b21f4a82540f90fa1904a0753afa75e22d2889c2e722254ebeb308f1514823c1c99b8e1f275e3c545208f07266e2c04578970ca75f47e4599961a9a9b361c6a65079ac365522a4ec7e729394c6698c961aa93b21ec32087cc9bfb3d8c3c49452a6e73c1c8f7556d96022bf4867551590fa1dcc85a53918232532a918c8b3160e437491855cdab9a4e44a8a956cab1b220cac64df59bf214bc2828df49c3f4e0458091f69fc721f43bf93e0a6332c0458a9318ac6b176cb1a52a1960e22cc9c091f523ee43745798afea65f3fa43e55441a94e1f5a757c3fb2a695a66b4c88b6a5b3) (ReplayFast.packedGroup 6 0x3774b2496f729c25a5a78fc8b9299249828d3c3fb04624df48d390312431498645588830a6a4424ae18ebf0bae4f9c26f8ea92b6e3ccc3ff96fa9a8722ac29a8df726723ccc7548ebf221152e6441864b115a14d4b5494db1c124d1c26f96c6a6e31ce49b8563389b658ca6b5ce791ad652e291fd49f247e350aa01d6f52805374645b86410fbe3744704860b0e6245f444186750ce249843bb877528a63c7a930c8b70c821f7c6e88e090c161cc444192611fa551b644185c90fba51b2890c87922415aa645685c50a221f8429a8e172d51383e2ba8570ad535aa48974e119c22383c9ce531791025af2b54ce092d523baab0cd2812c3157f658396011582420aa57d401295d3d5e31b88830a6a3e449a355adac2256b47ab95fd2b6a475a7c8c4df1f21585e8f7961715822b2295ac76b25693a3e7a58e8ea0cf4cd4adf935b0dae419a849d45321853f2e94887731f953bb6441945329c9486645685c50a224adc728548183fe52027e9cfd322563bbc90c8eeca6ff3804703937e9e7b0bfc79e95af874a0e44ad74e51917622b429a87e10a2239448495113a22622aa78fcead2bbd52bea578e7a9fcf3f9c78f4fa590fa3e929a5c88326954c7e4558187263d552e55891e4a7534dcc9d488ad15624794aa5513b9ace44ea7c6c6750cf63e3279dd1c90eae4c7ab36cf7d106659b2810d24320414fe644093f89c6f4374b574de19156029c9ac56fb9d1a053c2b0554591663904ade85a8aab71344aad4fe9900a3fa43eb555b9102556a842c5350fce21f43e7512da25a40c4842549ba7ce462a9a3c7df206e1f329a5c6412695392e0f9906ea4f3359c6af915aad9f14d4b6752cba59649e28b9c6750cf645caa92c57923593e365f38f8c9e1b20cc7864ed198963b42955c1b507da3c82b0ac64b110614d4b0a55cd91720b640379374aaab5554ae68f1eaa6f40c477d914eab572f14ad5514585fe5a348d14d6191760c1c45b83911ac150b6352942c9ac307cc97f5575917222dc0da916f2aea35847909144a72310049c84f8d97a258927c9c4d1231557b643e86ad2bd94d461fd82ff234d56ae9c095aaaa972c2458888b32d5e552cae68af12c01483645684d10b8e570a714c7ff0fb61f3ab41c8bb10861abc75690372d0545ce5f38bd12ce93b2e45e83fb0622469a8c8c5db227d439e45e876d227145be45c81b507da45ba88bc8bd2272445c3619238a6eb22e40da83ed233141be32a88050f955ab642196ad2d193b962ee85d72bb935c61aa82ff02220ff41a24df7a7ce570a9acc8ab00f6036c7ea53e99162165c8d64d47a46a0b343934d499a92351c4558f33014e4fa2aadc6b92ab54346948836929e64172888d1e11e362ef445b95db222243428ffc39126ae47fc3e656ef8d5a209a925cda32495573e20f95cea3bf327c8ed91df185a3f649038c4323965254b774f75acd65b7a7a3d1172dbe100ca9a5709900a5c22acfc2ff200d3ede1f6910e9f8b3f1445d501b84620c1c80d8fb6abeb3bc4b038e78ab8f571c45b8635062222bcafa903107da22e42fe93130c26567c45988ad116222dc3f393351e9239fc967850b235a171445a55f5abea22bcae397431e8e3dd49ac8df71ada35c477288b09eeb57d4ae38f7520de22b418888af074a4ce412188b9059a4dd499382cd21ce5d0c7a38e87116246446b888b50b8a59847c18ebf1d95439e87388b0a0df22a495988b7115a1f9c8374f75abea571c7ba9743115e22dc31a8e8722e622b445c82a907f6090c7149661116138a645582e71c521b04906517391720aa4121941f22e645bc9cb93511f253dd645c8311115e0e9499c83fb048622dc7438f75054e0a941508f5b1f1a375c16688b1233254dc74385ff0bf24aac4565537915a439c91d8115116a3e04a9b908f06ae0744a9292aa9dcb0c441fd9007074a4ce445491832cc222b26fbc8b70e6222dc74396c10bfa0c441d283fb0c6a5d0c6fb8dfb26260744772811524760e244568e4b0cd654c445a5359916e17f41fd82430c6a0c44ba18e870e864d649a3949b116e1d0c3568d6d02ba22d445888b30b8e20d4aa284952df643a46f08e370552419c8328f3b0f7a4c5a9a3d6c126ba4c4c91d81d1022a3b928c1c8ab05ce59028c8c8b1040e22d42e288af074a0c44b609190a557090c45c82cd23324e5c4578dd72d8222c474497431e8e0e941fd831121ce4aac91d88b3022a363445a92cf269a45e48c191a31d7e4d1c86d880f233a412445550e784865d0c94d966111553e36ae388b70c6a22a445b88ad1f1a1cec45b88ad0fce22a422c90e7116a22c429a8e351f123d2a8c8c8af07f639e47c181151d7e4d327bac243116e507c8b988a9272e22b422c8f8d1eea22d27c9c8a9116e0c4445684590fce439c3488f931f1a464472793e71cba50444594f8d8ba222c27c9c8b7115211647c98f8c9e5b22bc45996ed1c3d479e8f396011e362f44aed92ef21a1492e1aa924b0a22453aae3c8ad116a07ccba188b12cc2572c45584d12b8e22a297fc8b7117622e41f682cb25fd34ee69d9255238d397645582e71cba57ec92a555b8e764e1aafac8b52cd622c4ae588ac9e630b649ec4fcd982a305caed8c0d0e622ef2aa8c2332aa154b61d2952ca45304d4457550bad4a560ca8555abace656acac1d58317b14f7e26893e727be))) (q (q (ReplayFast.packedGroup 6 0x545445d96631d52038406f8835263658f480390051e6609d40879339258a4c247bd88b7257e3d8cae892f52a321e248094e5b917208b41668e5b117222ec29a902710fa192c93581b5116e1f9c98893792522350a935c8ab0c96409c29a90551d523ccc08788b91176037ca52887d22da4c246a1914d24d6565c6d091549cb322b429a85c5279a415445488ab204e21f432595291176396445c8ddf263e4f8cae18f8309be3afc8e98ec51d52529445b91150f9a498c8ff80db204606d416c93d91fca455c0378d95202d4c7e455864b115a14d4813887d263e472438e8ffd09c23b14ace93fd23f14c7e81388ad279a14d42e29055263e47e27bcd35726f145b645c88bb201e1f3c99c935707420eb4ad2916ca02714d4325945326f238a492887e520254afe45d83bd257e453c6d18f78a3f329049b988a914564c64a4f88ab26da2ac48f290cf23c647dc45990dd160e2c44b5791f9115a1714b6d9027279a396445c8ddf19d2303443e864b2a5222ec7d78c8f189614d482a8cbf184242cc57884e109be47848e98ec51e2e2ef4b2794bd178a19d471193811f1a2f9c8ef4ddf90fa22ac3259529117614d482a83fb20d64c241d083ad26f25b6c84293571d5222dc0da8dde9cb321f43259529117614d42e288351cb24c6c835959d0f161e24a2995c2a5af4cf499992d69cb722e40d9936f1cb6353a6ffcdff1c024222702ce051c0e42229e6d3cd10fa22a481388ab2226029c17388b32d221dfc9f095ed048622e49b488ad0a6a41bab48c8a9279a22ac053902705ce5a4488988b310fa5cd445d88ad0b8a14d498380832db652947d88d5510fa20d4b1e931b200e39f499c95cb2612192c70694cd09be3b126aac8b9045a0b349b4864b22d635546ca8e7d1a864c2484293b1116e3b84aa04fb19156029c813911311661714b6d94a51176598c29a82e710fa4c1c04196911f621714b6d94a50a6a409c43e9691117620d4b1e931b200e39f408793390c9644dc7149379299a1f943c587891fc2514c97a951924a2404a7d8c8b9045a0b349b4864b22d639f40879137210a3ec480788b729e63e3c770c103272945ae45c822d22d55b6e75f8f82a2d70a8c8b596daa79b21f49e68ee12d1e22b2770cee110fa22b42e290331e7652743c5878928a6462a79dd02711525cd477088ad1e7622e47ec8c0d20661714455864b145647bcb00949f26da29046258c2110fa32fc45d8bbd1fde2bc4b868afb1ed6383426f8ec51582567495387cb2b1219ec33a8bd117ce48047118ab1271241ac67492e322e638dc9d44f6b8b8a40cc43e918aa0d70bfcacf8d429e77171445d90330c9621f441a8e592c7a4c6cacf8d432b3a1e2c3c4945323153b8643e93cd10fa22b429a92a3115a14d4770949d0f161e24a2995ca9dc3409c454973511763b844568e5911723f64606864b19d228ac8f79601293e30845de8fef15e25c34625887d197e2cccae593e32c36137c9db8ec51c4653348b992e2a16721f429a8e29204e1c7485986790eaa3cec7d888b30fca494484f4e598c9617146fb853510fa20d4b1096a71ec658f498d8789200e514c6a1940b0e3a1c7c9bc8e591e7622cc92890e29dc321f4b9a88bb1152409c45685c50a6a3b8429a887d25463f82770c8b904620fb4a2792a3117637dc29a88ab10fa192c17f8d43261256741d083ad26f242143c5878929e622dca2981b52816377c7544fe18b8a22ec6fb8535115621f4813864b07f658f4acf8d432b3a0e841d693790f161e24a79945328163aa4a5280e101b6037c79990231fc2482c7705735a9725cd48358f6b245222b42e28e11117a1ab444086c3262e4f8c7774f6ba97222f4a8a88acae6b52e4a824f858fea4bdc7c2835705fa5952afbd08f2bee5cd29a7d327269d4f96b3996a12b5541aea5c88bd2a0a1b0c360902720d604649f28f6b1d724892777ceef08de3bdc90892692ea54f9645e95050d821b0c9f28eb9244a44da835d06b116652e445e85db2a0a1b043618eb9237941ae45994b920d53e967d288bcac87590c754506b917a220445685110b8a541483596a90a6a1b043618df325da15fc7c15131917a216c8734de3917a1dcc6f156199102542487d53d39086171428893d3256e5862b00cab11e25395672a88b6ac0b22cc86e8b072c0a2c4478b8af12c01428e1e1908f233159b6b2c966c9f5b5a648ec4e09a7ce570a78fc6410a6a220cae184df268d52e645685352972220caf054b9a9723c7c45688ab010e405470496f11e5952e645685352972220caf04f1f9166382645488ad0a6a536c8768e090b8a220cac6864b2d523c7ca378fad214640dc9a39131115a5634b54853529b6382445490ed11061714a3790a31156192c9a396951ba144c67868311234e22e27d6c8a9115a171478f946f0fc214d42888e1729b63824ac68eef08de3eb4b5488ab0c9643b4898902707f6090cac996951ba222e4a649260ab27220c29a95a12b264d1c9488fb909be5c0a851c4df21525c0eb8190a29e3f22b4ac696a91106192c29a94db1c1252e41888f1f1e1a515c7c888b9206e469a78fc8ad2b1a1f8429a85c50a22385ca6d8e091dde11bc7d696a9115644c445490271e3e22b4ac694b92d52220c6e895b71bf237ec357960eab6f182c42188ad110614d4a6d8e090b8a40dcadb91fd0cf2) (ReplayFast.packedGroup 6 0x3e4e7c992a30802046443e88ab030e22b429a95151176368c11682e72aae37149f395ca9b8b371432594fd115a46cc29a887d2d6146ce7c988ad2a2a22ec6d188ab05ce4a8c043822d23660a842009557030e22a4a688d4922265adc9cf90230082037c98d810f11760fec1e6841b082a4ce4962864b1d424c2495f9085116d4c6e06f864b29a2545445d81b5059608b443e931b25224a4c7b08dd72b961c6c931531baa2a22ec29a85c510fa4ce4984931b22d953f681188b70fce49249bc929106913de645d93391ef2455a6d1c8ad2a2a22ec29a85c511564a8c20081191b4621f46fb864b29fa22b429a887d2d62575432588ad0b8a545445d8df70a6a4a8c6d1887d11524ebc984813b201e4ee29d7ca4126e62b0498c949f1f2622b455888ab11524db451591e5219e4a8c0c385c52a2a22ec6fb94a5275e59dc3258c4b1fb2100408c8da318424f34b15922d25220bfc6748f61181a2bc49c496af2c3a2cccaaa54fd916e1f9c92494fd26f24a443c59453279a4ce494a8f7d281e45444548f332cb948b645482d91156061c0439599294a100408c92c506924ce49dc90231eb6010491694a92dfe01cc177922f1b5d575645695d5115a54549518f930c9614d4868959d0f161e24a2995caa1a322a416c88ab030e021c2e288bb1bee566429a8401023221f4766804121a248bcab7929105fe24749498f61068601bc99f556f85de22a416c92c506824d34137922d2dfe01cc6d750d19156061c08c90ab117610049e680872cba52a4799934d1b36373c94890d105fe55bc9da9122abab21f429a96b09b5f36bcb7c522f8466554413f9293245d3e4e4568f9311721ab4aea4f938a6a21f42e28f92a76b16147c155d5915a14d443e96bd115222ac9518087115a545445d88b92c7a41fc29a85c510fa57549da918326724c24ae5964f0f161e24a29564f8a6a593aaeac8ab115a545445d88b92c7a22a42e288352546368c43e8e691bee192c9dc80412b96137c27095d51d8a4182734c64b2c715756325808709be1384aea8ec51c3e3a1c7348e0aa77322ac0c394a520fe021c20093591f3e39f49dc933903a2365a951c8ad254622b4459958d1d3e22b475c853510fa51d275cc8b31d7222b4b9785c511565b6c29a887d115254a4982905d28de598cae5887d0c964f8c26f91d32a8e22daa94c8ad10fa22ac3259529191e3ae402388b30b8a5b6c17688a92ba601f46fb94a52046312c520937314564c64a4f923126da4eccb978c0d1f5e3f6464f90dd160e32fc6108b332b964a849f1961b09be2b048e988b7177a552c86f9159276e2ac4b3c8af12676388c5e295ab210253ac90295ad2cd13a7ea8a88baae5f1714b6d972f1156011c17695d300fa3a7c1d795cb27ce529481190c12c415cbe454887d29754ece45685c51d7222cc45c883527665cbc93d95caa7674ecc459958d115222ac02385c52db60bb4ae9807d1d3e22e41d795cb27ce529481190c12c414ecea8a88baa4f721f429a927b1156011c82e88bb260a0b8c0e783af27664f9caec96ef2a4e523410c935f2996043cac55621906a21f49f196211daa3b12b97d72f1171430617f90c09d7321f475c877f100a22b432594cc9d7322b443e94bb1d71587645d8faf191e2f4465f94bd2d124f94711961c9d7322cc75c958d11593ae64568eb9116e21f429a87e724923fb43c594532b9551ae5e38bd928d53ae645488ab1d72029c45993c9117208b49ed951511594f6e45d88ad0b8a5b6cb3195478b8a3e0cae588b9117606d443e93e30e36137c76294b724c6551c9ed9155223e4e5c77d8577233d3e7601e8f9ca79322a44558eb9014e0b9caf893c92a2a22b29e4c8bb115a1714b6d94a52637572c29a883510fa192c35693e309be4c6cb1e8ec5200e56747ced3391cf94b8e71192e29d7322a475c82d91fb228ac8f78a412632527c9188b332c36312c9d788ab26da327c5e888b321ba21f465f8c211f3a22ec6478faf2792192c459887d106a1ab4b1c8e5911594f266068af115f659e4a5e968927ca388c61692051886472ca4a9213287a4f246538ce9196e08c4a649087264e3a5499d8fa92bfa57fc78d8ef3178e4b6496b4e59ab964f8c26f8ec520c34184b774f9daa2a22b275cc64b116621f445c88350d5a58e475c96ef20c222b2b6ac5c12da9418643e85c50a6a41847148f830bae3e7275cc78b0f12514cae588aca98f08b417394c6ac4b58948ef4da39b4621f445685352d794f360e3835306854a8e29a887d2545368e6d193cd10fa1b043618eb92545368e6d188ad279a1c6ca84505d8fc21dcc82e4da3a79a5304455902710fa1ab436086c30c9622e475c920d115222b42e29529117637dc6d193cd0d8622b443e90dd1cb24f8c7624da39166061c043840102324d64a52938f26de408cb158e7d1cb2368c9488f8f1ef23e0272cca4126e64f3436086c3241a22a45159319293e22ac9b688ad1562479486790270b8a192c43e9529117639646748faf191e1ab445c8fd9181a312c65f8c211c164b745de93af0cf619d45788bd117ce4e2490096af1c4645ccb0e4e598d821b0c75c864b07f6206cace906aa79b22b429a93cd10fa4a8a9e6d20d115a14d42e288ab11524f3482a8e592db6545445d96631cb622ac2e290271152444c45996db0a6a415443e82e7260e)) (q (ReplayFast.packedGroup 6 0x5a1c97d92989ccf1cc41838efb0a0a471c7568e671d0e17f473c91bf2c6d5896ae696c0a207044c69d81711c0f3bec9f4526789a2499c7039102a3c7176c9614fe98c6e570c26f8fe89c73327ca5f5683978a51dc9cc9332a723092ca319390a51722dc45d928b1172182c42187310fbe40dcb418e38a1e30bbc878537190e64dc2a45c74129153eb678d8fac9c7b51e4a5f50c591761fd4297853326cd3c2e5608f0a9fd314d43f38fe89f2722b445484d10b8e570a7b7c575233d381e3558eb69e5b22cc0438f2c9dbf3b7c455570d915a5c347038f6f1f2622ccaf4888309b65b1a7b7c8ad1ede22a27c9c8ad2e1a3e4c45e83fb075e14d42e28883218a570c9f188ab09be011c325906b1c7a22ea7b7c88309a25b1a703c8ad0b8a381a919cc212466476c6165583984248249028c2d1fb2302cad551dba3b6560c7b7570d915a5c3445b9539115a14d42e291e32c4a516c268918aac4b5c3445b88ad1f26478ca2d96250a6a2eec2e296b517a2433459988bd28b62b0478a8a2b23de5804a4f91f723f64804454924925221f9c31c853526f242fc1ff81191ca633ac65f8c2111562904ac48187010e462c9b6954b27ce433ca52959f2c36312cab384df09c25a949a388bb191e3ebc81191df27be4d64b0891c9204e2f649468bc50d162bc4ada8fe6a3c7478c45685c5110614d4268918aa3c722b48f188830a6a1714b5a51e3945647bc8f188a92c4a046464f88ad2e1a22dc3f38639219a2eec29a85c516663e4c45e83ff17a233ac65f8c21115629040c3936d11064c6492493792316527c9488e53217e4f9c26f84e1294a4d1caa5962b1176323c9be8faf2672598c60595bb1da15c3645685350b8a58947c9970d23e2516c7bc8805216a14d42e296b4a16b42d440288bd28b622e429a88ab030e192c82b96450f9622ec94883ed036a540cafc9055294942d645490b5099a1324325932e9ef33de48f8945b115a14d42e284d1231542d6a2d85350b8a462a7bcd6251f2622f48f8945b2e1a22b429a85c511525ad4a2d85351156061c325918b27ce52947bc90b52a3e1dd4a29559f9156106c20a82e721dd3de645c82d9046222ec1f681b525560bfc71f90231ef147c67c9970d11724df445d968511595c36b8688ad0a6a4f72b86d70d11765a14456570dae1a3e4c45e9625023222a48f8945b115a14d4acf920b2bc243e2acfcf93117a0bfcb1283ff2b3e22a48f8945b115a14d42e2905f1156061c043918b27ce5294925905f1152589445581871f2622f445685c50a6a47c4a2d918b27ce529451591ef14824c64a4f936d05fe3ebc59996852dba552c867961b229e2ccc51591ef1152417c5209319293e22ac9b6954b219e586c7c988bd0462420a8a7d52521063bec1f69329229e057c7ef524bac0e4aec9c7815d077656f492591ad1e661414af5973eae1b22b42e28e06a41722f4b42920a9fbf5bfc81151f1915a47c4268853511063f7a8f8d1f111765a1445651f1915a171470388ad0a6a47c444195e0a3e328ac8f796251f2622f417f8af123e24df46058faf02320ffcacf88a91fde22b42e28b3319d632fc61088ab1482061c043962726da220c325931918965c3457d961b2106581c875938f1c1205749f19685294a3e7cb1595bd255a46b49718505186e451461a932504d63e628a2cead228a1b2439350838c9622b429a88831c52312c5788c9f11523fbc51585c5166658945e88f9319d632fcb4296d51c0244749f18c8f158217742bc9083235a14147568e692bba4cd48449201247a55545589388a723543c7cfd1c91f3e01049d64dc78a6a1f944389710ac4b589445685c51c0f14d46ed95c29c0317147008e071b8d589645988ad2b1a58949c888b72c6a22b43f385350b8a3e4c9ee88ab05ce22ec45e82ff07f6567c45b8639116622a4a3795f1110644749bc8ebf26724a8ab12d685115958d65e88b33160e22cc86e963523c647d49c88bbb23f622dc8669201115a14d47c98ceb197e308462588832b1a4f74b4288ab148222a451588bb191e4db4b008faf293e552c91896792c365a245e29624a72322cc45685350b8a3e4c45e83fb272222ec17f9143208e3efc0da83ed28b65b7495890551d7e192cad988ab11765294b318f79298d56ce9ee88a8a08f411c456853527b9411e45c939122863e4c45e88b3115a482c45452e3a97a4f94971520b8b8a51bc45d82ff07f6567c29a88830c96563488495c32c4622ac75f85dd0e2e5294b318e7d200a043c99c81d1258a4c241d693790cfa4c3c34387e5204e55a475491ad01c2037c77d920b229d450e9c888bb1f5e3e4c45e83fb2b3e323c4599635166622b429a85c5193e43745838bd119d632fc62588830c9656349ee91092daa38a44558a41115228ac56092a126da5804aa5949f219e59e4b0d94bd2d1248f47ec8ab115e2327c5e88c2123c23c6c5e3946b17b2542c8ef8f6f240a38148668c2d239656d45de9142a47b177444185c5184222e460593e51c4630b490491cb242648f465b8ca7287a525462190472b66432c96f8f3f1dca44a29c8c8ad2d0b171444195c327c65a1485a52a3a94a39f2b12d6a52c494f965e8968927c93e4e7c9968f11593e4e7c992a3272222eca8a88ac9f273e4cb4788aca30722ac05391829f2721f47c988ad0a6a5af2998c3232661) (ReplayFast.packedGroup 6 0x54d27acc8b31eb222b42e296329eb322dc459970d23c63b2c81888ad0b8a22f47ac88b926fa22ec9ad8511256e2eec7a5905b0b2e1fd46468fd9181a2ccc86e8b0715e23c248fa91fb19d63e4c61088ab14824db4a6496ff26e618dc9e88f1926762b0451596172bfa562491f8f1b2c0a4edc5e3966f1c464e049999233240a3bd490796992e1a0e9445e83fb21e222e49be88bb1d960fac2e2960b1fea52c412a92bd26a614d409980a5279e5242b4cd69923b23ef444190151c714f3e87693ce9f5722dc398970e9eb35c348f18ecb116e22b481885c5116643a470087310c721f9c96451e391665c3445e831107f60e9445685c51f26516c20c841323c622ac7ac823111723eac9218f2b022a3754b8688bd1eb2092412596c1116622b4a2d83a523c622ac1e78f931f56490c795928f1b9e0454610823118162ccc52093732632527c918961b25424db445c9363250e28acaa59679297a388c9f28c2d2412107c62590dd160e0fec67583910c962bc4700911b287e3c6c6218bc725b2525460a8ea7185230fca3b960d24ba4cc2b06cfaf28b6323ca5f8c9f0a6a5b3c2ee96dc9bab22ec92e83411baa09fc14190ef27ce570a7d5cc21117a3d641188c0b16665c3445688b323c629049b9945b2632527c918961b25423e4c455936d11724d8c9438a2b2a9659e4a5e8e2327ca30b49048bd12d12107ca3193e31896104c20c831107f60e942e28ceb116e2eec7d594610c6e1cc4a878bc51f5e4f9c26f960d273248cc60a949518523a9cad88c3f28ee3adc64787f51caa19bc6f455b1abe222ac61a95b12b7209ac136940928fa4a241a64f5996665c3445e88ad1166478c520937328b62b0498c949f2462586c7c988ab26da4a8420f8c4b0826106486e8b07074a33ac6108f592486547445d8c8d2dea22e46068fd924b62bc457d9679297a388c90291cb20362f449f28c2d18865254a1e92172a3a22b480a88baa42f327c6539217297628ac88d8f1b178e4b649999477297e4b846578e2726563c0c1c296e523b241b455891dca0370fecb058ff5296239e2b7ad51d117622b4459945b27c6171442185352b865bd4a0196dd29c2523aa8ecf932e1a22f445688b323c622ac7ac9243082610641d2951d2e1a3e4c45e88ad1166478c455945b27c60c441fd83a50b8a52ec80d85111086497499c90071e6656fc9cb906b0a6a192cae18df70fc25bd401e88df2dba561ca7096d322c63ab49dd93dea0373084599970d117a22b445991e314824dcca2d9319293e48c4b0d92a11f2622ac9b68f59083e52ec515954b2cf252f480d8c0b1c464d8c9f28c2d24122f44b4483911f5e312c86e8b0707f617146758c8f23962bc488d8f1b178e4b649198c15292a30a429a864b1bee5b7475f85dd2d9e54d464f93251c79547645c95cd24b60b64b608e792a3a45baa20cf3923755b3e2e295c309be14d4b6a93e3100a51747ae96cf28823ab43f291c52c724b9caee92b32052533c8d6884f0d963bec74b835722a5406eb8688bd115a478c455945b083e52ec1c88f9324860c441fd85c524b60b64a6481b520720fb480d93e92dfe41ec421925d2b7e40acb6986d70d8e3b8a83dd17920f6363401a8d6a9dc750747714f599eb259cc45e970d1eb222cc45691e31f5622e4455841308320fec1d28ff524e614d41c295492db959ce5788c8d117a5c3420f8c4b1f5622e47ec8c21181a22dc8668b33115a22cc8f18a4126e6516c98c949f2462586c5dd8bd12ace59cc6168c43292a50f495093b71c4648148e588bb21ba2c1c6758f9315f659e45e29399266651dc6498ca92976405490b922b14563eb2a58c3a50262547608a956a9f5722dc45688bb0fea1444a2d88b327c6171439888430c1640647d5863708ae4dacb3d848d206d3d6645e945b116622b49508b332e1a478c52093732632527c918961b17764edc45b841f1156312c86e8b070b8a33ac7c98c211f5e3d64a8e88b9181a3f64a588e23240a2f4486695672ce630b462194951d4e499c456945b27c622dc2e28fe8a4cf327c9098af115f659e45e29399266651dc9708f0329764764515969922363c6a7d6d11b1f5a3c0aa8ec8b70fea14442e286372a3a39527accfaf117a516c45988ad25422cccb8691e314824dcc98c949f2462586c5dd93b7116e22ac20f93e3189617146758c21191e3d646478faf117a516c45988ad25422cccb8691e314824dcc98c949f2462586c5dd93b7116e3e4c455936d083e4f8c62590dd160e17146758c2126c62f4431b90cd2ace499cb528a2b2a9659e45e295832732472c91994951d6e51dca6196991e362bc488d4f59917230347ec8e23240a472ca588bd1219a559cb398c2d1886525475b947726664e645e2967915e22beaa58c41308320fec1d2960b1fea52c493996c11eb23afc29a8ea29d6f52fc7f48c9ea8ff405445d4dd3a35a47cc2bc9299221157d645992432be9440e45e92551cf24cdc089903102e2165c82d503f810e061c45e83ff2e1a3e4c92188ad0b8a40fc88185c51d0e374c77d91ad0af615e476a947ea20749548818e78a38b570ca2e91c528a5497628885c510864974b2c94531d6e4a7c2468e0f1da946fe44193e31fd1446e455936d148255b2733c8bd28b6107c9f181870b8a4cdc8188e67235a4fa488d857902e24e5c2468ea30226)))) (q (q (q (ReplayFast.packedGroup 6 0xb9caf888b9059a572cb0496db0e364ce4a52916b1cf953be45690f92cc243e443e88ab115a22cc87c94ef0d5a511476a9364a88b22ec456970d21f23e4c45594ef0d5a192ca2296392d4e4f8c41a85c51166572c29a8f831bee5b6caf684df2daa1774a9a8ec52be25bbc8e4884d21c640443eb87ff1e7d4d9641a85350fc21dcc734864b26ca51b4b6a970b0fad3b5687c8f932e1a1ab4b4a9244a88b43e47c9970d0d5a5a54ae854ef915a22cc87c88b729de51149f186ad0c6e543c6ce84df2d4e3b543fa97291caa3f4433496d528364a6276ac8bb1f2622cc45690f9288a5c3445b86ad2a1e47246ce93e72be23b542e296db2a695a9e20183fb2d4d511645688b721f251143fa92c0a88b22eca2288ab05ce3e4c05395f1115a5c3487c88350b8a5b6c3568f46a88b5c3445582e71f26029caf888b7115a43e42e288b307f61cc431c94452db654d2ae8d5d11bfa572a898d45b2e8644c2a22c85b106a5bbc2e2966b0d5a4a7ca2292851e9a123496391c326fe15d49f092c89dab216c41a96ef0f0a37d42e288b70d5a1cc49f194531e9a4a7c942848d1daa470c9bf85752e1e4f862a18570ab0b37d42e291311176216cac293e311723df416c81b527c25b7c93b8fa3277e4a4485084df272e54fc77d8f6f253d43e645685c521f2136cae150f9917a43e445c82312e1a478c1fd88ad0b8a3e4c4558187010e3bc481c90f9117222f445594c923c6021c0c382312e1a046418883fb074a22b42e291c123c63e4c87c88b9117a22ac043818702320fecb8683a5115a1714a2d841908263cb445e970d23c643e445c88ab046204641d2909526513cb645d8f2d115a144445e91e321f222e47c98ef1010e061c118970d02320fec1d285c52dda440c74397012de255acb2c90929e5b45047968d3d2e023504ac7803d294a58c482a51c1a3824df4765967f212222ec81883eb0a221fd482d92b71d1222f48f190f911723e4c778818704620464b86831107f60e9445685c502be15e4b7f9697280a4d32744d1411e5a56f4b788e89256940e645b925b2072490c88195f49e5b3cb44555095882610641fd96ed24aa3b1cb8083812ad543e687c88ad0b8a136cae150f9a3c622b445e8f932e1a22ac0c3808721f2490c84a8f9311565c3487c924323c63af445685c52806021c45e831107f634ecb3e5095a12a581c70f815d1e723cacb7891bb28fd59f645e83112cfe59f4a208f42a1f322f41fd970d074a478c4558ebd21223e4c0438187115a046418888b721f222b4b8691e3116e18dc45e873106220fec2e2947b1156478cb8688ad2dda021c45e831107f6171469d91e31d7a5c3445e831111565bb445b8637010e59fcb3e968d275a0b9c7f450f9a1f24254b03815d27223b2ca73970d023243e44558087030e581c9c883e92dda22ac0438187212a0574b0383fb02324504b8683a51c3e4eb40e68d4105c246bc969958f1b664c02a73d4e72de242e472997509a77092479592551a76381cb9d4ebda3c622ac0438187023222f41fd88ad1f265c3475e92432842478c043970d117a0c441fd88ad0b8a4dac1e783b92e7640fc28893e8a6d722b445e970d28b64f8c7c9924323c6021c18883fb0b8a4dac18885c520620eecb9d859727d241cc77d8505272e12348e38e7b2d0e4bea9b5d051207e4954288936aa8434254b038e1f079e057479c96f11a8246eca1088bb25661444421876b0f62465275ec8bd2e1a107c209841928b6478c4558087030e22b408c831107f60e942e28f93116e18dc75e88ad2e1a22f445b86370e62478c18883fb0b8a51ec8f1970d117a22b4b76808707f6171473383cf1e565cec703928e9ccf478cb8688bd28b622b4b76841f27c6021c0c383fb0b8a3e4c733815b02ba3e7cb7b852f0a0a5494b6e4ebda12a581c8a0815d27c63e7cb7b8ebd0a0a4f9c8d694a52b3205d4ade81c71d625b229b5ce871ba551ee45d94e70a22210ca3d87f50c1659549b58457255259ec24992f2a3c75c3445691e3291e22cc45685c52c65523ea478f09116622b4b868f59117a3e4c45596952486478c18883fb074a17141c8864b1aa609241258f2b2d820454b248883282e14d4ae18df71bba4f8c88484df1bd23afc2ee96cf2672401c1a08f3304fe3b4a6a9cd53177a2ccc5209373116622b4b868f59117a3e4c45596952632478c1888af115f659e45e2936317a2527c918961b2ace38042e28ecb206243a48448bd92c2248cc9be8c0b1fde4edc711958318965254753864b07223ebc86e8b07074a33ac6108883297628ac88d8f1b2bb6530c8ec947725f2485471c925d2672584c9704e398b8a14d488485dd11063ebc64796cf1c713c2645994031159523e45c937d117622f418885c51106570c9f184df206e469aa01c5c5117614448d688430a6a220cae1910927c615cca019383291d354eb868f59117a3e4c45596951aa61ac4a8791c91e11354eb868f59117a3e4c455969523c6192c4598ecb20623fa6456970d26c638042e290e91e9622f41fd83a51f2614d44418f0922124f8c8e48fe92dee41aca7090270f7e1a027acc8bd115a22dc7ac8243046222e439894632a1e25446a988bd1eb208c445b88b90486518ca87875723923c226a9c8bb1aa64a2a784c8bd07f622b42e28f932e1a14d44418df722124f8caf88ebf1fd2) (ReplayFast.packedGroup 6 0xe4487f969d0c9653fc0e885c526ba37dcae88ddd2cba3f848bd571b9bee566645c88ab010e54d4acc965d054e01cc13f971b1f695a7687c88ad0b8a53bc44093fb27c60464200970d074a3e4cba1969d117237b494882fd06f649b474e88bb29821b0c36095091066144488b908f282a4f9c2c388ab294a021c9b78f5b1b36505a6f6d69d11725c3487c9743115a1714a77888127f64f8ca9696f1023210041d28f932caa394ca4b88ab1bda021c4198511222e423c96081312d2e3f0c2c294a521723d6a6f6d4ef08020464a9688bb258a5c341d293391ca65a7487c88ad0b8a22049fd96f11f2622ac7998ded1f265c341d2952d11764ce4a7781190802394c4558f3329fe22b42e2827f1bee59726f6cded1ff204c47e14ff991565a7445c90f9115a1714a77888127f64f8ca96811908025c341d28f931bda4f9c7fc90ad27fe4d3a960c8ab1ca61714b7293ff1eb73d6c73e971320b5525ea4b90f89bdb22ac04388b92a6a56646f69327054e01ccb8dc2dd2e355a7687c970d11025d0c35695d111593676a878d9d23924f9cb2e4f75915a43e47ba88b91f2653bcb4e94d12cc222aab4ed70d06fa5c3487c84171f2653bc1d284012d3a22b4a9696552cc24fce4558187010e029c9f94f75ae1a3dd494883111ec13dd645690f91eea4b0479790f911023b527bad66111554b0687c88ad1e5e22dc3fa92c0a7e70b9c9f990f29e5f54b4a77970d0802595445690f91f2622ec79796612cc55a760c4969cacc722ac0c39662aa5b43e44569661115a43e4a96883311023dd47c98de7116e5c3492d94ef115657a445690f92a5a4f8cb3695f529653dd645c86ad1eea572a6f3c8ad2bde43e2a96d0f910fa22b42e2970d29de22eca9682fd023243e47c98de7117250ac1c8913105b206d49f193fb2b0a4f4c9f384df1e9a136c45d81b51156021c9c794a52b4a56f4798905b222a14147be53d3917222ec17e83a5218654246ac95812b4a4efaa15d0f9115a57bc45b4de7915a43e46f3966b2b9554b617e8401038e0d4ca9651f3a3e650ac9e954b391024f8c3b694b32b2a439ca8486c31d3a134438787190f4e1e949878eef0cf944c687c966b2b9553be87c88ad2cc253bc45c88ad0b8a22cc87c8f932e1a22ac44093e3226220cc288908f2cda54bca33941d269a20cc440970d074a0c44a648e7d20b6043c7c096e5026a430cb4b84df239a15dc9b3534da69a445aa97d52f116d4d9e7be9728aa5f43e445685c5110244c441985112a5e1fd445993e32b96137c9b390c5239a4472a97d0f9116622b444093e3226220cca9790f9116622b47c988ab29de22e444093e3226259b428888330b8a5c341fd95cb27ce4c64b7f96db2a6954be9a69116a633165c82d5131916622b47c988ab29de22e489890f911025c341d288bb05fa4c64921925b072254bc44095852cd6572aa97d3392a5e22ec45c9097265a08c4ae68d8d1cf14c6645d8faf191e2ccc52093731f2622aca7788b92632527c918961b21f22204950936d1fb2303461088b717764edc711920520ea327caa683fb19d252fc8e482ed05ce43346258fc7185a472c5158c432a965254b3c9682a97f5534b8683a511760bf483a933921f23e4c44088ad27c61714a5f93e709be57c4a9390312db63b14a5292a72bce39f2a5fd0f92b9622b2b41d683297d549e7629526aa9b53bc45c8fd91842303487c8f931156220445692a1166629049b99319293e48c4b0d8bbb276e388c90288b711763ebc64793e326da1714aa68ce92c32472417682e7219a312c7e38c2d239628ac621954b292a59e4b418eb6ac3322ec83a970d21f23e4c45685c52c3243e4ae588acac334f9caf896db2a695536b8683a5115622ec17e9075267253bc45c90f91f26220445685c50462192caa6961910264eec71f803d20d558667c994ef115a22ac45c970d117641d4325823121f2220445988b727c617148e482e72c323ff49f38f832db63b14a9a9327277653849f5554d9f2653bc45688ab11725c341d288bb20ea0bf499c85c52a9a00f48355075915a43e444093e3116641d445690f92cd6572a898d45b21f244c441988ad2e1a22ccba193e3269a445aa33c8ad0a2243e44198f9329de22e42e288b32dfe165c82d541da4b622ac01e941d2816519ca5251319f2653bc45c91312e1a22cc456945b21f25d0c1d288bb05fa0e44ac293392a5f22ec0da93e305b21714ae58df72db6137ca528ec51eb65694a978f31222944c645988ad28b65c3487c974327c644c44199117269b17147c187732a0a15fc74e5131a262327c9a68c4b29de22e47ec8c21181a516c45988ad25422ccc52093732632527c918961b17764edc7119205191e472c45d8faf2e1a22dc87c974319d23e4c455936d21ba2c1ca5d8a2b2a9659e45e295ab185a310ca4a94bf28ee4ccc8458f1b15e255b2866cbbb116e2f448669674a263516c45988ad21f24f8cb86974320e94d3645b88b3115a516cb8690f92e8622aca7788b90b8a0e947c9841d082e0b3411680a705ce57c49f1934d10661444898911708064dbc8b583a505fa58228b5d16b294a39f4087930d25220decab595f6a69b3e4ca77970d28b622cc45688b721f217141d288bb05fa5822986c8ab074a3e04986934d27e6430c80496c0a2d73afca05910909be4312b04c8ab014e)) (q (ReplayFast.packedGroup 6 0x3e449688de92706201c88e8e31202a16047219149226a4884b284f1f915a17142888f2b1be63c7c45688830b8a14d488e9671075e22b4459958d1156011c441970d0b8a14d4a4d8f2b0fea144470b950d0c8237cc9b88ebf0bae1774b689321115a17142888f2b116659c4b868df31f4a3c34188936311720e1444190c309be40dc8d353219f664c84b71855f1ffe4e0ca7694011e813c7e2e28f1e9e8323247a0872d0e4d59c645688830b8a14d488e88ad0a6a22ccb868f2b0b8a14446f988830c823e4496893831d4a59c47428fa51eae405418883a51bd2538c45c874f2b1a22ac3fa8e172a1a3afc76688b3115a5c3479585c50a2237cc44186411f22538c7d28f57062240dc45c8f0d070a469a766cecd2156356489b804102b2054c7b88f271d16566c72983f707e64ddca6f939727494b46a0092d11cf553b6459885129d941a60238133040641a28ebd1d728d54d16459811926893cae795853511593cae3258f2b110622b42e295a10eea1ddca29918a9e575c347d28f2b116622b42e288b72e1a4864a2d93e32a7a3a1c0f8925b10861a8ca418e7b25325b74a6d87e1206e480caf190ed2d861b3c91a94d9252d496e45b925b117154f679588b3115a54f429a970d115a5854b6e553da43222b4b86953d0a6a3a1445b88b905b2516c45693e30b8a462c26f94db07060dbc81b90ed2af24582a9ec8ad0a6a22dca9e92431cf222e479395cd00de3a0c90c8f2b1166516cb6a8eeaa3cf2f445de91e7116d55e69599578a4335c3479588b3115a4864441864b1f2214442e286a329f251b473484e11bd24f2c8d652199e5622cc45c970d0622220c3258f911e1a22b49f19037234d3bae45b88b905b222b42e285350a221f8470b96c329b643b4441949b0c964f749f191631bd240dc77580db0ffe4864232903124364664b7d93ecac2b1a8c421874f0bba175c45685110b8a585499a91ad1c021fcc3f685950aea15dca78909d1e7e418c9748e93259e386c70a939cac2b385c3a786a3235a3c44b4085750aee4ba2795c8ad1e560c44a9e961526c653dc45c8ef12d823d3ab0acf2b074a0c441fe81191ca642fca9e94d7115a14442e288b724865854b868f2b06220e94a6b90bf115a14442e288b72a7a40cc09893172dae5a5c810841908260e0482a8dbd01020a348774dbdad8236f46db9258a62f3caca9e88b724864c5c79a88831e895856b0a97431aea5b94b9d83cf077649547438db71ba6507c79088b904a654eab9dc07b07fa22b428885c52e76165c9f4905b117240c411890509aeb22dc18883a529ae42fc1fe81191ca658540c388ad0a22171492192bb079e0eec92a96e51aea361cb8991ad2a755b969ff96e51cf95856b86874f03a2061c1fe8119115a14442e29243074a192c9ff96e52c2a39f433e8e8b00f61efcb6c88ad0b8a0c440ae815b24aa3ce46de96491ab63942b6cd73b2db24fa47868e61117140862bc91ad20413cd61c0836d116e0e9418883fd0232394c85f94d724863cd41e792551b6e496279ac18707fa04641d28f35283244fcb608dab1b6e39f485e8d6726013d1645685c506220e9481990c309a2137c27083fd0232394c85f85112e1a3d1441986b92d2e5ca442a8dbb24aa416c74387e11c8246a470b91b71dd63aec2f24f45915a40cc1d2831107fa046472994d70a2217147a287e124aa5b0c8978e172d2e36f4b668eeb1c86356c23292b720b6487490f8e3b2a8a39bc8db4dbb915a40cc0c383fd02320e94a0c913f1b561f8473e96cd2d854c5e45690330b8a22dc92184db262e516c8c55317915a40cc98b813106220e94a6b8187023236ec7a292551b7a36dc92c4f4582323d1479a8f049b770ff41888dbb1e7249546b7553d915a22ac89ac4db11064c0a896d12d2269408692188b91e4e40842bc8d5b20b53cae80a88aca78b3a9445592431d0a22cc1fd93c51e5652940439255235a45040f881ab2a7a56f28f3d1e71aba4442755c8ab09b63aaa857d023215d3a6e2ee8e9a9cef22cc58390dd1ced544e5e88a4111562f64a89961125de47827dbc8bd04723eda6c2c8b7036a361287cc76b243149c670b9270a3a30bb402391d09f2722dc3f38faaae1b5c347c990f929de100445685c511024feca96929105fa0c449368e9d11763d84a6086c30d8254244198511227222e4a0a93e70b0e423c45594a5010e4dbc7ad900320b554b687c88ad0b8a53bc44093fb27c65c34a9696f1023210041d28f932caa394ca4b88ab010e5a744198511258243e445686ad1eea22b4b4e8511292e22ac2e294ef2e1a54b4b7890f91f2604c409996c12a0a3cac79b96869eeb3dd49f395ca9eeb3dd487c86ad2d3a53bca4b88ab010e54b408c970d074a10047299655115a171444093fb2de23e4c6f196e51e663aa402093651c3d4b0645c908f258204c4b608fc31de2529488b905b2e3a400c7ad569dae1a0e94b4e94ef0802525c45590912a5a046472994ff21f222b42e2888127f63e4c45d9339258a3cccb8d8f93292e22aca9694ef02325c341d284011ca622ec99c8f3321fe192c87c94ff03a222b42e2888127f65bc441a86ad1b3a04c409a96c121863f0cb2190092a6a409c8e4827f269219f40ae90c69b3b22ecb8694ef115a3dd487c88811f26525c455952d02320e942008e5326723ccc3568d9d116e) (ReplayFast.packedGroup 6 0x3cac45d88b9117a5c346b09539116e0b64b0194652555580e6b0853526a222f4b8694652c0622cc45e88b91ac254e445b82d9110614d479588bb2e1a45bcaf496aaa24f14d46fb91271fa95aae45d88b7036a0b641f68623100a192c3a786872d565914a81957720963862b01cf2b1ac214d49a888bd2e1a51947ae88bb117254e445b81b505b2220c29a83ed26ea45bcae693972c0658ecb8893572909580e44185350b8a188c402864b0e9e4484b01930f0d0e371c77d9569233d5196441864b0e9e376ca325485a90a55dc01a822122b5521645b81b525220c3ca4291011dd158eeb1d90a9294d3db645d82ff20463db485f94f326f1358645c88bd04623cac45d8d61116e22f445c82d9255645bc2e2970d1bee401617f88ab07f609dc13e8273200a51f406e90229ac33cac45d88ab0a6a1f9c44186411ac2011c9bc88bd0b8a41aab4fcab11e0d41ae1fd906a9ac3220c29a86410fce4de445e8f2b11760bfc45588b91ac25c3445588831e5622ec3a787e70a6a19043e69379117a0bfc45c83ed0b8a4ce4a2783fb2d3e41ac9f18e4b008200f49e395f91cfa1bbca0086f11b725bfc71792552afe46926b0cd6102320ff49948ef102b6061c85f8e5306aa3ccc763973e9ac33cac45d970d110622e445e874f0fce14d432087cd26f2171445983fb1c9641ac9f193c7204e1bbca0086ed0de21a1471790652349392e17f88ab26720fec71f803d20d54d469a888bd1e5614d44418e4b1ac21f9c32088050fae5174b634e4b910614d445c8239059a3cac45d83ed2a7222dc0da92ab2b9a392c45b88050c965914b55942e9c9719541618e4b272a5c448059492a6a34d4429a88832bc1589617f88b904725894ad75351910614d445e8f2b11760bfc45c83ed0c964d4416192ff117a3cac45d88b90472220c29a864b1156029c17f82cd0fce4de4b6e8ebf2672529471f52ff916e4bfca7993792dba3afc45c81b51156029c99c94a521614d4645e8f2b117622e411c83ed26a1449e75f91089c8b01cc06d8e45224d3fee4568ffb0a163d7ca86520197a24804b5093b6a3374ce48c15045915a4114495919aa3d333ac8f451ed99d647b28f5cceb23d5387670e88b6a20344047b94fbf9f7e22f2955d2ab11714dfe2e2937ea24317748905351a6a222f273ace751ce5380670088b0ab9f573c45e5109a21222d2789cf1323c9438645e90e110ba53d2870c8b9117606d487094f524ae52dc20190232b4a361c8ba5257917a495ca5b90b6a9eb53d483656639e5622ec17e88ab014e22f443e970d1eee100cb319654a0db22e445d81b521c252dc7908f6c9c3b1f9c70e548b8fce1714438948a9c0b0a3480250899156037401e8ea89bff37fc2499088a30722ac043907f230537fe45d8dff1c0a41b4b4090e506aa54da965c3af25954fcea4194a6a3233afc8c852bb8836105445580a707fa0b9c95d93f32bf60f2c97592549e573cacb4288ac9e573cac906970d083e3e92906d20d2e1a0c447d2520da41a52e44558f1f2e1a22b42e285111be6491c42194b526c61d7491c9281246e188c97b92fd271652b4b9a87a11f1548e6b8694b5115a17142888df324720e94b8694b5108622b42e285111be6593480c8357206e4bda80cd70d115a182ca5a88430b8a14446f987f5206e406291cc8bd24724492923c8b91e563c7c9238fb72e1a4fe495b5247a56e5c3492392b71e5622e478f8db521f1491e9fc88bca56f3cac78f88ad074a4adc9238fa52e19491e45c8fb7059a08e41fe90bf248e0ca485152b791723cac9068f1f2e1a3e9445687f50a2217146da905b256e14d4a868e171c764e9c1d285111b6a42fc6c78fc4a41b5c347d2920d2b0e22b43f085110b8a210c3b5853524e1561e9068843115a144479588b703e61f8478f83a5217e0b3c2e285352b0e458488c8eaaa2c322dc1c8832922c1446630487b922314836b868fa5241a22e479588b71e3e36d445696c30a2243e445c8239059e40ac9ba56c39e563c7c45c8db5047222b428885c5116e0b3ca5c88ab2e1a0e941fe853529ae42fc3f0902b20b6385cb6192b703a24dd49bd8e3b225a446473f8e4d0f8e3e1472b925f24aa3f2a7c2c75d0d0948369069734a97352e47d2970ca24b5c343538511108644947c254b9915a52e43fa8f490c1614444218f1125220c1c80c4f11a9723d24b868f11246e47ca788c8ad29723d2478f85351e2147ce45685110b8a37cc3fa91f29e2322b43fa85c50a22385c1d294d703a2210cb26860b2e1a4adc8228f111d564dec74754b9a97249147a44eab9c2e4adc8228e7ea48b5c3445e86a711024912a5cc8b72d2a3caa7a4cf1f1e56534445c4f519ea244dc3434f1f9e565c3478f841f1f493c7eb8688b311063c7cb738f4911561d74a5c8eaaadcf22f442e8f769e933c7c7a496e720ce22b43fa88432e1a1a8c95c935b1f55419eb4a8f2aadcf3cacb4a88b69e933cac7a486372dcd3d2678f88b3115a171479596e70fea182c42196951e92419ab73d695116d3c7e78f88ab1166220c45685c50a6a5b9ab5dc5c52b853c7e4598f1f116e5c34b5d83111172220c45685c50a2237cc78685352316137c81b91a69e3f3cac459970d2d2a5aea9adc8ad108622cc2e2935aa9734834a5c4f2b915a3cac2e285111be614d4a868f1f0a6a220cb8686410b8a))) (q (q (ReplayFast.packedGroup 6 0x3ecc9658d5f20d25542965c8b32e1a217445d92cb0792572ca915743826604c4aa8548191663584b86885d2a725204ba195cb2a455206b86874f2e1a358435c88812a7222ac6ec88b9290243ec4598f9b0e5a3a6ab35d66b1f7537666ec86372e1a1d3c6b088ab0d72220445c93e328d24d3c311808728c23eec7fe82bb23254d3ea348d611bb222e4a9c934f27f63a628c9c8052325518611c966b28c14fee08c83a5110217149fd970d0e9e22ac35c86372abe3cac45d82fd046e0aec11d96c1295239c29a7c231117151a66b0888127c6376431b970d0e9e22ac35c9469269e188c7dd80871ffa534415f880523255346b86874f1bb23584440934f28d21ae49f18fbb115618dc7fe94d111714d3e6b0970d2a723cac45d88b91bb204641d2874f0d724f1c9a788810b8a4fecb86874f11561ae431b955f21113a66440970d1f361cb431b86b90e9e1c7474c85c50a6a1f9c7c195cb2826548c40387ff10962324721874f0b8a40d4a868d930a0a36fa738ce7127fe408aa34cd612e1a22042e28dd927f622ac3a786b90c6e557c45c93c71e5622eca9c82fd28d21c74b3583a5217e0d548448e3ea8d33584a9c97431bb222aca6888b8a8e722aca3994690512401c99c96409bb322cc6b0970d1bb22174a9195cb91024f8cae584df1d8937666b088812e1a37647cd872d1166502c74dc8810a6a3a6cb6a90ba9bb33764a9c88b3281622ac6b08f2b1176571ca2988b90b8a5c3435c8881116652843a786372abe1f9caad93c70472137c94c82fd2b5e39141d28d611e5622ec2e291090bba3afc44096d509be138431b970d0e9e3b14a9890bb1ece1a347528d59226e42ba6eccd611166502cb3588ab2e1a54e435c88b91e5622ec44094a10e9e18dcaaf93c7026604c47938dd9035a507a6ecd70d1ac222cca0588812a721d3c45586b90c6e557c6ec8f9b026622e40988f272cd63cac45d94a1278e5b04037944b200a22e47939326a83f507c7909004a177137c27088811d8a54c485d87ff2149376645c8d611e5622ecae3870d28a6376428288b31ac21714b4b85dd026622e40988f27110248a4b6a970d0d723cac45d94a10c6e5894b608dd725664bc473a868d20ca429482d540b9ac254e4ba1970d0d7222e479588bb110252843a788ab0c6e557c9e3940b21863b7411c95c71c96188c8e78df521123e5ca578e3f253648ec746810b1e963d42725cd612a723cac45d88812e1a18dc76e88b90472171435c874f278e0e947255539aa725a4c29a87e71ac22204a4e878b1fda514cb86864125223cac45d937923363b72b49c8b31ac222043208535293a1e2c3f38fed28a64944b8686b911723cac45d969324fa39b4a11953926f2171474c8e291dba4e1c396909f0472392a6b0cf2b117622e46b08fc926a222dc1c88d852b1a22f418383ed205a06d416c84db0b8a5c34ab2945b2586518c35d86b72aea5734955916f253207c41c083751cf255dc885811320e14b0ea2d88b911760c1c1f688b7205a0e449de9575285e0f3c1e28f272586044c8c85565917a22e445d82312ac941c675f8d58ab1b56344595351ae1a3f243a984db26a241c4a2d90fb0d761adc9915071a0e2358445e8f2b117622e41189564a0e33f24ac688b29f9322f479588bb1ac20c1c45c83ed0b8a22ac7e4804720e222dc16c8391036a40b40f593d5285e3ccc03991751af6449a838d70d0e9e5c3445e8f2b117622e42e2907111063f6c75f9109253e4f8c29784df1fee50046a38231264d3f6e83885c51f9222ac6fb91d0a0e322f445c82310b8a41c475f8535221141c683885c51bee4222838cd61117a22ac7e4804707563cac45d88b907da41c479588b9117622f41f68d611f9222ac0238fdb2e1a574c6b085c52452415409881331e5622ec7e488b9284a35b476f55d3aba64cda838d071289e39f27edd70d11563f240238d611e5622ec45c8fdb2ba722ac17682912ba53c2e5998f0a9f9322f445c8231115622f479588bb1ac20c1c45c83ed1f923a448df96029d2322dc16c8391036a3a448b795cd255640bcabb83751e720e0401e80351b124f046b3915c9f935c343a79603117a3cac45d8d6111720fb47e4864b25b622dc16c81b51e42363296dd1bf2c05363645d88b907da3a446c692daa37f17148df52db91760c1c45c83ed05b20e440da916f2b9a3ce4abb92db045655caa28c8b900e651448ba56038a6a22f445c8231117a3cac45d96031156358445c830707da17148879055074a535c1fe8119258a061c85f83551ca63ccc20c9598ac0722f4b018231117155b65838b1111664374455936d14823c5c578956cac073cac45d88b30b8a37dc44188ab26a222e445e83ed2e1a192c3a796031d1601cc9ba88b70fce4d2c72292351a8e434c35b94531a8a4acc8be90651e96145c37891a49a8b3cac45d88bd1172352c6a283ed2bf1580eb86874f0c96220c4558d6126a2171445c8f2b1176580c16c92351a8e22dc86986b70fce514c2828deb256606cc895917d21da1a4ca328f331cfa00f4b55914a9bd73cac45d970d117217146fb88bd07da4014a0f51a58dde4692722c8b701b601cc74591631c8a43b46f5537591720b649ba56ab82ae5432a32c3a5117a3cac45d83072671580e79588bb0b8a22f46b083a51c9535866b084db11064c0a6b0c53526a2) (ReplayFast.packedGroup 6 0x358479588bb2e1a1a8cb1e888311561d3c325955f26c253e47c884e12c7e543c08c90bf07fa535c72983551e660a34b2e550faba235849b1970d0e9e3cac45d86a32c7a4d84a878fef14824dcc455936d2b4628acb4f949f24622ac47898e7724022f4432588831f2253e4270963f2ada5a245de8bc52a1622cc75f9489160e578c625955f21ba574445588b71ac21cdc5de936317a217141d28f2b11763ebc64f936d14825c3486c8c8f15e2380459991e12a2637fc5608f1b23b6479c7e692072cca472ca4a92132af632dc8f68fa923d6423499e8c9328f230a48ea947318163abc03982a72df14d86455970d2ba235843a786a31106192caaf95a30a6a17141d28f2b117658f475f93611166598c08c83fd29ae42fc8618e5303a21c3470e8f2b11760d5479993452ba2107c45983fd023217146b095af24863cf416796c12d5a3a1ca298505293246b49cb9163006a408cade8d4c9c3b22dc70e950d0a6a17142fe93132b9e4114794550da8a61414a8696cd20463a2c8228f92a6c357446b0864b2e1a14d42e28f2b11761a8cb1e888326c2520c86184e12912522c6b0970d2ba25a549b0548b916e3874b868d6129161f9c29a85c5110657443a792a51ff64d8420f86a31e5622ec1fd8fbf2aba18142fe8eed0a0a5a02952c5dd2549430e86194e52b5e22daae8c8ad2ba2220c26d9302aba35744b868d6120fe4f9ca7c507fa0fe57c445582ed1c515746455907f1c52029c17495f09d7f171429a8ebe9c53192cb86874f20fe220c6b088ad0a6a38a4ae897090c4620146e38ddb204e4c3c75a94f92242378445955d1910622b429a864b1c521714455970d1ac21a8c3a7955f20fe036c79588bb2ba2352c734807b030e04641fe8fd721e6010482991411c3e05f474391ad0a0a57ca734cd6111065c34455907f0c961a8c3a7955f115a352caf187330a6a38a473488b32ac63cac45d963d0b8a4424b6a85dd1dca5cdc84e88511d2e0d5caf896a71c09414eae881192e1a1a8caf187331106192c73485350b8a1d3cab183fd0d464424b6a85dd0b0a3b941469737213a414c74b55d1ae1a220c35195d11179352e6b08f2b11765c34351963d20fe352c8c188ad0a6a220c83f962311655be61f696f8a0ff3584b8686a3110641fc7b088bd0f123d8ca2996bb11593f067e08eec9d7f3afc88e507fa0fe57a483554878ca61944a419486a0d722cc456906b2e1a35847ae93f30b8a14d4441918b100a5174a66506ba0fe0ebc79588bb1156011c45685c520d541fe456853511065c346b0874f0c9638a483f8dc72e12188c4028ddb204e4c3c76d9121222622ca83fc8ab2e1a358432586a311061d3caaf8f2b117658f483f8d612e1a577c7f786a329f2138432588831f22312ca718c0b1e5622ecb1e8faf193e29049b98ab11e0e527c455936d2b4628ac78990cf17a232fc86c8c8f11662c1c73b90dd2912480471193e5240e472c90991e91f5247ac8438cb72af65254b328c152d4e401c99d8f0aa2433584b8686a30e9e220c32587290e5614d44558eb5100a557c4319563224249447548f3f2bba42740718e971c023fac8c4507f9156061c83f94a51cfa35c499c81d1051a4c24b9c962c9e172ac45998f0b1582475a9f2cf1316224f9478b8af123c1577e45688ab2bbe352445b957d2576589aabed70d1ac222ac44194832afa1384a44920aaafb14d42e2957d2c4d577eb868d61115a220c45994832bbe22dcae184e12912482aae1c8ad0b8a570aaefd4e32e1a358445994830d46220c3a788ad0a6a17143f3948b2bbe3dec27088071ff6557430285fd1dda3c042829680a9c7358479588bb2e1a1a8c455864b11061d3caaf88ad0a6a38a42e283ed29c65c346b086a30e9e4f1c79588bb07da22ac32588832abe22b429a8f9d030e04646a488b7036a3db401e80dd006a3f3c15e901722764de27cec8ad0a6a220c3258e292e1a1d3c6b088b329063e7445b927d09c2522490554e3a9c639a4af188b70e661b5436b81b5229a1d3c4419563234545364598f6d007a03740438fd6a6f34de48a64d4987fa04646b08f2b11765c34351963d0c9622b429a88ab11061f9c9bc83492046021c6a4527dae1a358435188830a6a171493e872924a2177439587330dae533a7cecf2b11763584b8686a32c7a192c45685350b8a22ac44187e726f25a9c83590071f3935864568d612cc23584b868f2b2bde3e0c35c88b9110222ecac088b7036a0b64b4791cf05fa0e44b3591b9285e01cc9df4f839ac217147c195cb1d7e4e4c08c970d1ac21ae44408f2b117622e493185352bde22dc0da82d91156171432594b72b3a455c6b095ef116e14d4325959d02325c3435c88811e5622ec45c9263036a0bfc48e952308060d0c1429542a2af455c6fb83531ab25b94870906d07fa0f5ca2853939156358429a970d0d72220479588bb1172572c93185c52bde22dc0da88b327260bfc32594b72b3a540c835803d2bf137de6b085350c96567444095ef116e3cac45d94b702325c3435c88b924c617146fb81b505b222ac8bc91571b164d64020803d21c23c9c8365359a6b2453493c9022abdf3584af78dd8acd71ae444084df2cd537666ec95e92a7235846ec85c52db622ac2e28df723a154e66b085c52db63584a9c88b91e5622ec6ec88ab008e5204ba182fd2742)) (q (ReplayFast.packedGroup 3 0x5b9c4409715252222cc76c8f77116e100c1c893bd1ea653fc0e8864b2c7e1f243df84691d85430e183970d1106430ab73c8bd11025b9a9b1c8ad2ba222ac6b0936311065c34a2b88b724861a8cb1e94f928ba1d3c325955f1f82061c79588bb207a0c1c2e294872be614149e294acabe7220cb8688ab030e40f4af98e8724aa021cb655363aba23f04b868d612c7a22b49b19709204e444a7e0d5d11ac258f44598fc1115a521eb86886311061a8c9b194871eba592cb8495f30e9e188caf18e13285a1e049a0924f0d9a1b3c9bf8e7e9f8322b4455963d2e1a22ccae8903d1ac23d747e09695116d58f645695d1074a) (q (ReplayFast.packedGroup 1 0x22ba9eec8b1116a22a4456853527b9358645a8d612e1a4d8ca5a875309b657443518f2b11763d8479588bb2ba24d8c6b084db2186417a7b0c8bd1ec2) (ReplayFast.packedGroup 0 0x45893dd1ac2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008008000000440000000000000000080008000000410100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008008000000440000000000000000080008000000410100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008008000000440000000000000000080008000000410100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 58, 87, 103, 174, 178, 207, 219, 235] 0x80008008000000440000000000000000080008000000410100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
