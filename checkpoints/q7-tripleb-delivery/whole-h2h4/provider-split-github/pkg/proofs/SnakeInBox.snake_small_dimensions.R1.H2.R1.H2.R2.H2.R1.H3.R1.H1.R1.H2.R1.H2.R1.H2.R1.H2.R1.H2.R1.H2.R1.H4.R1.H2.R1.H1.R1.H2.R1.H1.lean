import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d633c6584b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2dc53897) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ae35469853)) (.fork (leaf 0xe21bc3384f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2b45588d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239c53867)) (.fork (leaf 0x14224447889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a433849) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1161fb)) (.fork (leaf 0x1762d4598a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1722644b889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb2d5e2ba)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f891) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3785f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822e45b899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1288a0))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1ca324628c3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1ac3284d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2b44688b) (leaf 0x133836))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xd219c32863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x4e01c)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xbbd702de)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 3 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3345686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x19222424809)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da2b45282d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1a631461883) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61ec35863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xde19c27847)) (.fork (leaf 0x1f62ec5989b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d439865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb6d66234)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0xd219c32829) (leaf 0xced96242))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023846e8a1)) (.fork (leaf 0x20220430841) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14227c1081f)) (.fork (leaf 0x1f22e45a899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61d439833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x105147) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1e22c456891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239454869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3cc728e3)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b42682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x10e1bd) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021e43b875) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x6b056)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4d81f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda19422825) (leaf 0xbfd782ee)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a32c6284d)) (.fork (leaf 0xee1a433863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da394668ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2c45688d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16224446889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x2023045e8a1) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1922a444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62d4598a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1b22644a889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb4d62234)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x121892))) (.fork (.fork (leaf 0x10b139) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043e871) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822e45a899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1aa334648c5) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c234467851)) (.fork (leaf 0xda1ac2682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023e440879)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1f23646b859)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x5a034)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x10d19b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xbdd742e6)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x120810))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43a86d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722dc5a899) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e636c69893)) (.fork (leaf 0x108a0f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d239c728a9)) (.fork (leaf 0x16626c49883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1a632c61883) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21b435865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1101a7) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19626c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762ac4d83b) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235c6a899)) (.fork (leaf 0x10c175) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5)) (.fork (leaf 0x17a2e45a895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb8d6a236)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d21c434867) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2ec5589b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c698c7)) (.fork (leaf 0xe618c29833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb0d5a2b2)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1942682d) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc53837) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17e27c4d897) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x11e80c)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c6588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12620c09803)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b45288d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a224447889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x2023045f8b1) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a432829) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5589b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1422644a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11a804)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c48821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043f87d) (leaf 0x130830))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235462895)) (.fork (leaf 0xee1d439853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x10615f) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ca334628c3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1b43584d) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722a452889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2b44680d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xee1cc33863)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x5602c)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xbcd722e2)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a23344684d)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c69893)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2f45682d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13625449883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1be35c678c7)) (.fork (leaf 0x19631c61883) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ac2582b) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x19623c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x102175) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e478881)) (.fork (leaf 0x16a2cc52895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb7d68236)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3446784f)) (.fork (leaf 0xe21a433849) (leaf 0x122814))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x15a29416825)) (.fork (leaf 0x1f22e45a839) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc39853) (leaf 0x129822))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c456831) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ee3cc738e3)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43284d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762b45588b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c718a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x79072)) (.fork (leaf 0x1722dc53897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc0d7a2f2)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1322240c809)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b45288d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de39c53867)) (.fork (leaf 0x16228448889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61b43582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d639c718a3)) (.fork (leaf 0x13623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x20230440841)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d439865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762dc598a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x139842))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb5d64234)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 1 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1de344678c7)) (.fork (leaf 0xf21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c629c51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x116a2b)) (.fork (leaf 0x2022043c841) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1f63cc758db)) (.fork (leaf 0x1822c456891) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1d239c728e3)) (.fork (leaf 0x1ca354648c5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43284d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2d45683d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x6604c)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x11d88a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844f899) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xde13c1780f)) (.fork (leaf 0x1722dc5a839) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ba35469895)) (.fork (leaf 0x1021c43786d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x19a324628c3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c66891)) (.fork (leaf 0xe21b43582d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239471865)) (.fork (leaf 0x15a2444688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21dc39837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xb9d6c236)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21a433829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61cc29833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x13225c4a889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb1d5c2b6)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x11018f) (leaf 0x110619268))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee2e45b837) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e26c4781f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc2d7e23c)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d636c658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11620c05803)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c71867)) (.fork (leaf 0x16224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2023045f8b9) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21a433829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762d459893) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1b22644b889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb355f2bc)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x398370680ce18823026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61dc3a873) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1aa334628c3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e2344678c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2b44888d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x4f01e)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xbc5712e0)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3546685d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2b44682d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x340580a012223846010) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1c631461883) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e63ac71863)) (.fork (leaf 0x15623c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xba16c2684b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12b826))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f478881)) (.fork (leaf 0x1722d4598a5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17627c4d893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11b806)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023846c8d1)) (.fork (leaf 0x12622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xda19416825)) (.fork (leaf 0x1722d44c839) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc29833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622b448831) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1de3ac738e3)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1da1c43684d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62b4558a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021e43b839) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x72064)) (.fork (leaf 0x17e2e45b837) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xc05792f0)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da374668cb)) (.fork (leaf 0xee1bc34867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3946686d)) (.fork (leaf 0x17e27c4781f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12222408809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x2023045c8b1) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61b43584b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x132834))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1e62d459893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1722844c889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb5563234)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a433865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14e29451883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c4f85f)) (.fork (leaf 0x2022043e841) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822e45a839) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61d439853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622b454831) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ca334648c5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e234467891)) (.fork (leaf 0x1da1b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10e18d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023f44087d)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x5b036)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x11519b) (leaf 0x13b846))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11d80a)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x120890))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844f899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43a83d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x10a16f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d239c72869)) (.fork (leaf 0x1a626c49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1a233c668cb)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21b43584d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x10613d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15229c52889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d2394718a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39867) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x85)) (.fork (leaf 0x1722d452895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a844))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb956b236)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21a433849) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10d1fb)) (.fork (leaf 0x16e2d459893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb155b2b4)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae354698c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10d18f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f636c6985b)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc4b837) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11e88c)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a23346588d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61cc3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14620c11803)) (.fork (leaf 0x16e29c4b837) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b635469893)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1da2c4568a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x2023045e8b9) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0x123896))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x16a2b452825) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762d459833) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1722644a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb4561234)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x121812))) (.fork (.fork (leaf 0x102139) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844f821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be35c6785f)) (.fork (leaf 0x2022043f879) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3646a895)) (.fork (leaf 0xee1d439833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1822c4568a9) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23a472869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1ca354628c3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c234467891)) (.fork (leaf 0xfa1b43582d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22a452889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023c440871)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x5702e)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xbd5732e4)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a3144684d)) (.fork (leaf 0xee1bc33847) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x102a03) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xda1341680d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e636c698c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2b44682d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d239c728c9)) (.fork (leaf 0x13625c49883) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1de39c678c7)) (.fork (leaf 0x1c631c61883) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10d1a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x10f1e3)) (.fork (leaf 0x15626c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108175) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c460881)) (.fork (leaf 0x1ea2d459895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d638c6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb8569236)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21a433829) (leaf 0x122894))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xde19c17827)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61dc39833) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1f63cc758e3)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c71867)) (.fork (leaf 0x19e27c4780f) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822fc5b89f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43a839) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc157b2f4)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a23346284d)) (.fork (leaf 0xee1a433847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x15222414809)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a228448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x19631461883) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19623445883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x108153) (leaf 0xda19426845)) (.fork (leaf 0x1762cc5583b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc78881)) (.fork (leaf 0x1762dc59893) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb6565234)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c6384f)) (.fork (leaf 0xd219c32849) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63d479873)) (.fork (leaf 0x1662ac51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023846e8d1)) (.fork (leaf 0x20220438861) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722d454839) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61d439853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822c456831) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1da3ac728e3)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b43282d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1da3345688d)) (.fork (leaf 0x3783f0600bd1742b04e03c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646a899)) (.fork (leaf 0x106a0b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x6a054)) (.fork (leaf 0x17e2e45b897) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4d88f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xbf57723a)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 94 [93, 96, 86, 78, 126, 30] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4c821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x420740c815)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021c437851) (leaf 0x128820))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2644a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1aa324628c3) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b435865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722a453889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da39471865)) (.fork (leaf 0x19a2444688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x20238440861)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc33837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa213425845) (leaf 0x87)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xba56d236)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21e434867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x110a1f)) (.fork (leaf 0x16e2d459833) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1422644b889) (leaf 0x138840))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb255d2b8)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15a2ac5282d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x12223c46889) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc357f23c)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13e627284be89d313a457544f191aa13c227bc909120a2c0227ac38906ee13ce1a3834905d10a3614688b109e3236417842cb85960ba203fc07f0dc5139e57584e50977024c10544b995d62bd425f805f041512de08e811f05d912ce53a8a63098d12c65408af0895b1eb44cb896a895721ec43f82ea89532bac10a8b390421129e1c48ae0894b024c575428d95de22b414688b089470ca419782ec893f3e747d643a7874e376224ec3a71bad126e1d38dd4892f0e9c6e9448f874e3742084c10919d9121e0848cea8903042467444778212339a239c10919c90ce619c8cde88e30ce466e446f8672336a233c33919b1117619c8cd6867b0cf46604455867a32fa229c33d1979112e19e8cba88270cf465c440f86e6317a206c37318b9102e1b98c5a87f70dcc62c43f986a630f21acc35918590fce1ac8c2a86b70d6c60f43a186b630721a0cc0f07420d0460043d587422ff21d7cadf0af10eb656d8566855b2b74156429b95b20a6a0a3cad9028d026656e809881072b640414297852e1ecc57943ab860e168c443859c8753045457143a79b9a00046e7439b9986191c66241cf839e2b9a1b0c94f12a20baa1abcae50d461a8440e82f5007a2b821aacaad13c5014657682f700a20bfa1a8c5b915e10cf665a830b196d0ce66698cd502bb0574573433799862cd4662433599de33c40d3c18d15cd0426670831519c503ee64480fb1915002e0058c9b1912322c0d3800b06e20dcc64d8109189e317c638800b193a31e464141a798c62cb46324109991632246228b23188d002e1d3810906e631841b88c5306c2310c1ac8c33034e0cdc19c833d06a20cd40058fab1f522f0a005c00b17a10cd619a8bde86a30d545f4433d86a22fda19cc33d180d0cde19b8c16834f0d5c612410986e60dc41a9835906b631d463b8c6318ca317c6278c51188a311c61f8c2d183e04241a0833917fe30045fd8bef034e2fb2084cc0f1812302c084839a874f31e464343a187422fac1798bec87430ce45f7439b8bee2b8a1b9cc550626315a1b8c35306c231021a9c37106e60d4c1a083391822304c6058bff18022fec5f781a317d90dce1ad8c2086e30d64617436186c20d6c1ab8c2286c30d64618435b9832000c60d4359984e0c1c6144357866e0d4c60a4337867a0cdc602433d86a20cf45fa435186aa0d445f3435586aa0d5c7d48fa717810d5e0058bce86ab0cd45ee4353866e0d046014337867a0cdc5f9433d86a20cf45f2435186a20d4c7d38fa5177d0d4e0058bcc86a30cd45ed4341866e0ce45f84337867a0cdc5f1433d867a0d047d28fa317790d060058bca867b0cd45ec4339866e2f8419c833d1f423e7c5dc433d80162f1a19cc33517a90cde19b83391f463e845dd433980162f2219bcbd7066b2b745e9400b95b22f12004c00916da002a199c00916d6002a190c00916d2002a18fc00916ce002a18cc00916be002a003c009169a002a002c0051622001a18ac005161e001a189c005161a001a001c0051616001a000c0011612000a185c001160e000a183c001160a000a179c0011606000a178cadf15b62bf2176cadd15b22bea175cadb15be2be2174cad915ba2bda173cacb00150b96562800a85c72a5c00542e1952a002a15fca2900150af6513800a8577289400542b99446002a15bc93300150ad6497800a85571f74003429d8fb6001a148c7d9000d0a363eb800685171f5400342898fa6001a143c7cf000d0a163e6800685071e6400142818f22000a13fc78f000509f63c5800a84f71e1c00542798f0a002a137c78300150956336800684a719ac003423b8cd2001a11bc667000d08d633280068457198c00342238cc2001a10bc65d000d08262e78006840f172c00342018b92001a0f1c5c7000d074e2e18006839b170400341cb8b7e001a0e2c591000d070e2c780068383162c00341bd8b12001a0ddc585000d06b62c18006835715fc00341a98a9e000a0d3c54d0005068e2a580028343001c2a48004833f001c2a38004833b001c2a280048337001c2a180048333001c2a08004832f001c29f8004832b000c29e80008327000c29d80008323000c29b800082f3000c29a800082db000c299800082d70024298800a82d30024295800a82cf0024294800a82cb0024292800a82c7146c00441618a3200220afc4f70011049e27a8008821713cc0044107893e0022082c3ab0011040e15f800481ff0af400240fd85760012068c2b90009032615b800481630ad400240af851a0002056c28b000102ae143800081530a1400040a785060002052c2810001028e13f8000814309ec004409d84f2002204bc16d000902360b58004811705a4002408982ce001203cc165000901de0b1800480eb0584002407381620012038c0af000901be056800480db02ac002406981520012033c0a700090196052800480c7028c002406180f2000202fc07500010176039800080b701c4000405980da000202bc06900090156033800480a70194002405180c6001201fc05f000900b602e80048053016c002402780b20012012c0570009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x32246478c7d06b6032e63180cb18c902f62058c890dde2b8463c8c7d06b6318c05e8c648b7b3a442de8e92835f06bc57246f981a6033c17446f7871e241c1bc452595e21f2429246f595ce061c0aa81ce8a8f151c57943bf877e0ba2281c0090a06148a2a5c057005a152a08bc11715c51bce02a82ec8d3f1a7c606440b8816324a2dfc5bf1ee11bc62df8f6e8ddf102c64a46898d1230e2336c66d18911b864118aec8dbf2bbc1c4838f15da1ebc45a46db9c7e0cc472046d99d22236c74946d181262bc448f8ae28d9f2bb417b80fd05f11b3600282ec8d8f36cc1348db08d7f361c6b58d628d7b38fc42f8e408d770dd4594837e8d732bd44e389cb149d0bee17d8aec8d6f056c21246b595da0bfc58a82fa8d6313cc265457795d6084c342842500ce17a2027c04f0aee2b8a357c9fb0cbd146e428851b08461f2c57846698a3219a417846a581aa142c12441d783ae2b9a2b5c5a315dd156e1bd8b5306e913e646b88d31601103643e888107f313e457a40f595c203d458a80f086e712340bb845686e31fd41a9c56110410cf6339867905d50ce655e856a84d309a4575433783fe07f4174432391b62bba18bc67b0cfa0baa084c2f30ab503ee191831706e903e65788425083a03443e582ac81bb221c44182ea80170cdc352810906720d64668833d081a0fe4005835306e20dcc6588c9f1966318c63c80f918c6327c61a80dd15c103e661e8c5101f631946318ca1193e311462380f90bda2b8a07dcc5f189a31746398c8301f6325a1fcc3f918da31e4640440d98f210346418c99001632ca352c33519f50cde6878d0d0d4a33f419b8cfe8d4b0d646668471090e115619a8cf886b31154352840b19320d642068c848d4b32bc2058c931912322c6568ca11662327a205c35918f232021adc34118d10d661a083f918dd0d0620586a50d5e0d641ad869f06811abe3448c3a8d4b19b4625469f8d3e2b8c604857718151a7e604804f18151a766df80071b811a4e6fc80051bf5162670385891c0e0b44704458995da1fac704439f8b122b8c765839f1d99162676585891d991a3e349868f15e63d0c5058f408d272bb4349868f15e63d045068f428d272b947a0847d1e851a3e7a0847b1e8516fe2df8f6d09a23daa2dfc5bf15e91a2e7c683331f1d103e7ca80091f2d10361fc8c73081e19b41b88c4e87f31034345868907f11a2e3368c4c8d1330d4574853b186d1a1e5788deb0f9637b2342c20b15d51a065748a610cdf1914371466d988a0254623466b85e20c4c17646698f5220a2333c911121e2c02330c00105921982332ca9d13fe2792331ca1513ea27a2330c293051d197e4f58b9f13c919763748ae88cb71914374465590ce0bc2328c93f0c6f27ec4f446138c2618da327c15d012a082a325c7e713f227a21a1c34310be2bb231bc7fb10020dda21ccf1f08723c82319caf312da2e4c4b7462f8c521ca42a9462d91562bba315c6e115d118a639687310a31189e1a2833b05d9085610a8aea89a313443028af2898b131457a462395ea2a044a48a4c8c4325044a182ea8c331a7457246138fce0e24576460594e62ba2300c4b7006e03ba2ffca5f1272295a2fec0c905d917de3e488ce8be3056410545ef8ff21ffc17545eb81762b8a027c04f15cd17a6217843105d902fe05f80c305d1179e1e883cf05d1072e5718611039618322f2c23f04922d2c3af45df915a2bba2e7c96915e5173678f899b1e4111ee23d8a0315d9172e5798431028610122e4c26b02e614a22e3c427166e108225acaeb097a12d410545c58d621ab458045c38d5e1ad45804545913215122e0c7ed05d516fe7b58f6d14ca2bba2dec8eb11ca0bc22ddc7ef129e27922b3ca1b0acd16e64648af08b6f25344a582ea8b6b34ac6a045b19242240a2d7c8cf16ee232208cc11915c516ae45a8aee82372b8c135811a8b4f238c58045a19eaa0c7c7ab459f968608fa2cdc2650aad160e57887c91502160a2cccae304e2046a2cbc11b15c5165617887a911690d46578891f0a4d04565718b210229025604a835115c5164e7318e788b233b6418c8eda8b173ddc2c5458f95c609ac08a458d89e22322159c49905650c861908f808b170c847bf458992562bc22c3cae50d3a08ac34d4579950215e22c2c64105e1160e2aa88c48b031eec466457f93d22edc4f3457b9e3e10cc79045798f9223122b8caed10422e6c40f456991ce2c02190cf7b06423df22b3ca010fce159a2aac8950aa9159e558894913d91566578891b1199155e0fa823c8aab224c17541d983b22b9a2a9c85910b62c022a8ca7714fa2c022a7c7c11091153657888cd1756231a2a5c15b0912076a2a4c84b173621222a3c7af14be25a2146c28d15dd151644b82ea8a871f9c4f34541956e1fc44f3453f8a16145457a894913d5025604a8aea8a7b0bc428c87bb10a114ee2d38aee87ff2bcc1ff8407011210bc176453995ce056c24481ce85970b4c165407f80fe298c577453782b6107229acaf50d9214ce5318a4e8a632bac0a782148a5f1a9c35684f08a5b0c2c31c86730c6114ae57887c5118914a61238b470481149e4668b99119514965788a8110fa2312290ca9f14ba283c563451f8e4e146228ec7690ed62c0228dc84d172e214228cc85d10ae0bc2289c80114362122288caed0ac6217441244ff878a) (ReplayFast.packedGroup 6 0xbaa3a0c9450e7f1f0439d4297852e1ec4576452195de241c2ef4333921a0ccc3b585208e633bf4788449b9dda3b0424d46c79d2e3aaa34ece6d1d011a4e7228e5a8d1f386c717468b9c3638d2343c69d0d0d19ae6be8d908cb335f46cb44ef89de359a300cd511acd16fe6a88d6c88e711cc6a04335866a34722c4cd031a3915f619a8d16891f340c68b446f87f61b1c72343fb87f61a4c71843fb8afa0fec237848f1bc515f62c48e1c87f715f41fd87491b5115f628b87471b25145e28b87451afd145e27787411ad113be277873f1aa513be23987311a8511ce22e84731a59117619a845d1a310cd620983351a090e8e00e801b15c202ec300434585fe0e8a19dc34510ca21bc19d866a89ab1dac1998911141e29bc5634499957e196213bcabf0af908a613b82288543126415042b189de0ac2043c4ef010d0f5628b84d4853f145c14f42278a2e089a0a4c5170291021628b808486830d0464783d50d1e329a209c34108261a2c64845a18b4216fa3abc5a10ead1d2e3a587568f233c74798478f9e363cc23c6cf1d1e5d1e2e78d8f2e8f133bd478547879dea3c223c2ceb70b211e0e7478ea48f033a34752477f9d1e3a8a3bdce8d1d451de67318e7a8eef38ec72847739c7a39423b8ce3d1ca51dbe24b8e26874f36741d347679b3e0e9a3b2cd731b111d866ba8d8a8ebb35246ae400b801634e23adc00b1a6d0d063ad834118d51d6e6338c7e881f3e1420744879f06103a238cf851f1111567c18f88817b02f469043f3817a347a005c0bd0016348a1acc3f31a0d02f63ad8455090e11c405e8359199d1d6e1f98d0a8eb30fcc684440f9f0e103a190cf79064116fe7b485be8eaf3d9c2df46f19eca1bc23a6cf630de1168679f85a08e973cf42d0469f9e761a7a344cf390d3d19b679a86888b233b24336449d9d8e12721cfcec50b220e7c76945918b223b82363ce2d0d27162470c44979bd2125a240cde7090111de6f284768d0f37842374589891e16243498ddf0d0e37ba349c6931bf916262c48e0a874f36bc1d344679b5a119a225cdab08951a766d383fa891f1d24247869d1b4a1b1c6da469d8d3a370a3a4cd8f0e8f35ec3a2cd650e83353c39fcd3f0e6334a4239cd1508bb0cd46804413994a0f5219ac68f066a11cc22e8cc71946104a19ac33519e51a3e646868b98ce31ea1d0cbfb0741127e5fc83a0881f127c207868b1f25103e2078f9a893f127c347868b1f211a3e2078f988b4316847a9868f1e9116862d08f5c8d3f1a7c7a8868f1e8d1a7e2d08f5a8d131a247a7868f1e891a262d08f588cdb19b41cf8ed68cdb1644772449d893a0e7c76a449d8b223b8a24dc49b073e3b4224dc5911dbd125e24b849b0d0e37da24dc6931c09125e2c48e128903120424b86871be9125e3498e0289031624708447788ee12043438df289031a4c70044778b12383a237c46f08ee1a1c6f844778d2637fa237c5891c190e9e1d3846f0d8e36f2237c69d1b95119e24e84670d8e36ea233c69d1b91112e24d844b0d8e36e2225c69d1b8d0fee24b83fb0d8e36da1fdc69d1b890fce1f98481017a332c23743f3866a33da1eac3d508ee119c2258cc887ab0cd467a43a187f619b434483f307420f5434f46498c922ba2375c03b15c11ba675e838b1d750bfe4938af0851f000457682ff00a217f414741398616061c0aa81388bff0ccc54e8ac68a8728042a140b586160ee409f813880f70c1c05a809300f514fe2ff8af48a47000414983b7051d140648d8927124a17ac1be44ff861606140ab813888372a04543853715d51066287853e84172bac20c841b0415122e27f8af48757178436183aa8013122c00483970a02148a11fc23f167e090a2e8cae90dd62dcc374409980be025404c416f862a10c40a881dd028605ba263c5a506261cc447785d089872bd42638b5d0985045608a811881670c4c059473d898e2bd225fc4bf15e913262648af48dcf1b9c57446e58dca2ba2003c0070f191a8e3518ae48e7700043cd473992d62bca39bc0050fc103c60788ae08e5b0c4c2e8472591662bba391c8cd15e11c864638af08e3f233c578471d915e2bba38dc09501311c66000828e8e2f22c4577471590522bb2389c82715d91c46185813887630c641d844a1860e01ea075c0eb15c103b60768ae081df03bc57040f381e62b8217bc2f715d900ae179802a83ab075457342f585ea2bb2203c40715e50ff61fe8af28807100c579440188022bca202c40515e50c7e18f84a083a3074457341b7836e2b920d8c1b115c901ae001806a836706cc57241b5836a2b92329c15d15be194a318c30b0c61083e1078aea84230844575420d841a2baa109c21315d50bf617e8aec85f30be4576470f92de2bca34cc69915c91a863508ae48e1b207c576469b8d362b92385c97115e51c264108aec8e0f0ccc5634705904a2bb2381c8cb15e11c064628af08dff294457a46fd94aa2bd237dc00915991bbe5268af48c2f1b8c574461592ce2bca308ca5715e9183e5298af48c1b293c57a411382262b8a088c11115c513062608af48a4f149c578459d860e1672302c61715c515963068ae288a71854571443b8c1e2b8a21ac61115c5102e004852286b710d421d8afe807b2bcc50486050b9d00ee01e803b15da159457240bd88a602f46548cab1942327c63c8ae1024a))) (q (ReplayFast.packedGroup 6 0x168642385a08eaf211c3ab469f908e1a7a344c8470d111e2645a87888f0f22d43c3449d8dd212722c8c6e91d721642502c8b51de1280e45a8ef2852f0a5c57749fd82b21c42226c44d08f615fa4fbc18503120ba247bcae1018e2b841c488f693e72bcc17685e9052a10024f8c15b042527561228b2f048d27463628aeb04ca25d45978244939b1afc6a58d54938b1ccc39782f091931f0c46447178e3a2e4438b488b9112222c17549bd95c602ec08b49b79c7e0cec72049b595da00c43ec49b195da0cbc01b82fc8a7714ec57449a98a2a2abc11f49a585920b3c17440cb81962b824afc74512be0baa4d0c18b04ca09122e6cf2b1e5a17347868f14933f3c7c4ab8f20933b099c05c824293370e841cd8d1308e52656195832d15fd264e48d890291c7238c578498b8ade1574084498795ce09944c2c15b03ad25d63628aeb03ee099412349718db638cc70a8e1e922f211c78c89170f221d5c344896f86421d342c5896092db1f8c3f482ea92d7280443349698fce27a24b3c9f913d9257e5798a5f0eb71e9c2e7400b87361d6c4b38d1112ca257c005496787e6002a4b2c1e519f922d677383cd1dd10e6e66188b5198633144b2839b15d125960a28ae4916b2bcc3248cc4908f211c57343a187422b823a4c8b515dd1ba6374874915d925867c5840e92bf0d6405e495d80ca018c0784287850e0a743914957936226bc1784495892a12244f34955831606344f245c9817217223f6c7ed15e5254e24a848913d9251e6508125193d25162ea85d905d523165768907118924f657282eb067a18e40de402f805e00aa49ac6390d3524ce24484569263282c497c47b15e524b623c847b15ca0cf42bf492b95ce056c4288853009e12540e745ff93fa17fa493cae700962b9c249815b0312073a11ac617046a1b9a38cc2a70e311876019802a89971334265461b8c3a186c580489f95da146444f47138e261c52047c4e5099501f6047807c90ef116457f487184ca21da0e9c70110e21c7c0e982f092470254342491d95d21cbc44c49199e321e4442289178af63caa48ac2cf059223023cfc79f0e75243678a8f26921734940f68d269203344c24748ff9ce223f67428e9a91f72ba43728b7d0dcd0d0663c834087d30fa4212489d807603b224fc24d113a2ba21d0c49f00760e82355cd250d56349a47ccae502e623ca47bc0f1007e03b20f2cd2503ca349a479cae505da1e7401a81b691e32bc427885af0a4e1efc2d682f091df16cc17545af8b5e2bc2476c4ed09ca229a475c42116a21092415c56310561c12473cae915ca094444c863f04761a82472cae50c7e1aac35048e391b216b438148d190ba1c12467c94f1191233650089e491972ba431f87690cb908062d582010bbd23263d1873a918f125457348c5852e1652461c2d905aa0ba2460c1f103e60ba2059c091016521364268b95109d22fe2b9884c917b09340b98240917701040e848b99e1a15ec3c58f171e5621123a4cebb0e923af245acddb052e3772420c42d108122ce38f81d30e0122c621688aa915f1ebc4b948ad9aee1cbc6bc48ab849e092c57f48a78c1e2edc37f489f85e219a43d4871396de1c4a44ec64515c9196e1268ae504a2196c574489b8a7603b244ccae904a2093432e863f15c904b66508c9f025a04cc1764237846e197244bc89715c509b613684910815225e1358110911b3a2474f407d80fa1282441ce9f1d6521de0c5823c90eb012c3e342a985521c62439c0c707120ddc16782c9066d21c657887bb0e3e0a74429486d8a320bc43dd8852837b1a6c0de86a090d727d44ff8b0090cf0cf44f248639e2e3caa42cc3990d75215e3e48a1b10a5211e7a584951e9921163a5868906421d3422a858b090d21062158afe8b9309342e4483f84da2bfa41dc2d905aa0cda41cc37b16ae0dda41bcd551ad51c16576856314021b863708b910e0920ce2d288b6890710ac241842490632bc427882f10f761c7a417c23d167a090a416c5630dc220ae0e286188abf157c08444358c0a2ddc21a482995ca18fc2e8823b15d61a840d3859a904f2bb44fc88258f5e165638481c10e290a36577828d09e216942ca482388c60dca2cec5b30b3911fe23f8456807b2bcc3d7864500790976125825d0485208653a8aee83c7185c0f1865c903f21b44348b00903b030406282e890270a5c57746558caa1cbc39988128cab1cac39987350e5e1954580481390d60bc2408c07100de03ca405caed08d200e417b4809818203143d8480183f607e43a347ed8c8626c430a47e183ea1f4a0dbcae503622ccc0db4135826e04d457f47b582fa0ba23d0c7a10f6a1cea3efc6750ce20baa3eec56102111f6e1dc83b705d10f364a983cd15e91f6617c8b4f05f9148657785a314e22bbc3d7852085231c3c14885ce8faf24ec49e82ea8f4b1e9439d47d58ec619dc3af46698cd22bb23e9c0c70f311f464cb899905e10f1e1e383b3078a2bcc3e7ca610c191f3633b89fb13dd0efe16680c50f290ef61de83be84c309841398afe8f8f00bc062817500551ede0fa8aea8f6707ec0fc82e882ab055438847b187960f24174479d83ba0784176479b8cee280432f479984ca09340b982488d5f19dc357479795ea297c49f860c8f2b00c40c7802a8f27174c2ce474992262bba3a3c2db05ba0ba23a2c945128e) (q (ReplayFast.packedGroup 6 0x22b64568ae895f738fc4378e4095f3360c6a5860094db3bdc7804a258886289252fc1bd14da1a82235c46b12622bb249cca5f12712bde3518b6f0d4105160a28ae88c2f2ba42d186cb0c2d2b7e471883095bb00141784a25888228923c4c789091d28c60ad8a3095b7231c50d853695b306342cd4ad7812229e256ac6c90d960baa23ec4930a6d11ee23d847d15e627ec5724ad395ce09940c5853880932b8c1cc80490056038c1d44ad19b46095c6d040bd817a344c68d4acf95d2298430b4acd95e619143d78acb8c2a2eb42e7461f8c3e18941784ac995ca1d8c45c453789ca14da563c5d30bae0baa562caf10e022e8c39041598026003c3d884e502b21082561c9ed1706278a34ac50f03160922013c02700a60742348c6910d2a185a560c337150e1c4246fc0c7049a167e2cf824087170e2c576456991be15a23e5c7cb15e12a563e48af0870f0e1c57f4a039142173a433c9fb10cd1d863b08d6f1ac526764838885120524d60fa899c90b729c457448298ba6175c1b047899912032c1a047878fea216c50a8575109900be0178ae505e600ac175803b12691d264148ae88b2316443a444778b221e1a225c44b08ed0fce1f98d32817b02f469a474994061e2224bca031e0d12062408749092e38a23b6c4811c4912762408e2281b73ad424e40d981b2036a2eec4ed15d5095e2ee825715c11776572876d15d1035e06b85dd15c5190e0cc864294d7005454a4a6583262992409c195129e17bc409873a81670084059495f92be2bca473c24d11cd24b6230892c8bab21e42d185d4941f139450748c995d613b44f84251849a094424f86a08fc71f8c46448cf849a094424f869a90e71fbc46747e1968e21ca3cac50b0fc11d0644987408f271b0c2d1879285a70b4c3ca437186e22bb235bc4e50d6d12b62568af289a71fac2694a4f808e29aa422c8650c4e21bc42244399e3e3c8421c8a4e8e2f1c5c57746e18dc22bb2081c0c90206107a517c6c10c7219c431847d98fb22bb2268c50d09a228bc262474f83ee069c3a7823c85370a5c14d4299852e2b6414c40818a762b6404040838a76020a2c4c6870b112afe5718091022d2af6402880305d52aee540861095730bfc492891b15c603541bd447588ea11b457f4ab795e6297c1484ab194c6183a552c6c50c19033606684a0953f18e430b4a9b8f5e2bb254cceb3093914d657a89510a69190e3218af2952f012c0154a958f621c6206dc0db05d103de06380f695272b8406380f08c871f443218738951f18f431848a7914e2bd2546c2f311811c1e5378706951707d404740eb81e62c9c0754a8787820f0c17442d185a22bca542c39907012a0e06c84a094ff1bac34d411995c6045c58c81188dd31ba43c34a7b9c2e387a535c0b702ea00ba52eca5d14d62bfa53ccae3022e2c6c2cb4a75926e286c3e64a059d360e7e5028eaf073d269e4d38f2094e734940f78d268b1f2b8c026858e94db094c17849618042007c0968ae08b9b2bcc77b8f011e321e443a5832112c2162c3a685cd0d11220e7448883093929ae71f83431c81299e4218e2a94cb18843d3873a94bb390471f833f0fe71af457646c79c7e2d6c720449b8d8e126a2e0c7f30b81295e77c8f00904319ec4a689e28a271f2428947eb90422ba20a9c43102a623aa0bfcae304ce045a0bdc17b02fe0ba2168c64513f6173a098c2d10fd62bb2095c841025604c42f44a519ad63602209cae118f2104a059c4b7016521de20e80d108490d6e0188a5082430484091835b096d117e22f887694ab038c07386cf096d294e5748a630b4a18aa122c245164e08f229fca810a7d294617480bf0055293e21f8afe949b35dc4e28d788c8f11845764145828a191c5724a379d3e3cac7598f17093a28d65018f049467255c3e8815911d528c6244841c8bc7122421245e18bc61784175411382222c940894a2d812a1c02515c4f115e1192657986490c2928a648d87008087010c08a4a278c7e0bc2512c95700060bb2511c6c514c62962509ca1315cd05060a0813f15ca2ba43b186c514c6185a510c04105d91f163e2873a943f2bac1098b21041d075657381d51632075a50bca0113dd17de48d85f68d031a045744a138082284613881ce927324e45408a588d031b143404145828a192457947159c56392472586bd1c2e1a3a2cac4e509da1bf214ec7150b2a0a7417845d58baa1672507caf509da2bc4447860e83ef07dc575447f81da01b407741b188b211fa03bc1af00ee06c248cc12102462bfa45ccae50c8a27ec34d48b59e1a1e2c3a583210f0a3c5c79586890e9a162c558896088270d0420989471911211e2eb86750aea1f7217ecaed05ea2d5417e4845862a0bc21cdc39b108e24621cdcaf3108e3c643c885cd10890d661cd8d1315ce2b9467f81e506b2346c6974785908e22e23acc84710891ba63748784893722d4374849a8cdb211c336439f8dd20e7a343c39b0eb1145e3a4868688ef1d2423b43a187360e8428b8d9689031d24240476f8e921dba1f9c39b07e5282e1cd8358866b0e841cd8334817b0e6c05e43fb87361d241d083fa89df0e6c1d084ee88df0e841cd874908de396a2bec3a1073615f2503c3a10736145c6c8447387360e84239445d87360e8422e441387360e84209434187360e841a0475d80161d723a5c8470e95) (ReplayFast.packedGroup 6 0x16fa0cbc19d032d2c4e6a58a0694b72a7452d861091fb2b5444247bf8f7e1eb439b41b59ce223f406d41b395ca0f6c1f181b5162606ca1acc35916e92de67258b7897e32bd41b08be6969b28d45a64bef879a0ed45f3430187120c025f6c209116d18764d2861c91ff3a7c7198a991c92164447f839a96b32b945768479049a2f4c5ac89a497b31dec7448bd89793328464f8bc902592fae1358248969305c45a44be9807211e41c489a506012f9e57a8aaf15492f9628a850b0c1a298c57a461f800a187a32acd770caa35e25f1cd771af224e610f8938977305c45dc4be184e204425efcaf503ea142c58c48ff96f223fc1cf42219aee35e45268221043e1b325b1c4971e2d0ebe02783ae87fb100c5b183fc970b2a1c33044db9c7e390457d84da8e2b33fc5728ae71a2607945c241af95ca09340d746c796f21b1c38a4bdd9c662f325edc921128a26720d7cae5007206ba097c12f02552f6674f86e917af2a6451a88b497ab36642334bd395da00e45cd4bd19a5e2dd25d7c9e7175e278a5e7c13117352f367248b7897972bd453186cb0c192f2618a861e970b123c2da49ed93d22e144f64bc18fce2f02223c4471e411e0e3c184499d3e1ba454c84488eb339343bd8b6d0dd239d43c58e890eb12f1e2da8d568de316d4300458b8de2162a3acca370eb12f166ca844a97871a244b7486395ea2b5429944498f1628d44318758888f111c22482ec978324dc5e08a1b170a259a5e0ca1b0c9521b6278886d05e214645ca87a90e6d2efe78f84431e412ef626588aa85a7011c05b82d297772b1c17585750211285e4a48aaf0c9b19dc50b426384c60ea231ac6350c9a18c25dcc1f9169118a631f87630b0e1a842b0823b162e174228fc6290a3d09de13b856c97631d8c5744a6f920e1fc44814a6994de29a45804ba985d61e4e2d98792974f12cc38b4a2392922abc5408a228d271a3c3494ba38f461f125cfc2eb0ac21a6a0cbc19715e213c42d68350973b236438b4b9b95da0e2417b4b998f5a25ca5cbcaad0a65044e0898ae2954b2bd45318aa4972712dc08a4b6b85fe2daa5c8c5ef0aa519be5748a710cdd2d2e6bb8b4b1af12e3e0a281bc971b051434d47b99c7e207c720479f8f721e7a50bc7e7142d2b7e578892515bd1ef63de886510952e2e3df85ae8c5b1ebc31645a98b52149a5c3c77b0dd10e0e1c9838306f12e0e27887228e7f17bc3d389410e7d2e063d3873e92732d2c176492990fa24e237dc9290df51ed657987ad0f691d063d3874096ff13b42728610932f247c481438795da0e1c4cb4b7d86260bc25a8c9d713ba1832265c4dd09952d1e4278b7110a5136e43282f089932bd426684db09911d363a6858a820f041c1c38aff020a0de2536caf5099a137439e4785899a133c57f439b96a2125c1cd878514d917365a885cc916b2d4445a499b96a20e6a48bcb51122d032e5a380cb13352d365a887848eb32d443ac4693969a1a4a1d0c0cb168e0e823bccb4d0ef1164e5a68592866b032c19a44ef81962d1c277457d819615f2503c0cb168e281a239c0cb168e11ca22ec0cb08b90d0606583408b6b2d1c2da475d968e1d72005cb47001635246af432196a20c822c5cb510b152de65a68e5e96ef2d1c6a34b75968e35125b6cb4d1cc12dae027811496d30c5c4f7462f924a15cc4364553924a15d4424451f8c5e147c2a94b4595ea13245a284c095232a445624b2b86ee2cac1bf4711827e1c42019c03301a505360a6871090171be41ba446f95da0e2440543fb968e2d3406583fb0d262d4c237496f96a21d5c4b747d391821f4a221c4430626255a39cc1450e722ebc3244b6793f619dc4f24b5f8886107a5adc8c709120d522b7cb47019615f42da896508e5157e2b7855e8cb319642254b5995ca00e4572813f035f11e40d749eb93f627aa5abc9f9127e2792385c7eb07de1ebc3854b55812e0bb25a9c6c71c552d467b985dd1ee92d365778e5515e2220472b46bf9ae21afa11bc255046d2d2e1108aea969304fc0aa4b479a7607dc69e49cd9ac635bc4e64b43818e0e241bb4b1995ea2c6425f405380a60bb2594c38916512cf628a850b0c211ff651a8f168fef1fdc3fe82ea932f1bac17b47b595e6265c385418383061ed2335c66b0a2d2cde6bb821f1af125d60638173049a25d259ac26701aa20ba599c37d16b20dea598c87d15e12cbe2878870965b0e6405d837896530e6405d837c964f032c5718c8b128e1172592c34b06e9104e065841295f3355c6b58af89647127471b4b218eaa363258fc7ef0fea0baa58dcaf313f21c2a58ccb6309892c5e36086c305d52c5657789070b5527ae4f58ba113d113fe3d884fe8c6319ec31842fb830e063c279405587220e141bc403f807e015417d4025805a009417d438787060e1a588ce3f0c4e3902587c44b1b023652586ce3f108a3902585c08b05d92b4658586ee861f013c187884888972b44225451795a2145a233cad108cd1d9e5688766874f2b441d343fb95a20fea237cad108dd2c2e5c4861088f724c423d8aec9613118422b423d84ca08f2069c0d3008e00aa583c50910e110a60ad8428910b2bd4531887d0dfd14ce57a88850a652c16571804d112d2c0e4a186ae8cd32bb428c86690ac61b82221c44108860bb24d0c9c515d121c64d08b2710e12bf669286b31a4d)))) (q (q (ReplayFast.packedGroup 6 0x296786857b1219028e57880a315da28043f888c515c221e4613848d15c60134483887915c62ba414b839901761a5418a80fd15d5028e060848d01462d3c0c58456814719dc5768a0115c2030457883f1014a028c0608af115d21234575847d03ea063c61a8a2287e30fc45718aed01822bc4574848d087e051431c870d06960bec3c9845707ba135c575470d81822bac35d839707220a82260c6c1153d0fc6576882315d21d8c14b848d10b22cb41a582fb071e115c1f884c10c7e1a542b18619038a1c32260c2fb15d21d8c34d86eb01a613cc2608aea8d2b0a34278872489af0d2c35b8bf505e613cc260c1f9027110fe57680c110462bc45748763091a1a6c2b0843f06960bec22b83dd07d61fbc260894b0d6e2baa260cba30d6e2baa21fc0c10d760e441cb82a115d50fae1a5879305320c2c279881d077f012c01742a1818e062c13281f503622ef434a429989562ea20c7c4c107d6062c22b40c195e22ba43b18297091a2bcc4fd8a710c8a18542e78bad0cee03041b98c39037a13c40c7887915d61c7414c86b6831f2bc414b8af3091a27ec574864514e218542e786770ec603041b98c39037a13c4570818f014a2d0a0c7c18f15c20efc19b418f975a29c414b8aeb0d6e10340c78956853316944ab41d5837a2ba453881e312ae1adc575418f8b4a1c72060c0c115e221e4579829713f62ba43228a710b9e2bb448382970a422e92060cae101822bcc14b89fb15d2191453886150b9e2eb4051847d15d503063db8ae915e629c44fd82970c8a173c0c783070692030441c838f1749063e5798297091a27ec574864514e218542e78bad030e24cc49f829905422bac26b84e50d6e130c21f816109a5061e0c78186811b01d404681d48e271c4c5764c4d8d5213e2222c445063d312e5758271187d31264808c4792ca2f42622c1510bc5310e2e2861886a72ad41a949a7934e3c7a42cc2d710b131061cb8378974b0dc43104a7593160baa1a9c7fb14e903765768ba5110e03742e08352987f2bac2728c3d82b61a125c9c4e5085127c657584e513e129465288bc486e711a41b949018b1224045ba40fd95c603f45c943278f961c0207ec0b101fa0c9a56bcae3023a2b5a61dc151086223aa405c399101530e6579819d0342190452f8614830f061c17443bf80960efa61bc5d7131530d643e8af096d327e449b8b68986714345578af4976b183c5da860c957f2b8c08e8abe986336042334c2f950e2bca0b7c16f05d92f0e1e689e296db3a145b643af893a2f0a13bc277075d30b64fc87e713d92c9e5708c79164d29165248a4513c530ae00d8019003a23ca614ce4d0ef10e6e742839a972b1af470b48bd818e22f254dca9b0e112cae2378ae08ecf0e24595440f870a2102076c2d50ecd020e04180ec853b1bdc14e43218642103a2dcc703172a16e2613cab50bb629ba612c227044911263bd8448984707dc36284be98431fac5318b44983f29c45ce4c1d88d20c0260dcd63074130662338480860300e41804b9d8b4a2e7214ec201053a16aa2d8c5db0b61036e74d80da97b702e45ed4a8581762a120c0c18111bd305e3b68e3680f707ec03d483391b220ca60ac1f90915304e0fd848a98231e9c3e2446f95da0b342374487847613c222ac455090d303e5708aeb15ca1e54573439b9d3e3a6c54c839a96cb2d942604c0d8f8e13d25f5c94112612f6e126817317d52f3e1a0848e978738dc5bcce4d16ed2bee27983f88e633c0c78a8f2d0d12168422a8731090d1a9619b86a4826b328409a8c9e8e831fe43a0468f979a2de457d868f149a19aa5dcc0db0b210e6e1cf839a8e63162c3368f271e5215ec77b873096db3a6c78b839f092d2c563e08872958321340d586e089cf07ec2734791920e2c54392cb730e491cfe46c87228cf719ec39f831689cf2bac13884e682f705ec29445cd892e173478b857b1e561e445e14767868e1c62396c2f109e21cb2024c0c505b2012200bc01700262b0227fc1fd002613fa31ac94d0d8218d2240c76709010e9e1d384808edf1d9c3b74471874e1dba190c32108e1115619084548ef32db43bc4b8196da39da5bbcb6d1ce90fce1f98b76817b02f45bb44679b36119a5bacd3116e929ae3f28bda91fb23f457a4a5b94b62bd2532c7e7179d285e50d8a16926321ec5c0470b92621c2a321c19d0c8527460c88a649027004453541938326204a059c01f016522260fb89d0908f0ecc0bb84631265096612b825887870f0c5dc47398e722bca3f4c7e9108d21ce4448872828f05140a342ad8f960ab2589c035023e0784020806a8a2f2c4c28b4bf58b6e2fd21fec3fd15e5302e2a98ba89327241c4c9426395c624641318afe937b2b8c48c89bc80872b8c08f8042981313c438b461f9942327c30f812c980f39f44414857909a215c02782ff022130165fe8033859e00ca601c1f903f626920bac17502e20ba2503ca070a2d2ca6161838916522d74596403382ea00ca223c4471e3d300655a87fb13c52ff61a48bfc97ff1a14033821297fb13cc5438bb88f7f360432c403f9ac62be2012c025007e0452225c4f10fa21efc17843a18742112a5fdc72905e12fe657989f90f5e173a224ce8908912fde48d885697231f245c84a6f923e29ba41dc50b03fa20ec27986ba97eb2c7c5d182ea810711fc0414bf38b6a) (q (ReplayFast.packedGroup 6 0x62c22b846115da11ac33b85d70ba62ba43b180a301ae0d2c1a383eb032a2fd206bc50701ae015406e83bb0d760e5c1508aea8147141c06e867715d21d8c2e985d715e212341dd818b08ae1184576846b014603b40ea834b07d61fbc57581f50d6e139407e83db06c21cf20eac0dd0776141c06b80550d760e5c1508aea816f02dc015418f90f2115c613864681bb2bcc4fd8af315d2037457a86c50ec61a045388645040224fc501860c81bb19dc1e28af313f62ba406e86c503aa0c1206ec3c515e627ec283848d15d2063c19581d50d821b0c575832d01ba2b8c13881f7009a2bcc322876306e61a8449b8aeb091a1adc29b89f109ca056c61f8097054a0a9c25c8067030e0bb40f681da81bb2bcc538864515da1ebc39289070b82185406e86b707a22bc44198956865b063c57181d5065a063c571850715d22bac13881f715e629c4322848d0f5e1c9430a86b715e227c461f840d183e019c512432d95da2ca457041d595e62ba453886450ec612340f1832d03aa14241b941d5837a24a417887ad0c2a2eb40ea432d865a2ba43b18af30cde168c57687af120e2e92196cae90ec62bcc3378ae10b46063c5718b290a0e0e640638aed0f5e1bdc5d2432b95e627ec182caf315d229c432285cf0f5e2bb43d382910c66063c571804d0ec61234283837314be2bac0f18271162e0bcc57086f5107d063e5748201060a063c5798c350d8a1e5a182cae90ec62bcc5388645031e185c18286750ce227ec4af430595d22bcc3b1818f0d02169453886450a1227ec1e28af3127e2fe455b863315da0dcc52f42fd837a16120f4caf3102618ca0c7caf515c21904578863b15da028c2378ae90f260c145758af3071229c432287630cee27ec1f8869b037a1a843d386eb05fa0cc4195850715e22ba42468313032e078c2d685a509462ca458b862b029e07a42eb81a3040e063c30282fb04d2075a195c3b108950c160518aed071226c4237832d15ea141c5798ae914e219143b1848d078a19dc4fd869b037a1a843758b9b05fa11941958aeb09ca056c29b80090d6e0c1422186150f4e1edc1df873d05f6049c4ca826103d6076a31dcae90f262bd42838af314e219143b1848d0f5e282439286150b9e0f3433b87b715d6122c35b82fb0c761fb44d78c1f163e0bc461b86208c832bd42838af1069621e45a18af115ea141c1a5887b10fe1f7c5798ae90ec6028c5768a09077e2baa308c60d0c2207dc46444a79e42256425344a5894a1a1222dc2a708350ec657989fb126e190209bc13707610cb622d832d0d6920fe1c484f3150909d613a840a905b1e740ed4825903a0dda405c5a30cdd1ed63558afd05e11c2e3b186450d4119065798641133218ca12fc25f107d1c263ef81bc8c5320b457645719276304226bc8e503a1129e7908bbf12b606f2100c201155e2bd222cca6305190f464128aec84032ad410043cf91ae135a131c62915d1080655784a715c60e6416b8c3304020eec1e783d115e61be4405837905f613cc4fd80d30ae22b82100cae1094e1ed45718b2905ae30cc59680bb00aa0e344e989dd091a0bec22b89bf073201341318aed05ae2b8c1cc80bb0dee123417d84570696013441387af0e121bac06984f315d6216c2728acd040228cc385426395e611645758009159a133413145718dd62b8c5798b29071e2bb43d78570959b2b8c05d84e5022a1cf407281f901a613ca3dac2d7094e2b8c619839901aa0dd2253caaf0f69063e57888d90b5a129c0c74ab195e213c45c582f08f6b0f143da490d94e21c923dacae105ae30cc3da848d121a11840c58456921b2ba43b187b516522bc416b8c3306e619dc57989fb0c8a274c34d8ae915e629c431985cf05221e9c52f85ad03c616943a18751162e18ac0d182070c091ed65708ae90ec60b5c619890d10462bc45768a010f6a19dc4ee89d315d62ac41a382fb01fa0fac179856109e61a6c0fc8a9e956330cc4868aeb168a133416b86bb072e0e4416b818b0362031c0fa826514fd2a7e0a2813881fb1e8c07e873a94ff22ac124492995d218fc350823b0ba124365768af30f5e28045748a710c8a274c2e7463b868e0c2c40e863a902706f4221463b861618ec279804b0f8e29fc01547b595c230cc1a582d7168630cc1a58aed14022bc443f887b15d21d8c33b80a315d60efe16b8813182a304c40e82e9030e0efa2c2caf30fa21c3c3da8584918b297c38740a385ae028a299caf50d8a2acc299472595e62824566470d95ea1b145318bb48877114c5bd843a8bc7056c2f1453f8316143c22b448783d20bb207fc0ff090d12ee13884ba8a4f2bcc4fd893f0b9d13b604a87cb0e45135e46984f10ac6310a243c0b1083d028e28780a287bb2bd43628ab082972bd443e853e8147028c0a58af515e221f41ee83cd154a2ba21eec0a315ea0f743628ae887bb121c246814b15d6028c57a8af110fa188c0ad84d709da23ac1ee818b08ad135e57880a315ea21f43078a6315d1121e57880a315ea2bcc43e893f17ce2ba20a5c0a3155e2bd2004c4eb04e6002200bc13d0296005a051c2d7014510fe10c899487e32bcc4fd8a710c8a2b2a051cae9052e028c1e683bb15e629c4168437f8d8a24a20c7c37f05fe149a051c507014503f63e287cb08f903062e886a1037a121a051c48d0182028c5a7818b08ad) (ReplayFast.packedGroup 6 0xc59b82ec910f21f457745e59296221a0ecc7f11445030e06180310bc9075e57381d7163a0762511c677156a1812038c6410b6e274a032c06500e20832506c6ab16fa01da501cae70922056c01349eb85863102431c803100a218a4eec677034e08f457349d3943617bc4f446f388fe1bcc3ec49bf83ea2baa4d8c1f70d8a0fe229fc93f0a7d16e62dc8af0813b02740af816315fd0546409815105d91c465728af30c8a27ec4ce833d1189152e6038a348a7f298429143bd85ba0b6c3a3815703710cde16e8a4e83bb0b3429f406b95ea0cdc497403583c2010408f80350a9601aa0dcc2e9077a1c420a1c1dd028606e22b2c7430ea2159245fc85d117d2676579864513f60a42107c095041d265e27283b502a5264e4fd8250930b27dc2cd42c580120b14572496f803e26da095caed1092215408483310255216601d87d88ddf2a0442c8b890ddd25b65e6868f10ca38fa4afc257049a161a4adc8c110e119d633a87dc92b31fe45f5492f95ea2d9426247df95ca1f7c34d4921955e0d843814629924218a2494c271009a076a489cae709122612486c17712650fce1f98d25017a282c67f8cfd1682349a1a6caef15e222041a643ad95c200ec1d642fd85fa2b921e7c3cf15c903f607e8af4907f0b0c41f426384c62b9234ac69515dd0e8623983a08b830e6417f8a950a9115f618b85c088e711cc2be45e5802217921f5c18707d5242e4948ae491d330e457248e182da2e42405c87914dd0c8e48d83228c8305b44054195832a2bca1b9c64115c5039643c80e4802f003c00b42c5858a0dca466c2cd183922c65ce8aee912f307c577488790f62e8a43ac87d14451bf61e581f913f9148e57a86fd17561832160c2c10a4510ee21d8ae290b70b6443a40ed879203b23c9c87f0f2513fe00784fe85630ac4748485995762bd2419c01d003201da00fc023003e01da417c38f0d6d02b61348684815302a4056841c90472bcc77c8b4c8f231e4457744e983ee13a452084be9027075c3968b0a8b0b27ec2c246eb976a2bd2258c4b10e3d17ae0de8236884f109c59c84228303143c0c043a58776208a1a2c31705d62c7c56387dc80e71acc30c406380de018c106406980e601a4106432385fe24942f58b3285630c8c749412f868a0ac41d2412b8dd60be2094c12b025e04a42f4480b94362e423f2c879184d1d5e50d893715851bd64a486f48e5b075c01481ce8c0b18144f3425b9676074212cc9fb13f22b9401c8aec810f0964043825a892f1b1453086fe832b1914530870e82973d7c0ca84970296295c48b4523854e148a392c2a508f91c0e33b88cc8def202c57446f5955a286c3fd8ac28dbb283449746a58fd629845a2469f9d263a443b4876b0d0323844748b00824b049417643ff95e60bb414a83fe8ce32b8401b811f01dd19be17685e9188919a651685968c8f3a741cf464184e22b5a2fbc5f715e118ee02788488c531f944ce423783c608dc178462395d229c430b87448a8314342a08605976627920ffcaed0fca19a20bdc0bf105e07fc0bd45e593ee2a5a2e9c68715ce344c68d8c4882f709340bd45cd92361fec3e488488717069c4f5437592260e2a02dc05b00be0dd22e0c5ef17750efe7428a991d3628d41cf8f171e023cac052869f077d15f620986871a362f4401f45459e56148634483be8a132b9c0eb88770f39140e4fd89e481ab2b8c1cc80d51609121e04a870288d714ec38b446592da24c222fc5a50dcd112e571809317c10fc614b85aa87d70ba43a380d287a32b8c64589470af90efe3ab896f0e9a30cc22a438f879a0ed45fc432d95de221c290432b871e2b820dbcaf50a8a2ab430640779a4a349c573890b090d01d604b80750419014e0db807700a50c1657a8aad111e188a150c1f7047a2baa06cc0d9118208f2100caf10f922a420eac7c9124a21220d8c7db0b8d065678685cc80130b5c004418f921a2bca06ecaed14122a6a004c20100122bd457480dd079a2a9443e8af081bb002457a8ae90402037461a870c81bb03740048ae904022bd461a83dd0bba062c2468aeb04ca056c5188539054e011402588c10aed04962f482a5084d015e02b81d081cb1f944c9400981ca062c00481f701ba0eec24685070cee0d241a38af11046115c235846115da2ba43b186c50d821b0c57580fd01ae0bcc2b082e9153e1a6a07ec6b709ca0f6c39e40e580122ba457580dd07761b140fb850707f1035e2558bf4816f21e44cb40a386061ad2004c00915c100be3e585368013028c571804d001203741dd848d0a0e19dc1cc80bb10462ba43b1858f024a062c22b846b08c22bb448387f10c5224a444b8095075602dc1a58af1051a1a545b987a30f5200bc39684f30dba0c2c5cf40b781ba0eec2838823091a115c230867708d62bb448387630fe218a4578890710f20a346108aea8147002428380dd077612340c5818f15e100265708507031602dc578848d01ba0eec283818b08ae19dc10080a300122ba43b187d50f6e031c575826900aa179412580e50696288c53680d708bd039628380c700aa0eec35d8397054102de571804d10b22cb41cc80bb068e163c07280e7016e09ac35240d7872e138c2814009814603741dd8507031606c4246867704022ba43b187b7018e2bac2f280550d6e002445840a395e2037424683bb0a0e))) (q (q (ReplayFast.packedGroup 6 0x31e46898ae715c632242b78ca1193e258431281331a260fcc20985d313822bac6b18acd0b3a12042338d811ad6352c6aa4b059576120401f846695f71c5455d8481007e119a1d3cd1307e6104c2e98d5b138236341d38bd5139902ce68d8a0317a101a603480b2944b1d845124af79b1a1a1c05e8cfd120227046ad83a717aa273256dcbd5074d289651283a6959f280455687f113c92b366ad89cc95972b2c05e84130d0d2b2e0058d4b1ab21d843b78acb1399034e0188189059e034a565c4130ba52b061a086869577356c6ab86be95132abc49f86ae940f0d8428a865e94072d2c4198afd0b39275e14a86b49383002c6ad8760828711e40a149a395c6322c4a38334927719042f78a1b0b6e278a258caf10f9212c2498c2c305ae0764576415790fa2bc205ac1570169220e7158e3304a5208e77c877f0dd2220c411444f918e113c2bf45818b022bc2139c12915ce2bac139815b140601942f448ad95c609c44d147c595ee2b9236bcae3073222b2334c7f90f8905065d881450282197457486d70ba1074e0dd81d287530ea417f866891c31c0c57648bb95d22b943b1863f0ba208ec35148ad95c6013422541b988ea1ad20c1c1830371166602085988fef189c17a47e395e62a3c31e897d0e1d1b3e7448e9f17ad102e275840a8d8f253c1b08ad50ba9099e57180b904ce2b5a321c9d710c518a656d8ae683db2b9c0f686288c5b2b9c13281f503162a2212dcae70926056c3fb8271009a096a314cae704e222ea30fca710c5912365718c8b166a0d0467e890088df0a5c3d7846e881f176c5598628867700ec01c869a861b158c30c42838cd6281c456861e82fb24ec49882830fc504fe0a2813f02fa0c3416689f915d90c365748a71081e1ebc1668aec82fb2ba4538813f028a1b1c19d830b02fa051409f8ae914e21b1c576846908ae04ec3e489c113722cac4ac82970c86076c18688c7053223842468ae6861b2bac1868ae08677103c14b8b2a861b2b8c4638aed08d21b3c01c8389096e0be4186833b109e2dac42946c78f5e27e420741bb83762122129c6c7179908ae11582530c652a7e576885d15812a6e5558aa30a3d2a5e4a08ae90c422c5c2a247f795ce013424987f6952b0a9c23e4a91926e18da545c53b11f5115e166850708ad0646572819102da28242b087de95132b9c575848901a129be12b8763048529660d089a094af231c2448bae87bb2bd443e83dc839f096c0e74a4f852a0bb213dca3504f517c657584e50be112962ee84a494670e241618b2c945306fc6898d250de51b3e576803908d20e2416686ce944b27345ea4a19972e2bd2508c9f704790fde14b8b9a87df0fbc1fb8b9a941b0cac41c4325809e0c942a449ab812a15624d1cae3107618ec089496d8f660fe2068cae70d6e14dc06880668d031a04748496795e21f2451448b7854a10bc21347739ac635aa3b8c7710ee62d4c71b489d8826123a389c15b0e2520ee02683990225209e1cc883a8fef2b9c0ad8a108eb312743bb8e370b261d62379cd1b17a104865988b7e81df03bc36786f282332b8c09081188f9b0ed454547a5950221f452c440f95962bca1c6c38d081d014e077847f00a5153e492854f05310aee34582ba8f1b35bc6c2468f9c561af45ee42bb85761a3a3a0cafd141907863f88b6883b7031c5704045808a07840ed406795d6056c39689f1187e019c0a8453982b6013c3728539175d1bbe3778af48e5327ec0de47138e262b9a0ddc1bb10a51c4e24981ce8cbb2ba4362865c8df72bec57a425988f6096417b46e5809e231c0e746df9a96306a21ac43515c51b36544877d14321bea29fc53f15e91a063408e928cb3286c600461f966e187a2cecb370d9a29320ecca0103b115562308932874325441b085550b3900160658d4b0c02104c480803f15d219641d08b4b149a001403b44c189822ba2333c52f18991836272814d95d6056c2bb413d827a05322ffc8050211151657487630ded04860908437087a2462173c7f712362122172c22b04761bb2171c7f116ad0b86127824885772d4c5e642899c662f344b68e4084fb2d2c512427b9e2e1e342a242558bba2a0458c420995e22bb410481f70d8a1b2c364827b15c22c7c12a827d051215843a08ad48513233c11f8ae684fb143c28a8b5684f70cf43a08af084132bb43f3820884ab031c570420995da298457080c705c20dd4488890f04122bb41708a61145a2b8406382e70f5e24fc28887af0c8a25cc15d82ab05ca095432285a50dc9095617889ab1196199a104c6e10e0a17fc5308a2d15c2031c17387af0c8a24fc4b982e304aa082412a803b018e24fc516864504f61ca413e82f105121e9430686f7067918364c9889b159d082658089a305e2169410487168bff00ec322865b11361b92172c2bb05560b8c12a8bfb0ccd0b865308a2d15da2b8406382e70f5e191449f8973104e2a6c38982ab05c2095417885a517d90b863d78a610c8a24fc4b98a2d05c214ec57082e50bfe0adc36f45ff8cb62272172ca6105ca1ebc322893f12e60aac51682e10b4a0bc44d582bb16021ebc5308645127e25cc15588cb05e10b9e49f8aa714b218341738aeb12ce1f344f7850715b22b9a172c4d505ca17fa170c2bb116e1bb417082b70a3928b643e8af0843f087c2e840dd8ac20372512ca4d15d6) (ReplayFast.packedGroup 6 0x1ecc09c463795e218dc16781d28c8319ac50185168c6f218c57845d98f9e2bd22e5c2cd0ecd11a623484568ac72c443f9450198520ca4359445395da0bb4251844f8712158a209c7410de10db65bc86df06532d4c719404395c60e6402140a18a062bca043c0c305d10206576832913ad01b603680a1010e02021b3c1f703ea2864574402995ce062c4c3802915a50d8e4638ae704e2056c020813686ab25fc5af433f82620b0c470431988262dd4689889c859f0bfc2808b5d06f1089e1b683670c3d086e285806a839f172c1ff4137839e2b9a03fcd4b0c82358c378406b80d62b943ca8ae680d701ac43084e5134a0c1c164881d059e13cc1668c0313ba04dc5448af3076a023c574807f0c72086c60189a5119a2b9a10dcae304362b9c0ad8265067e016461f421b955e04c4463844f13c61a344a78bba80ff01ac57486c50ec61fac4d282cf09e60b345448af310c20ed42728c030cba01fc03d8ae3044e09a43be877515ce27c40ad848304361cd419f844f092221ac18c8784844f1b141668aaf076a1394601813115ce1d7c0ad82651052278c4638226867f0ed4113c57701a208cc47b413795d20b3c27982c9103a0b3403584e5180612fc1e68b1915e61abc4ee8ae713f613143f5899d0fd62bcc322870f0ec61d543ca85ea80d71394164881d059e13cc601850b15ce056c11f879504ca2b645748ae500d62b9c3ca8ae5059220742858c03047e095c5748ad909ca0b3c27982cd0262240409b88c715ce0994164881d0a16300c430815b059e13cc1c482c315e22ae412e84e5134a01f457783b50996055c31480f90d6e1f2c15785e90862089c0018c3f0426089404a8199170504de573879519fa2b946a58ae90a160b2440e8ad904ca300c11f886102b6344c16784f307120b0c5788ab91b1a13944d2807d059a3ccc71581310c6e15fc328803f08f628045798ef91c2e2bbc1da84cb0db2120c7338e7d119a32246b18c3f042602544488ae3059a04c4522850b05860e241aa83630d8e28fc13685750bb216e4455884d08a6236c19f813691233a9c4488e3f16220b7c03c809707f92406579849f068627ec49f81bd05222794480870e80d72c6403584bf15e61fac1e689fb133a2bbc12b8af3093e1c3c52f81bd15d2169410989c50fdd24065238236919b024c62548918af60fcc7868341179e27346aa8bd5093a2c8c2c98b790efe1ba43c58e891d3e2a6451a8f171e561a242d084550b1619b40528f01073e3a6c7428e71179a38cc70f8d6b161e190450186f08c6f2c6425f8af3079a18da430cae70a160b344488af31436300c164881d059e04c445787d315c90d0e3f58a610989027619f834301391cae4e2872b0e6a218458048af93ba2a42448c2cf09e6300c1c48aef15ce09942858af10f922ae412a8ac5012a30fa431c91b03a51f464cc87d109e2169438e44e389ba138c4ca483b9216078c40dc2f10fa22e6240cc2f3152d158e01b87d880e7158c03945678a1e159a40bc6f112ca18023f7c257093e18aa39fcaf10b5a1cfa3cdca09115d1c765778a710e3917c657587b31895037606e8aec8b1b07e42f8434b95e22bd425f8aef06961632385c70b15c91de631689cc88cb2bc44928ac4880b2bc44488966880310145a7840082e31774272817085d71194175401f9c2e2bb45bc86df136e38cc00f8b371c3e2f1c528434186822dd46898bce8ee32bcc5728ac905a21584310475d8eba28923b6cac515dd1c562df862d0ec2273456d433595820cd236fce4f16ed1b367278b808d67393c3bc46879c9a2e02334c76d0ee1190e3b68e38893b12743b844679b06119a320cd8317890fce1f98d5880170fcc00540bd817a3562316c0bd1ab516fe05e800a8197032c2df4601819618022c4c0cb1aad104e20985888c4b104c34343418682162229cc53915cd05b6504816c81a30344575406780ce2b9a0f0cab503c111ce23986de877b05dc1de415182a22b9a30fc96d15e915561d985548bcb252c33445d39742190a2dac62d15d5167630f8aee892f20ec571425993f20962163cba110c5030e16380c282e3125c57a40b582e202d2227c131089d03ae0758ae08b2b2b4457a4325918e0c922bccaab0d9915c63f785e48adf05e4320456b90f615c200bc185002d06660cc8a58891f2bd45fe896c874f02544b3435995ce0d6401f8af50f2a2baa1d0c81b10321a6a1acc4130d0e02f467e89011ab627045728d13091e2bac6b189cd18322be42da8a031b0235ac6a58d54868b158c40d88170d2905b632287d10f5e29c44b94133918e1ada081c6771402181207fc57915e100fe0998ae7007e0f3449f8af308c212240ee403f826600fc07f867715d606042098af681ff2bac07f81330302104c57b40ff95d604cc5658e17007e104c2e98d1307e6356c4e089cd18322bbc20985d315ce352c6aa826503161d8c55786c51402298c50b864d118e056c2ca89130e5a03fc6c08d6b1ac503fe5a5859d17c61acc2b180ff0206233430c403f9a260fcc1ac89c102da30642098715007d05b61ac8d1307e62aec20987148267344c1f984130ba6270457d8d1307e6104c2e989c1160a0e9c5578acb1c2e280433b85bb0ec61b146898c7915ce04cc4a3856f1916189441489510ebe182c1a288290d8a05b42b583a115e11896557879a8267)) (q (ReplayFast.packedGroup 6 0xedc3ed84479182129216cc2d505b215a221ec84d10a21f2c31442e1837a20ea12fc50f108e0b743e9418385c2060a0ffcef90ede12745918593170e3be45798563088e14820eec46103b906ce5768a0103fd060e12f8a7e826b04b421e8134811f0ecc572817702b61ecc04781830f3a06ca0b6c6f70e1205b2005c00b0ec2352c1f943af9c2a2bb471586bd075d07fe576890703fd1366571894719160f4440b4413882619aa114ce1f0d1d0896112822909b1110e42f885d1626110a48bc9110e0d179e36f8bcc827719dc500897082730ba42f3813b027110fe21f84a284ef1aac57e82768d9b117440b43298d0e0ca4366427b8cd220642c9827a91ff0ed452b83e50d6d22e636f802180422f8c587487f8cee27fc551860490c3245c286899a87d30b241f447218cd21c8440cce2b182e14b21f4c03908f20a4c5cd43d987b20fa23f1caf30af63be47158f330cd2305c296859317b11f1e7108e3304a51c862c988228287093401c81428cf70f0c43044db8cf611ca011cd79033235da010c0230042158a0d0c19f0342136a36fc0190036158a33dcafd000915b6504856c8c7b02ac20d461b95de13c443f456d8f36151c21983b30bc50f1e57a860f078e177443b452d96f22e541b644ad814e2bc424ccaf50d8a26620b6ca710ec619142a281e302d90ef6623831884ef2b7403b41ab835609da053c0a703ea2baa1cdcf1f1e42269c4cf8343935a186a12cc9730347231c09bc4330d6d02d673e88911ce23a2436f839a814f2bbc538867b034624dc0538ae50ec619144fd8677037a2dc45788a030f921b0431a84f1103616b43918721110209543f140a7834624dc33d8ae1016a2bb409b838915de29c4027857315d60ef45788a030f920c2c360863d0c6a18c443087c709e601ac27284bf1632029c256825905e20d0c2d68464877b2bbc0d1887515e1068e33d8aef016a0ef457287630c8a27ec33b88b9037a1a840d183ad0ada1264578879314061884360852d042e194a3e8c38909e61c7437d406b871213cc03543bd95c20ef4575467b95c202d45718bdb15ca1d8c32289fb0cee06f43e8413795de29c40278ab50cf62b8409b8bdb15c519ee57287630c8a19dc45c81a315d605743108ad30d5d05763b186c30b461b8a09bcaf115de21e43c980b515da2ad43fd857512b2280c33d8469162e188431e863102ba04dc57547d184ee1a6a3cec07d0f390a0e63c889d15c21bc41414277834609dc1d6413784ca04dc4f1471d87920f2c035446989120f14234416d8fae05b21dec1db0f310dfe48c83a88447146439b40b595c227e45788aeb09ca2bbc53887af0e3a0dfc1da840d0fa22bac27283b5081a225c3d78a7113f202d43f3822315d6056c25d8271026e30b41de884684472b8c3c98a030cf61b0431e8a8f12e6088c4c08433026618ba3e8cae50ec619dc322879b035a10cc3e885e30d6e231c616437f95de1ebc538871d05a22b94570879515d502d605a83b509ca124c42d86b10df60f94557837f0d6d1c765778aeb09ca0f3449f84bf0e3a258c4748c0f10322ff238ecaeb079a2bc4577840d15c21e5438e46b39c3e1ddc2c98b230d661dec74488fe91d32b943b18191152d21fe2d1887f0e2d1dc655a85e101c91c763d78a7113f22b943b18677035a23a43b884f10b461c7250bcae50ec619140f188c4940725644b0446982ee11a24f7c3b505f6115a09bc04f118e04da4ebc26517fd115e244846108ad20b65ff882c80d701ac41248c595e62b9433b89fb0c8a267446242bb8cd60aea23ac475063d2706397863f0c5526de57a8a8111092666557853e8b9b358c2e6413f827e04e2197caed05860cbc227497d90b62ff2489cac10ef218240f28ae519fa162443147598ef21c545ea87588df30f0c22582e88b0b2bcc49b858486872bcc2ee897d06861c3a304cbc708cd0e9616b85070749169e57180bb0b2d15a657186f90dae0ba2067c5931225017657183991186033c02e411195e21df43ba86090c0615342b485a705e1017602e811092e3286c2db89ee88b32bbc43e845892df19dc5008aaf13cd23764fc862113c9169e46e85a692270ebc411412598760492410c9671ce1138603f85891ad5119e6b18d6b1042119a1cec9130b7909d6270839d04e914e63fd8ab50cee14e24b6cc170d6501fe5878a0300fd1fce6b187f315d5259e70b896686db387c448401f9ac62bac70b8b23003e0db4355807f1c3d1b9e1da8c210dcd259e4b382890d561bc24b3ce1715da38cc1448bcd12de1bc24b0c575053121ee03584f4835b06b40d586188bcb21ec2f245cd978e1732489c6a90d0124060d681ab0d3123de4ac829891c31e4c06b48db8c6a0bc2466c81d18192246321836c906f18fc3e247f39a9620dc3f948639ac635ac5758c3108ce280c410cd4b0de11fce03f8a03161d1f3e50a89f513cd1f0e50d88208a431e2c5bc85208f0b29c46178c208b2f2b8c048811d0b2d166600e801b15c612dc05d85988ee72bac1388c3c8eab352c6aa87728dbf2bc473e86d91d0a3a7c74d8bb8843f01e410f46c7945626aa359cb7912e21b7a290ce89146e14822e6cd6b00fd09ee744877f1d3e1ba454c827a86630cc43ec44fb8f8606ea25dc4bb15d5116622c8aee8803286c2e642e189f60b8210fc431043e1914200400f801e) (ReplayFast.packedGroup 6 0x27ec3b186450cee06f45648af1010624dc50d8a9103521fe458b8aef14e2023431a881b0b4a1b8a041cae5001e2a2433b8ac9007627ec578849915d613945778959016a2c0c09c81f70d862c5c26185ef05e6158406e88ff092a1adc0ad84e503ee130c093850b09ca21dc0fb84c313620d241a380f9055e0a7c04283d50536134c0b3816502d205840b18387044e020a09ccae5001e2c0c3578af114e219dc564803b13f619143b184990a8a2a5c2f780dd092a09940fa81390466034209cc1db11361b8a046ca7115ca19dc50d8a910ff22b240d48b1702622f045768389126e27ec38587630c8a06f424c89d311ee12ac2d18ae305ca02ec278881b011a16a205ac00f15e2126457287630c8a19dc4fd870b1c562a247b08aeb15de14545518aab095a2ad47538e6702721d44590874309ca07dc26186c10d8617bc73e8ac912b22c5c2b08e1719fa0c6409f89c30db22bb41ac8a0b0c5a27345ea849d0b261dec6b18f0d037a3ccc6a58d551ad605242a987cb0f76171c52683e5161e3bdc70f80b504f638cc2f384a68293352c67e8a0b18f20c6431689cd17aa358c5728ae319162c9c4a386cd0fe6387c14480b4827f1b640ad8f0d15ca27ec0de8cfd14163ccc4f488c70d6e0f9477b81e90dbe07b43ac8ae3073610d209cc00f15d62bbc57289fb0cee1c2c322813902f2250c31882170ca6195c19c8a7115ca27ec3b186450cee06f45648af10932285c1d6864b03461e6a09ccaf1001e2bac57784990a2a12b45558aa309ca056c09c89c3139e213457289fb0cee1c2c15f8a71159200ec3b18645037a12642e888e9152e051c3958aed01ba1eb43dd88650556154c30a8ae30fb2300c50f413994e22b9433b89fb0c8a1d8c57884990a8a051c50b85ef0f5a09644f440dd86560e2406e411798f20012053c5bd0d4e0e72044caed1c2a08a2007caf1001e141c24c400f801e2bc41e28498801f2bc424c8aeb0f2a029c0078ae315d62bc457287630c8a06445778a710f26002449280890fae1f243cd82eb145e12b44bd854881132bc43c98ae50ec619140c8808909122bc43c98a7115ca1d8c3228191105e045c21986210f35045e5788ae50f5e1e4c53887630c8a064450486210b9d022657a87450111029e576832715e212645768aef058a003c5718af1014e045c360856f11ed045e57780a715ca27ec322876314e224dc33b82e081c32b8c2d285ad0dda081c21d40a795da0b3457289fb0c8a1d8c578800f15c62bbc16289250f2629c41c48aeb091219dc29b86b706761f2c05380e103ee1b04206873f0bde23144e384ad109103865778a7115ca191457682cd13f62bac24486b707121d8c33b833b014e024c0a340a795da11841f382f681271eb44d7861480f72494428400f95e212641e28af115d6024c0a4800f014e01ec19b8aef02fa04fc50d84f30b821aec19681e0812701ec0b6814915de003c2378a7115d62bc424489f9108e14dc35b87cb0fda12b442389f908de02ec3f3809304b6152442889c708862c6a049c2ff12362c9414e407b801e2bac577833704e202ec57882d70272029c09f874709e6024c03d851305fe249419180e1022d04e600782db066e1224575815b09ca21dc09c408f97fa023a0b6c327001d0526007832715d9003e007849915e10226578887d0c8a29c40b8856c801f2b940448a0915de1ebc3228a71001e0f341dd85ce801f02245778af1001e05f40b6400f82922b943228763011206445048aef0f5e29c45758af1091220bc1678677037a1a6c01d822311020d241a382fb112e0fac4998957001e0f7c39c416d95ca19143b18191162e28240b6422395ca28243b18645037a122429b87cb14e220bc3d78af11362078c48580c1028e255c11142cf8c8a29c4244882f09ca056c50487af0262200416e82db0a22103416784f3112e003c4ab83d90c910b3e3228a7109ca122c311856c829302245778ae50012191453880bb15e20e24166808d02922bc405387c9143615220a4c38f15e202ec5778ae500120e24166808d01122824322876315d6122433b85370d3612b43e58815101a2142046c91b059d0226044808c828f06f40f1890b05e1018604980610951023624c8af081132bb416982cd07122bbc572800901762bc404480a70f92051c2798a1b0616023436182e7059e17bc424408d95ca0b344fd8aef0012286c57887c9014e0e24322876314e202ec04682cf1092278449b82e0828f2bb40448ae506a6172a046c35315c9022657682d315de2b940048aeb0912056c1e284e50d6e02341a389ef09e603e400782af011205240a3408d95d60f14244853715ca2bb40ad84e510ee1adc57780090b96062c046432795e211a424c41778bba0c9c213403582ee09c401a413591b2169444b859d11022832096c135086e04b22aac6ab0e82067c29e44e795d6056c273453995d609c4578849909ca056c55a8baf118e2b944fd8b670e1618141e681ed0d6e21dc0fa8a1f17fe2d5209ccaeb04e213940ad8177091217c43d98091012620b409c8a20811b2bc448d87cb04e2056c57282d309121fec509808d0a720bb442483130122271c6258ae50ec60f140fd81f90f660b2c05585550d4a231234ccaeb0e26019c02587b289df2bf4277413f83f204fa0e2c1c50d31146e2f4851a8e1307c41dc8b488a43))))) (q (q (q (ReplayFast.packedGroup 6 0x387c68984da814b2f54579857b1e1a38ac77c875911721c82033c50b008e385c5718aed165238ac5728c8b158233f41a0862d1a9627346aa8b27128e31e44318b2306b21274575815b09ca003c579857b1e1a09c405d8af115de1b647538ef9027e39f47998e670b261dec374878b1ac607d40698bff10f6005c2b18b791d123a7c54c8a351e2e3cac34485a108aa162c33680a51e020e7c74d8e851ce22f347198e1f1a26136a023caeb0f2a1f9c571806715de2bac1388497012a003c05d8ad700860e6402380fd1436011a07ecae5140200244f681031556145443f867715e215c4572876315e62bc413183cf079a260c2f484930b722e4c1888b2480cf2bac3ca8ae5140219dc3b187e715e22bbc023857104c603f45718aef15e2011c43a8aeb001e2bcc5728a010ae219dc13184e5076a1f9c28587630f92286c09f8a9f03ea1034259877311620254033813481fb040c43f80fd15560f3a07ecaeb15de2bc4023800f15e62b9433b8a01076a1f9c285857104c613943b18a1b12d225dc09a85a503ea10345d3406792fe0d2a023cae315d609c405d800f15e60ed4272804700862b5c092404795d61e542858ae315d613940078af3076a056c5728a010fce19dc093849510ee1adc21884b70a6e1f2c05d876319fa09c45788aef0db203f45718ae514021f9c33b8127092a09d457584e5001e2bcc1da815b10ee1adc21884b70a6e1f2c216848304e202ec5778af1027e1c0c033887d147e0ea402080470bd221ec0fa8abf030a0e4c0c14067824e2b940078af315c62bac05d83b514021f9c33b849509ca056c43b8271016a0d241a389f703ea019a07ec0fd0d8a21f453188b103ea054c5728a01076a2b8c138804f008217a455f82ff1216020a0a9c5a7075228fc4648955102503f671586bd19162b042df83410c5a1d84571894718f2162435f8e150ede1ddc593800f15e60ed435b8e7d09ca3a9c7b08e670b26218c1d788231e66062c0fa8bdf0e7a03f41a4814987c624cc0aa8746827f27bc2e54127991633f41a0800f15e62bac2728aaf076a14546a58d55158218b44e68e671ec216fc3b08ae5140219dc3b186bd0fce38ac571894715e22bbc36c8ea718f22c9c065886309021ddc2c9813f15e614547338f6115ca02ec36c8ea7016a39f44408349068e27bc799872100fe2c840fa80d313ee242c3e881270df904fe70a83af027e01fc59081f5121610342598e7d1162208c79989cb0bc610cc09a413f95e615ec7868ef91d4e399c2c9877f0dd21e2c7b08e1f0d1e39c47458e9f1cfa0efa092c493024904e628c8704826b146443681ad1099049e1a28b8c81c3118c3a3890c81bb1f2c210400f801e2bc424c879515d5031619a8bd0816b0e2438e837718060fe2046c26917fd0216031881100d1020e3f38519087901ae1e48a94801f2bbc007806b15e22b944fd87630c8a19dc49b8a7105c21b04046406b95e212642858aef14e201ac249800f15ca19dc564803b13f61c2c3b18645037a2bc424c8aeb09ca020c43c8ab5018a0f3449f894112861adc29b85e10f9607d40ae873d010a02d455e83ef012614e4571891f016e1cfc4ab82f10c2a08ec454862a818b003c0418ab515ca19dc3fd850281072bac578800f093213947338aef0db229c403584931e1a2b9433b8ac9007627ec3b18645037a33f47998ea7026a03141e6893f1282250c09386b70a6e1c947b080831cfa2bb470b87cb11020d6436d8b2905862b8c64481f505320d0439e81a918f20fbc5d78ef701261d045e48d1308e61174489866906da1acc2c98e8914ce1e0c39f899e818b04d45758aef14e201ac249800f15ca19dc56489fb0c8a2bc424c8503035204e4578800f09322b944fd87630c8a19dc0de806b09262bbc575813501ba07d40708a710c8a0e3c20680c481c32bb41c4833f095a29c4564803b018e03841bc4139962e1e9c2e78973076a04da09acea715d62bc4007849909ca12b47338aef0db229c403584931e1a2b9433b8ac9007627ec3b18645037a33f45058f3315462abc5558f6101060d1c73e8135079a25044a186b70e4a049c5768e1706b22ca41618ae319120a64563834105e618b44e68c790f661cf41f78ef701261d045e4858908ba218c24e8593028e2c843a185cd086a0db41cd8448826b2bc45778aaf010622045558aa315d6056c24c84e5095a29c4035849315ca19dc564803b13f61c2c3b18645037a037457180c515da0b0c09a81f70ea21d0c21a813910121adc39e83ef0c66231415e834282731d0c3a881f715da0b0c1c484e515ca1d8c1bc82ff0aca072c10788c510220ed40a988b708a504d60358af109322b944fd87630c8a19dc0de849315de2bac0418881018a2bb4161838901ba12b45388ac9007603840638378824f2b9432288e881c3124c572876315e20bfc07088c5076a1f641818536818b29c4322882f112e031206eca710926191405d8b2915da04d441780c592ae1e6a041caf109322bac2728aef14e201ac2498ae50c8a020c41c838915da0e3c4178c23168a0f944748a16816b2ad4572867703221fc446e408595ca0b0c19f8aed03221882041c0c510122a5430f406b801e2b9404183cd0d5e2ad428a87630c8a2bc424c83c907960ed45778a7112b20e3c4628aed0b4a2bac03582f3162e1b8a041cae5001e) (q (ReplayFast.packedGroup 6 0xb040fc8824808f012c576838915d6008c5788aef008e1e4c0078af3124a1f2404f8881068e27bc39f80ed00e20f0c01c867b0fb203f4466407195de2bc4011887515d6003c5798d4b19fa282c05e804b15da011c0ad809f13de3ccc3e4892511021cfc1a38d630f2615bc2db8a1b1c56399c1ac8e171cfa13947b086d91d4e3be4081856f0cee2bb43c981f718061ecc01880d100e1040e08187f90f3e13ec5268d1305e21e3468d83150d562f4444e86f11aaa2fcc30487bf093a206470f85930efe3a2471986e91d3e2a6451a88611e020e7c74d8e851ce22f344eb8562820715bc58b80d1053103f650d804f061e212c3de85ef10de236a076caf10f2615bc2db87c90cee13940fa893b145e263c132864f08c901c614c80710bca11ec1fb40d18f2615bc2db87c91436249433b87630c7218d4517898f01fa074c4dd80c0813f21d41da81f507f1012e575804b0f2a2b92025c50b15e22bbc023802310ea2bac0078af3013e124c27283b50096003c57983b515e2033c04f800914021d8c3c98571062e13942bc8881068e25f413183cf01fa034417985d70fea157c3d984b311622ac44c1898913d903463c985b7145e2382025c3f9168a012c0fc81fb1186034440e404b95e22bbc023802310ea2bac0078af3013e124c27283b507f22d1441c8a0d03f207ec1c288c30d760e5c025885b01a2123a025c3b5136230845788875019e027c004849314021d8c3c98571062e15e413183cf02060ed45788875168a133c264809f09261d8c3c98571062e056c215884107c20984076861f05e6012c47086390f8a07ac0e8410397261f2c153861f05e616dc470893d0c7228bc260828d028e1f7c4c0898d11421cdc40389e881fb263c4c885ae81a30a9c38c83e10851033e50087631546245a04fc7630ae21e4c2b78a1b0f921f9c470813b162e2d1c31c8a9b0ba1008e575809f0a16008a04fc79515c9008e063809f15da280433b876315d6003c57983b500461394392849300d62bbc578879503ea09940a68003019e0d244fb8698819f13941da8bdf141a26c44858458813f031c01182c307122bac0078af3076a056c27288eb085a01ac24189eb107201541a4808383ea09944fb8a7e8047031c2858aeb019e008c57686bd0fce385457880471c5639f457584e5001e2bcc2bd83b51e1a2bbc3c986d91d4e3be433b8a0101063d8407e8e6706920d1c04f81f70986344c3128d1b077a02947998759164209944fb849501a103f657984e517bd033e3ca8ae4811f2b9427283b50bc6211c16e82db085e023a052c34909ca0ed42f182fb07b6052204fcaeb001e011c5788aef11021e545788af3076a2bb450086770ec624940ad84e5121607d413284b313e21a14458809501fa066c05a40838fd21f9c2da892080472bac05280831c2e003c5798aeb1cce0d6427283b515e22bbc02387931d4e027c4408349068e27bc79980cf03ee1b1436084c30bde008c67e83c308f22ff40ba821b05e618745e9804f07c204cc2a740cf95d61e5404f834706922bc457788810cee1d8c023892515d6056c272800f15e60ed40678a63097a12bc13289f7096a27c41248bff012a087c086891d0169033e3b18aeb02b6139457780cf0c7e174439781f50205033e575800f15e6027c1a3834915e22bbc4408763008e24940ad83b509ca120c0fa826513ee12cc536821304921a145ff8095016a000c2b9814d0bd2231c24885c711561f2c424884b0262070c1c1843a814b1e54572402389ca2bcc36281f71a962bc43c986c10bde3d841da84b30cee358c7158e7d02b61b6450580bd063227346aa80a51ad62c84132875313e21a145ff8095026e049c0ce8023161a30c4067413795e2000c2b9898b029a231c2a741278ec62bc4492879309e2160439182f1138a1f2c3e085a50c5614dc5dd868d0929043600183ff13e611ec5c7410384ca084a05ac4f10b020bc44e2845e814b02f46b189cd1aaa35ac052409f8ec60e245788047124a2bac0ad84e5001e2bcc1da8aef1842184c4d880b50ab60ddc10d8c03059209943e680130b1a13fc1098bff021a1c6c0a2814107c6027c0f1872f0d6e056415988c70f960ab40dd8adc8107003c5798aeb06b22bc402389251cfa13941da8aef0f263a9c3f381370fd2049c08181f70d8a2c5c4408349068e27bc26187c11e66020c1e1847917fa05d410d861d009e0c9421e86b710be0f8418041278fce003c5798aeb15e2011c57787930fd2040c4408795024d04de575879515c9020e2728af30d8a07dc6a58d1307e63d841da84b30cee1d8c7338d630db233f45058d1b0106008c355878d17a2355444e8d6b10c61bc43df8720810722c45008925068a020c34d85730daa3022093c7e9140219dc3b187e715e224941da890b068a1a6c31c82990f461f0439f80830a3215cc31782f109e2231c09b873682070e2405a8377059a248207ecaed0fce04e417840cf8eee033a023caeb0f2a011a033cae3023e01041d440478a16322c67e83411ac62bac0238aed15de2bc4033887515c602ec05a83470692003c5798e67027e3ccc0ad84e5076a39f47b08b2915ca09c471583591c2e251c36c8ea71df231e45938913093a2c8c2c9877b0dd207d406989f70fa22ffc09e8b1116f23a2474f8a99146a2184780839f1d363a147388bcd1c66) (ReplayFast.packedGroup 6 0x14578887917de1fec57286770ec62ad450080cf0a86125450e8629084a05943e585e9135616620b8caf50d8a0c120acc4771ce21e2c742813301b605620aec8e502b905be56b88b715c6013409285e905da177426f842703ce1f2c1bf416d95fa15520b4c9650de503161a089650189059e49288ef0b0505563c7815482cb2b941e7863f0cce1f120a9c78b111a04cc54c87fd02a505263fe814882c71074275884082c338ac3bb8b950939057603982f0827304ec74286e902721e2c54c813302b31ff419081499e5605220aac13302a73cac22a81498d12045a053cae50b7a029c41b414395ca242c5b788ba827f346c5ba413b9d121e0209cce891d4104de2df876082673d7c3a541179ebe1d3208ac6eb078d03c656b80f0808f011c57641118bba0d52038c07115e101860308aea8127024c579410d82e6050a081c9c115d1037e3f98ae881bb1c4c573407380e62b92065c44f15d901b606f806c818727ec10440238046032a022c00d018500a64b6881880470c642c4401d9af22d2c28f851a800b2bc40118af5000a21d4577401b88f60cea002c00515d6008c0078af3003600741978aef0006124c0ad8af5155e2bc41ee887d0a6a2a945f7879317e2106c58f88290f960994014867d155e1b1457287630012280406785610cea25bc3ea86190b0e0ae4088402982e6011200ec01b09260014575802315ea2abc0078af315e2099457783dd10fa2a945f787930bba106c1b0814d054e2a3200dcaeb02b600140118af5155e003c5798af100522bbc43e8535154a1e4c2f7894f062e15f4126826501ba006400d801d02e623e434b84950e590376575800515de008c57a8af110fa2abc29a8aa5001e2bcc5f783dd0bba253c0818f330f2620a418b802917e217bc6b186d903ca38ac7af8ea70c4a16fc0868af1000a2bbc3c9802315ea2abc43e8535154a253c2be803b15d60994014824d0bde0f742ee800f15e62fbc0ad838903b602c423f88c70bd20374605410d95da385435e87e90abe33fc11083190eca18b44e6876f0eee399c2c9810d1a262272086ce6715e615ec77c8bc708ce0ebc3bf86e9116a28d454c8e9f1cfa3a22081caf10f2617bc4e38a310f96302a070c7090766143c12f801501c100a6715800515d6008c57a8aaf0d8a3d7c753800f1df22bcc5788ae519fa1d8c33b8a0b018e2bbc36c83dd10fa298c29a8aa517de1e4c2ee8a7714fa17bc414894f17e21d7c4b0857d0fd2344c3ba803b15da385c68d83bd113a0d643bc810310661b7c3048777164630a47338b790efe1ba408684890051043657886d915e615ec77c8f330a9622d2081caed0712099433b815b155e02c44638495109a24b44ff886b103e0ad415b83f105e902c6212814d0bd208bc23f408582ee1092002c02315ea2bc4002887515dd00165758ae304e202ec0078af302b6001404280430dae0dcc249849710b617a43ed8425116e080c0b7408580462bd40078af3010a2b8c0028aeb06c600d400e801b003202c45718005010a0e2412683a281632bb43f3896f049a23e2042caeb02b62b8c13880bb00462bd455786c5001e2bcc57880850766122457783dd10fa298c2ee841b078e2d4435c87cb01e219ba042caf1001e2bcc0118af515de02145768e7d0d7a385436c8f331c5600140f2857b19162b042df8f5f1d4e3be463c89a3077a040c31687790c121d843b78b23093a30a43bd8e670dd20ebc367408595c6001401980390712003c5798aeb02b6008c57a8af115de21f45f78aaf07ba177413880bb010a17a42e3870902e6050c17680b101920a8c2238be88207344c1e8400595ca0014081800915dd040e0028aeb00462bbc020c489001e2bcc1d98ae50cee1d8c0ad8ae304e202ec57a8aaf0d8a2bc41ee887d14c62a942ee841b16a21ae41e389b90bc61f2c21884b701e217a400185990082025408a82ff0a9a135c27840f1957e165c17f863a800b2bac57180bb0046003c579800500860dcc57780d195ea2bc443e8102800b008c57a8af115de003c7338c8b158216fc67e83410c5a1d843bc8ae3128e3d7c63c8b271226120408680051066344c239400595e2003c0118af51ebe2b9467e8b2715c6251c645834118f2244c5778e6715821de42df862d0ec2120408686770ec6358c002800f15e62bac0118af515e22bbc43e8bef19162b8c4a3827119fa2abc1ee8c791ebe2b9459383411226399c56087790b7e18b43b08481021a04cc73e85dd1c563ccc33b8d6302b63c3405d8ea7071203c40ad8a010fce1254689887717c60342078ce17022e04740318bff045e03c2002caed0fce011c68980048267358c1a085891ad62cdc3df8d4b0d99045e15881fe821b1b647538e7d0fc5040e57a8aaf15e20f745f785dd024903f66458cfd06822b9463c8b2709c103b624481dc81a30d0463c85891ad61efc2778116813f09dc2e6404b9296012a038c9250401012e3c985ef124a2bb42be896100760cc442a4047940220aa011caeb00461e5457240238a16031c0078af315d62bbc578802310ea012c576804700e20d1c1a482c309260ed41c484e513d601541bc81f514da027c0078af115de2bac579802310ea012c576804709ca0b0c1c4807103ea056c1528303136a13cc132801717fe114a04fc429001e2bcc215808280e30b0c1c483b507f2))) (q (ReplayFast.packedGroup 6 0x2bc45778035001e2bcc00281710a0e2b8c05d8271077621e448d87fb0f92286c078803315c602ec3fd82710f92286c078891b10f22bcc0048bf70376010450d8ab502822534326404195da118416982cd0712010431380cb149e1ad2019cae5066e0e945fe8bf7080206ec610804f0066241c0a08635051901061388af3062a053c31b86c70bba1a1410680750f6601e414983fc806b01045728ae3002e2bac01a815b04e21224577800f15e60014578887917de2ad405d808300d2141c047406995ea14cc2e983dd14c623b420d89c7022a19bc3e580f080832bbc0078af3000a2bc443c8bef002e020c02080e115d50106571800515e2005c577800910f22ad43fd80bb0cee1d8c244800f15e62fbc1358aeb0082056c27286b7009621dc47a808d001e2bcc21884b709ce005c2838aeb09ca056c3b18aef000a115c16989ef0712061c3c280010bc218e426085d10a7603cc01b85e9127201a2046caed008e023433b87630f46050c34a408d8bc218e43e281ed0bd20c4c0a181b2810707dc3628af515d6141c27289b1014a1cf2025c18b01ca115c576401795de001457880170fca2bb40078af300960fa401c847915d60e243c98879018e09343ca810d17e20bcc077836f0fa5012e577800515e2005c3f28aed0106003c579838915ca19dc161808d0fca2ad43fd87c914361f0c0258658811b003c5798aef000a2bc400b87e501060cbc575887917de056c04c81590106124c577800f15e60014578887917de005c3f2832f15d61e4c132808d100a2fc43db860c811b2b9433b8763000a2ad406380170bb62bac132800f15e62bbc0418af10fca0cbc43c8bef0132124c0ad8aed05860e2405b808d13ea279c15c8619007611fc05887d9049e092c27584df1329026606884e50249020e572867715de2bc400b8793000a2ad43fd80830f8624ea041c0c7002e001455a8af115de21e43fd85b115ca19dc3e78aeb02b6020c0ac808c81072b94041800515d62bbc04c811d012203d43db8c4a81332bac1388aef001e2bcc0028af110f22fbc00b8ab50ff616c433b87630fca2bb41c48793123e02640fb86c50d822bd4272817513e2312c261809502021fac09381030a76228c079855900761f042be4099802e001455a8af115de21e43fd85b10cee1f3c2ed87d50eea1df427b811f15de005c0028ab50bb61f5430385f50efa2bc443c87fb0b6219dc3e7877509ee131c3058aeb04e2003c5798bef12121d8c48f87b702ea10f44f8872b050e0312041caeb15de003c579800515e221e45f780170ff6247c05681f70d8a1b0457a8175000a005c575815b15ea139409e8095001e2bcc5778af110f22fbc26184cd0fd6120c55a87fb0cee09942858bdf13e212e41af83470132049c136808301360c540cc816b184902b60ad8af110f22fbc55a87fb0b62241433b87cf0ec6247c2ed82650faa1dd43be84f714d2283c08f87b702ea27c40568735012a174431f80b482b307dc3628af509ca09945ff408d920a176c55a87d50eea1df427b8a69023e283c3db808c827b0994342411f95ea29dc1ee40c5944e174200bc00515c62bbc05d8017023a031407acaf1156a21e457a853307ba14d44a78aeb0bba09ac3b8815b17fe018c576822f01e90316571801715d6024413881f5187d005e0028ab515e22bbc43c800f15e6005c3868aeb018a033c06840c595de2bc400b8005156a21e4571853315ea253c29a85e112361fec07280bb12062bb41ba811f018a093433840c5800a2ad45778af1002e14cc57a894f10f214d42f080e515da047c01c8c8b15822b8c4a38c79018a1de41ac87fb1236240c1ba8e17017638ac0078af3079a0f742ee870d15d6056c2bd8f0d1ac63ccc36c8ef90bd210942e388c70f96352c0dd8d550442399c6b58c311cfa05842c9877b027a00145778af5156a298c3628677049a05dc24a413d99fe18043df8e1f103238cc446813d02b105de44d8690823f2bbc0028af110f21fec55a80170a662bd44a785350bc2246c4818909120a0dd40728aed15c602ec38683dd0bba0f3453186c5001e2bcc57287630cee1f3c3ea80d30aa209bc13c81770bd2047c01b8a8b01e505de5728aed15d6056c5718af3084a171c46384950f9606ec42486dd03561a8c0a2863f08061b1c14988c10ee5005e5758795002d00ce576803908f21f2448d83c315c6086c0198c0507d20e2437c87b305f20d944228255116505062b88770827b2f340868562804b2bcc23c81ce802f00945758ae304e22b94002813d03b22bb45778497012a0eac00b8abd0616142c069883e802f2b9409e8025000a2b8c0078af303b20cbc4988aed14461b7404082ed0a16034c00b883e827b00940028af115de21e40078af317de2bac4cb872505da033e57180bb00850096572867715c600145788aef10f2009432c8aeb03ea260c1d38c4a804b2bac0678aed15ca2bc4577800515c6003c579891b0ff621e45f7817509ca09c405d876303ea312c4f8809502821fac28580250d8a02d431f81990cb900965768ae301a62f7c37d835f06d206144fe813d07da0fd41f186b5004a17f42e341418ec600140fa84e515de003c5798af110f22fbc48d84c30d8a298c28580d30d6206144fe8141033202d20bac4e5000617a435b85c7118e1f2c0dd40cf89ca056c577800f15e6) (q (ReplayFast.packedGroup 6 0x1d6a050cae51402059455084d480d307d4575403d800a031c285803d0b362baa01ec0050a16031c050823f049a2b940178aef15e206140c484f310720e245768aeb09ca01a4443840d007a24ba034c0a1000a2cfc61f809515d613940ad850b018e08fc1268ae5005e06140c484f310720e245768a0115de095c0c680fb15e2005c492849300ea01a426888b102ba074201ecb19079a00f2050c1f515d5026650080c70a16286c57887c90fce249413281f50b362b64457808d031225a457984f30b6e09542d9876c805f00bc3ca8aea80d313940ad81f5160e099450087e70b362b64046818912aa125404c841d0f961c0451f86fa805f00bc5768ae5140201a43f38af1002e2494002850b018e2bac13281f5160e166c56c808d187e197c2a181890132025431486fb0f96292451f870081072bb43f388d080d314340178aed0fce2bc400280c715de020c57983b515d609940fa84e515b21e642ab840d011a08fc25981890df6095c45884f31476291c034408395de0014063850d005e2bb45388aeb04ca07d43cc8557011a08fc5728189093e030c1c786fa805f0014575826503ea020c5778af1000a005c0178aeb01361fec0fa8b07143615bc0c68185031202a40b98aeb013609940fa8b0715ca028457986f50312061428684f315d6139458c40a993c62f0c2db85b30baa101428584f309d1020e2858244805f0014575826503ea020c5778af1002e24940028aeb03ea099461f809501361fec272815b17fe2c1c4f8818d02e606140c48ae5005e02b4002817315d6026c556850d15ca2bbc5788017124a07d41328c3f012a21e403a89f113f602a2056c00515d6026c556850d031206140fa8af3076a1bea017c099015a2bcc0ba850b15e600140fa8b070ff602640638265047e29bc01740838a160912017c4e503ea12cc5788017124a21e403a89c509e61bec04182f11132292c5208b5b005e2b12056c7fb15ca1f3c04c8af110f219144fd8a57175e017429b8a1d0f96023c39140a994e200140b98ae50c8a06240c2818d09ca07d413280c709e61bec11f8a6f16320f340de8633138a297c2d287ee8137099428580c70136166c046818909e9029624d86470e61028650d87fb126e1d5c1c5850d0489026e2858265011a086a04cc3cd076a028204bc94514e9024624482cb161102360c281fd0489005e285801680bb24243b58706809328043f88540802f001400b8ae304d602e4024800515c617245728aef011a2bc400b805d10f2025c57687f1017209ac0c78a01031606340c281890c0a2a845548aeb03ea24d45378165012213cc12a40918312061457180b90122039c1cc84f305b20e02024c5290092091204bc005002e2b8c05c826b012e005c0228ae3030a20fa04bc52900920912049ca6312922b543d2409195c609ac2c78a7905fe121a047cae509f21da429786a0811b142c0028ae3002e02e4046405d95c609ac05c808f0a520244122404983fa2b8c026826b01720e6402484f300ba163c0738a8481232b8c0248826811f06240c28ae304d602e4413839909e6090c1bd80e70b1d023657584e703ea01ac50840178a16005a03acaf111aa1602036c95900832b943228a710dee010200bc00515c602e413580170316155c5754017800a2b8c05c826b00ea005c50d8aef000a2b8c2e48ae5017206340c2818900da06240c2818d14362bc457180b904d6172457286f5150213cc309857f14022bb43f0804b048501b60468189030a13cc036408d95e6063c49b8a9115da0e2c09884f480eb155c575406d937e2c642728aea8097093c57887c915c602e42ad876705fe144c4d28ac5009e0254066806d0235005e00b800515c609ac05c818b0aae2baa00bc00515c602e413580170aae2baa00bc185031213cc00b804b15e6001457180b90c260634577801702ae09ac2e48ae515d607d45378c4b13e20254041807515d613941da8a4b1482291c4f188c70c5205343e5806680eb02340028ae304d62bac27281f502b62ffc577801702ae172457280b914de27c4625809509ce26141498af1126a0ed43098189030a0634531808f14021b7403a891b02ea0e2410d80b5062a0a3a047caeb03ea312c272815b076a02e4309815704d615fc47388c70c52053405487cb00061b1c3b3408d95da01a45008a3b147e2552041c3b515e223642d287330b7213a4373407590f62baa034cae515da280457880470e92227c41883751571012e0028ae30172184c0c4818515de172457280c3127e27ec4aa8aad10f62baa020cae5067a27ec0a34017800a2b8c05c826b002e155c57540338d0e00cc1944017800a2b8c00b893515d500d6614850100671af453d40178312061400b8af3045a13cc1da83f915d5005e0028ae3017209ac00b855715d5005e57184e7000a2b8c00b800503121ec44fb818d15c6172457289fb15de29c4322826b04ae093c125822d037a2bac62589f102b613941fc80910e7a02ac0af842107ca025c04984d3138a089200bc93515d5003e57180b9072a048c2c7400983820712002caef15e200243c98005123e176c00b8879001e2bcc01a8005001e2bcc00b800915de176c019403595ea14cc559840f079a2bac38683dd15da177423082cd071228c43e587fb17e227644e38575025500ce1dd8af1156a012a004c01715d6) (ReplayFast.packedGroup 6 0x2bac6a580bd00d62f5424e857b1e1a39f4753818b1e6600047158b2318521dec37481550ffa2a644468e67075d028e2ee871e813f32241a08bcf01bd024e67e889c80532b94500800115ea027c0008af115de2bac57a8ae5000a06240638a01031a062c2bf88c70712024c531887d012e056c28a84d504722cfc50a8a1d0052210c41e804d0e3e02642a6402995ca00140c5800115ea344c35e818d0312031c5788a010afe231c1c4809315de298c43e8aeb012e14545ab8ef90ace15ec78686d9007e39f47538f3319fa282c6c68e2b0eee399c2c9877b0dd21e2c0998321022e1a2479587fd1532223418c889d0ef22f5406f8028813f2bcc322893f0a8e2bba04cc5dd1245013604c8ae48087056c5718043009a05bc0e8409b9cce358c5758cfd14162b8c645894706821de45ea80fd0051026646988d70a3a059204bcaf5047e07dc48a88c1114e18f41bb409395ca28040c6818b00022bd42bf8aef01023be450d8aef045a092c118824f04ae15ec786800115e22bac36c8cfd1416352c05e838915ea00fc4638e7d000a031c0c58f3315ca363435e8a1d1a2601ac5ea808d012627ac161805501320de2049caf1124a00146c68ae519fa282c0008aeb017a062c57a8d1300d62f540ad857b1e1a21f436c8a63071200fc73e80c71d4e28047998b3f031a38ac0b0809715e200146c68ae519fa282c0008aeb017a062c57a8d1300d62f5435e815b10fa298c1c480c714023ccc59f818505de269404d809300be22c425488110632227404f409395e22494002800115ea21f453180c7167e063467e8d8d0ab6024c472807309e22b7c235841b09da2a0a04dcaf5007e0584715857b1e1a2bc436c8e7d1d4e305c614877b0dd205543fe8a99111a399c014409786f2399c45885930ef61ba40aa87fd15322234014809311ca01cc22c83451062244448780970c310266420831b084d025e53b85c28127344c5058d2503a21bcc08787890b9902365758ea719fa2b946c68ae3191612345198bcf1c56058406f8c1718521dec37481550ffa2a644468e6700510206578887d14c6095c5728a010afe191449f87af16ae09441d08665154e0ae404785aa80e314740f1405d95420172024c945009101a67388b6c809315d42ff403d934a0d6a017c257049a051a00dc1690631005e12b824d0bd50006285800515d607d4132824502e62b940c6808d15de2bc40248aed013621e400b803d032e247c0178045018e0e2416184f304ba08fc5378381049e0e5c056801b0002200c2958a110ad6025403e84a115e603a43ec84e3132a128c10e8210803701a4017804915da0e241618005018e01145758265011a13cc1c08391072e07d4122817315ca29bc12e818d15de2bc404d8879002e00f40cb83b10c7e006c03e89f700e22a1c1498303099606e2034c017005e00f4577804915da2bac00281f501360994122817315ca0b0c022808d09e6031c537823f049e0e241c08397031a2bc443c891f00d223c404a85b3014205e449e89fb0dba2bcc040809300fa128422980e90a6202a43ec4093800a2bac0fa8265048a05cc57289fb15e61b740248aed071200bc16180c7008a0234279838114de2bbc578809b10f2005c01e819713ee01c414980a280d300bc0248aed07120b0c00280c7008a2bac132808d09e60e041c8839703ea08fc127824502e62b94537825d031a2bbc578809b10f2005c01e8197123e0d4456288d711a61f2c038830700fa01a40bc8639003623c400181bd13f61b74579808105da024c57281bd13f62bcc4ff8aed155a2aa458c85c509c62164351409381262c6426e84e301322bfa034caef002e2bc4002804915da2bac04d891f158a1f2c43c803d06a200bc16180c702e62b940c681f5160e011455e809711e20c541d8832f00d21b7404082ed00fa2e144fb40ad95ca17745408255098a12fc57987eb079a19144fd82fc8153087421f40a1957a025a04cc48503ce111200dcaed05860e2418a83b10946114c3ec801b010101c60b98ae5031a1e144fb8b8515e61614322872880d32b9431f86050d422a8455486a9011d01260028aeb04ca07d4285824502e6001401e8aef15d609940fa8b07031a01c4572804914021fc40348aa915e221e40c48185031e031c2798a6f04aa02842fb407195d607d41328071012a30fa038caeb031206142798ae503ea142c577803d031e005c04c815700e22c6204cc00515d607d45728b07007a005c0548179013102a60028189030a13cc57581f50a16031c017803d15e22bbc572818f04aa283404d8a01002e02a400a82d507821e1435d82ff158a0aa414b83710bbe168c06b40a995e20014572818f04aa09940638a6f047e06345008a11060e2c7c06b80470ac2257c56f406b9ac61de4059878c80d3062c0c68604807b142c00b8af1007a247c017800500d22bbc43c8aeb04ca01ac046824502f630fc4f889f7017e2b9404a830700be08fc53780a900d200140178aeb00d6099404680bf047e30fc12289f700be02544f884e502b62bbc00b8af1007a247c24983b50aee2c6429b84b300061f2c562854d1482235427889c5113102a65798a71093e27ec05480ad01620f3438885a50e661fba058caf314e22b944fd80a907f213a449f8ab7008102b65798a71158a238c3e58711079a11f2054caf31282)))) (q (q (ReplayFast.packedGroup 6 0x1e2c0998321022e1a2479587fd153222341b68755161d015e0058019065e2bb41618389018e2bc40008af515de21f45318b3f031a062c5728057136e2a043778a1b0f9207dc36586c9167a2a9c5198a6f06f22b8c18484650b5e1f6401d85ef000d015e00280c700022bac57a887d14c6062459f815b0926016c0a685dd02422cf44d4825d00ad019e27e894907122bac1538051084d001e57a887d15ca1994331844d0d6a13e40c9852f11fa1a8c2ba81090da617b42fc800680af0de402a824f0636026a00cc00115ea0014733801915d625242bd8f0d176e3a9c0058aed007e062c7998d8d1a26015a030c5531159014606385e902522a4c4ae806f0429008630c855d106100660058aed0712031c578800115ea2bbc43e8b3f031a00844db8a8114361f2436586c90bde11340288019006e019c49288e30ade2d1c4228ad503260bd2028c18500162bb4577802115e200044db81f715ea21f45408a5b14c62cf43778aa7018e26a436486cb0bde2cfc5758ae514de062c0c686630096286c22688af049e1f241c4815b00a20a54149819313ee23f402f856f042a1a14078810b082213ac17683150116074c17f8379137a0b7c105831e80a3031c5728a6315e221f45408b3d14de286c576838915d6014417f892506f22afc57189a50bd2018402f840310ae05fc03c80e30fed014657887c915022bac43e8ae50a4a12c442981d3012a13e431f82150d0a14bc20884eb06ae0274203404b95e21f2450d800115ea2a041c4887d15ca012c55c85af03aa119430185f303a613e4393852f000d00860058aed0712031c0008af115de2bac57a887d14c62cfc0c6818b15ca056c05b857b1e1a38ac0028ea700022bc45778aeb0db239f457a800b15da00fc70b818b1e6633f45058ae51b1a14546a580bd1cce00847338005018e00045788aef15d614540ad857b1e1a002c57683891d4e1b6457a887d14c639f401f818b1e6633f45058d8d12b201a409887ff15aa23b418c877917aa05842c9877b00a2358c6a58cfd063235546b58a0b0ef22f547158e1715ca06fc6928d13113a037c378801f1c3e0a2444680b480a3109405983e707be0142034cae513f619147338cfd1416001459f80c700022bc45778aeb0a2a352c05e8af5153a2a9c0ad800b15da0e2475386d910fa298c73e803f03163ccc0c4818d1b1a198c328808f118e025c6898257049e092c116825100d62f540b085930ef601a40f68ae3124a028c1f383df005901a67158e1715ca33f45058d4b017a2bac0358bd5164619144fd81bd0af63c346b186d9029a088427584df14ba2de400d888d0eaa227454c8b0f0b22387c0aa896700d1008677c80210dbe1ddc2c9877b0dd205543fe8a99111a2de45918bd51a2601aa05bc5351796148c5bf865f0bde07dc36e8ac30d0a231c0a68037004e00b414989f700b203ca010c00500022bc45778aeb1a9615ec7868e2b1d4e358c36c8e7d15ea002c576803f1c2e062c7998cfd1416363405b8a290ef235545ea8d6b02c22c8c2c9877b0dd205543fe8a99111a2de4010852c816f33f45058005018e00045788aef15d615ec786800b15da0e2475386d915ea21f45318e7d007e385c0c58f330312363404b80b3049e092c27584df14ba1ddc2c9877b0dd205543fe8a99111a2de45918bd506321de205ace7115323a142c88a0516c60552059caeb03122cfc04b822d0299028e21184250f96028a058c491108102b657a888f155a252437740579ac62bd449f8ef919fa282c6a580bd1c5639f470b8ae50126006c03580df17aa387c40c816116461404056402d95da00dc17a802d00ad02b641081388137058c213400b80162bc404d8aef00022bd4447818d03162b94567895114022ab42dd87f10afe0ccc59f8a15143a20f4535804d1356125a053c9451015026e005800115ea2bc44478ae5140206343f8818b155a18142bf88c7159e25442dd8333018e285450e809b04722bbc535804d15d62b8c28284fd06ca02b43e584270836029c08c40ad95e2246c38f89ab0bba1dca053c0950b71026e002818d15ca28040008af500160ccc578818b0fe215fc50a8a1d014e33f45058d13159e024c09f8aad0c0a0b8c579857b1e1a3be44a885bb1e6636345778a6b009a037c73e86bd1c5633f4505813f0e2a1ddc572862d15d601ac5ea8c1718521dec57189471916358c57a8a6315e2223c73387911162026c3d4888d0f6a11dc63c81550a2e1ff471088830369029e572869f0d02029c356830c80532a640a4401b99fa282c00d400b8fce2b940008af50052002c57980c315dd02a638b86d50d35016e57a81f71182116c453400b8052000457a8ae515de030c77c8af115d621f45008005031a062c2bf88c7018e2cfc67e8a0b1b1a286c50a8a1d1a26016c28284fd0a2a13540268093027e1de45ea800b106a210c41e80430dc21c8c2b085b3140d002e70a80051b1a062c0008d13001611c424e857b1e1a1af457886d91cfa3a9c7998e2b164630a43bd86e90f1604cc19081170d123cac3fe8a99111a1a1c06f808880b700045788aef15d62b94500818d03162bd42bf8a1b02b6344c58a86bd0052030c77c887d0db2298c4638189167e02a441a86e10ac22b5445388ed08360a9c188831b13ee230402d8684815338540028d8d001611c45728cfd1416) (q (ReplayFast.packedGroup 6 0x18467e8a0b000a031c005800115e22bbc5758d4b017a2bd443e8a630a2a0a8411e859f006e399c0328af100022bd45778a6310fa2bac00280c70016145411e80571c5600dc0178f3307122ab448a8377007e399c2cf824b049e0a8447688851d4e33f45058d4b017a358c36c857b1e1a39f45728d8d002200146c68ae519fa282c0008af115de031c0058aeb1a9602f457a8515006e00bc689806b17aa1f9c58a8a0107122ab411e891506f20bfc1bb803f1cce167c125824f04ae298c43e82a111da22147538a9d154e05842c9801f15d60014063800b047a24542cf82a10062034c0158c89009e006200fc2e90156106c0d888c7092225a4420833d0706168c5718235117e186a008c02700220a4c055841b03621244216842f14ba210409681070eee0e0c06586b50b2632245f183df0ef60d0463c878d1df211740118bd50dd2007c0a940278712031c1bc837702b600041a682e9069e034c4da82b3020a009c05880f880cb2bb4458804315da1f9c572808300022bd40618ef914022bc45758a6310fa23b45568ea7000a145436c857b1e1a39f46c680591396277c2f188e7086621b2030c1210a4618445e5853503ee2cbc5ff805d8bde2b0c46388771025010e000849300b60044021405999fa282c09b8e1508e22bb435e8e2b0eee164c3bd86e915d62b9479981551a261ff40358a9917aa0ebc446405780020114249805a80a322544498049963e25aa021c265124e0ba201bc1f1047900be2878090804f04140ad8027084a03241568491025d0066002826515e2002c0008af51b1a1f9c00c8ef90cb6147c495884d0f96231c20d402782b6171c04d84eb09be041a00ccd4b19fa282c05e8341139a2f54799857b1e1a39f45788ae51a262f3c06f881902761ba40aa87fd15320ac4446400b8032000457a8aef14c6002c5788aeb10fa0624249805b0041002e0008af500322bcc49f8aef15e200840fb89b71e1a00140008af515ca006457989fb0316063449f865f0a2a2bc45778aeb155a031c6a5800b15da0e247538a9d154e38ac531864505221c3c77b8d630db221f473e803f1c2e3ccc0c48cfd141636340fb8915045a230444288ed00da0ddc04b8a770ed202ac7338a29037e1ee42e387791aaa3494689877708822f546b5889d0b2609f4587801f0de21dec70f888d057619ac3748a991ce21a4c3fe8e850d3a1e3c0524021967e000457a8ae515e627ec0c5818d127e197c28a8af1018e298c32282910e1e21f44d48a6f04a200bc0de8a5f045628e42788a53039a16e200ccaef003200840058ae500022bd45318af115d602b45568b3f0312124c43e805b065e053450786cb0242253c27585dd15da0b0c06388b702b614d40c2818d004e08c41b5806713ee15a403e80a115be0c54229402780022bc457a887d155a14d45318aeb015a001459f81890926016c197814d141e1b2c55e8121129e2b5426f84eb0bba2bb41618389018e06140c6825d047e093c4ca87d90076009c1278af11236031c2498b3f031a26cc41e895f008622cc0508830804f113435a8293009215a2010c00115ea2b940058aef15e221f400c80ad15da0e24013893f1df200145568e2b0af63c3436c8e7d007e385c0c58f3319fa282c6c6802110661b7c3bb8d1301261bcc2e687791c3e2f543218e330a022f343bd8033111a11dc3c581330642045c3448f2b0ffa036c7428e671ce100860008af515ca002c5778af110fa00640568aed0712009c002818b155a06343fd87cf123638ac575815b0db2298c73e803f1c2e3ccc59f8cfd1416363401b8021118e124451481bf092a1de469289ff1a262f5404981611646173401a877b00ae08c427e836f06ca0dac02880590ff6000457a818d118e11340e48af110fa02b45768389004e253c55680c70a6a2bac53185dd141e105c3658ad50cc227dc22580a1128a2b7c2ba83150bfe00ec07740598d0a084c2e380950f9601d438081bb0a9a29f453b8a3d09e2271446988cb1601015e70b8e1f00022bd449f8ef915e20014056857b1e1a358c36c8e7d1b1a352c4b38033111a11dc0aa87fd01b63a147338e7080432b940058af115de006401b800115ea21f40568aed0712009c4a7818b155a06343fd87cf12362bac0ad8a63167e05342ee84eb141e2b5402b823109fa0d9402880850846028c04a87cb11b2234c46b80611366287402e808f1602147431f852f0041015e0008af500162bb401f8e2b000a00645788aef10fa031c572803715d609740568b3f029a137c275823f049e29743bb8cfd1416352c05e8389004e24fc77c818b0af63c346b186d91cfa385c7998d8d1a26024c00d806b01be2f5470f8b2312ce1404019877b111a11dc0aa87fd01b63a147338e70806f000457a887d015a2bb41c48027127e062c556818d0ff61f3c48d8aeb02b6298c0c48b3f03ee245411688c10c1e283c1498a7d14ee00dc0318065152500de2f484250b8e231c3e5844d10a6100c35a8869028a01c442240278ff62bac0ad800115ea2ab45318b3f031a062c1b38b7f0cbe2d6c34286dd029a2cfc0138aed006e00b414989f700b203aa00cc00b00320cbc57680051d4e00045788aef15d61b6457a8e7d007e385c0c58f3319fa282c6c68057129224fc5db8f0d1df215ec24988b717c6399c18c877917aa12742c9877b0dd2) (ReplayFast.packedGroup 6 0x2600280c70a2a00240fb82a115de00840008af5155a2b9400280030a2a00240fb8a391486031c1508aeb031a26a44fd864504ae06f457780c3071233f45058d4b017a0f340c586cb0d9217bc4f48d1300d604dc6c68bd50902058446386631e66056c125824f167e358c7158ea7153a2a9c786857b07ae0f4c5788e7d01021b640478e17005a006c2dc8b2304421d5404a8b0f0d0a227401a8e1f09d6137c4b3877b14ba1a1c4468a990b2205545b18a051d0a399c738400980120994575400980022bd40048a2d15dd0026572800115ea29843228005018e145400481a70482095c5778617067a2564578400980122b944fd800115ea29843228005155a031c28a8003079a2bac57780c30712002c0008af5155a2b9457780c307120014063851514c2000c1e686ff13f619141dc83b707ae0f4c0068ae502b617744fd8645031227dc4608af1094a29bc0368ae301821a1449280950b0100361228241002a03640f9891511ce066c0cf803115e2004c1bc8b9b14ca013c17f853c8017267400a8017031226a44608915015e0dda004c00904ca2baa004c00115ea00245168aee8013000c57289fb079a000457a8195076e0ee4530864512e6001406385150012000457a8a6100060f3457289fb032a0edc3228973018e14540c6818915d623044d48a6f11ce078c0de82f10f5a2bba004c24104ae078c00589db139200243d087ab050a0a2c19e8aed109e0c1c0278012801300243d38aee8017095c47381bd05e21eb4577400980822bba001c00515ca002c0018af300022bd449f89fb14c21914387852700122bac0638019003e07dc365888905422cbc00689790b2a0a0400e8ad4801b003420c827f0679007e57a893f0a462bc200cc00b00062bcc0008af514c2002400280c70a2a0a845788a81110e229a004c00300022bd45798a6115ca19142938019050200244fd893f00160014575801f03ee1b2c56a8889165e007200fc00315e6000457a8a61001224fc2918af0803b0cf443381a9119d0066004800315e62b94005800115ea24fc2ec81f70b2a17740028aeb04ca056c5ff82130d921b2c597805c80132bbc578800315e6000457a8ae5145a030c00280c70a2a2984005800915d6015c11e4015802e0902004c00500022bd428a800b018e0a840018af314c22b944fd893f0c8a0a443878aeb0b3e095c00b823713b627244808009109900463658866801f14542878be513ca19e4339888a801b143c28a8ac280070014005800115ea00344a48aeb002a003c1328af115ca24945778a6310fa0074578800115ea0034575801515de21f453180050016252400789250926056c1328ae500ae00442d186cb0b6623ec47680750426053400189c48023001457582650016031c578800115ea00344a4801515de21f45318057048e092c11e84fd0a0a03b479982c30712352c0088d551ac635ac36c8d8d19fa282c05e89cd17aa1d740078493116e15ec49f8ef91e1a25444a78bb71cfa2b941b0833d0bde15d473380191c2e0cbc24e8be3029a164c58784df0ef60db44ca888d0fb211dc01d878b021204cc4a283211d4e00a200ecaed0106007418385a30d9616cc47d88a700ea268446481f100850076578800115ea21f45318493000a09944a780c700162b941b0833d05e6016c123801984ae2bc40008af510fa124c0ad826500162b94500856101ba075c4af831d00e6106c56f400f892622dc0ad8265018e2b8c067826701aa003c494812505da13ac26f820503ce22ac1234015801a15ec7158cfd141600146a580bd1b1a00443ae89cd17aa058400a8aed01da2bbc0008af11ac61b6479980051b1a352c67e8a0b017a2bd400889cd17aa385c591893f1df225247868bb71cfa2b94689809301be387c01a89670ef600cc44684770f1604cc19081170d123cac3fe80db1d0a399c7384015800a031c0058aeb04ca000457a800d12922bc45728a010fce005428789c713b20a84120825715de298c43e890b11da178c21988b1026900560008af515e2005443e8aee802b1af467e8a0b000a002c57582651a9602f46c6800115ea2bc400680110eba27345ea81611c562b945db8d130126037c60b8c291e66358c3f3894902b615ec49f8ef91e1a25444a78e7d002a24945778a630db21354053877b1d4e1ba43c581330642045c3448f2b0ffa2a6444686870f8e00742d186cb0b6623ec30788ed00ea29f428f892b0f96171c2178018803b2b945db84d515e2249468980930fce28044a4894f06c20cf43c38575092a150c3968a1d003a013433580a30de210bc0b6401984fa104a00acaef1cce1af467e8a0b000a2bac6a580bd1b1a000457a8af1001a00443ae89cd17aa05847158ae5176e344c04980df182e30a473e86d90ef62b8c4a38c8b1e66358c4a4857b127e3be47868819111a11dc3c581330642045c3448f2b0ffa036c7428e710f8e31e426c8640802700f4174401199fa0c62006caf100162b940008af50022003400986ef10fa2bba009c00115e22bac00281f3165e09941838af502b62bbc531887d024214d43088bff00b90036008801500260034002800b0a2a0364575401195e2000457a8011150200640008af100220014063800b0a2a0a844db8aee8033165443e8aee80232bc40058ae500022bd40028aef14c621f4575826502b6))) (q (q (ReplayFast.packedGroup 6 0x15844af8ab0800f001c5728a0101ae05942b080a8800f17bc57a8af1150221f40568aed14662b8c1c4837905fe238c57283cd136e07dc53786cb14c600345788aed015a28cc1e689b707120de45718aeb15ca07dc4ee8a6f05fe2bc4576838915ea21f43778aa7136e2a0450d87c9061203fc25887d90076001a006caf30ad61c42005c00500022bd4001800915de2bc40568aeb079a298c540887d167a26dc0fb8265048a061406386ef154e2b944ee8a6f10e226a452d86c90d96286c3e485ef13a60084226866314022bb402580af13ee017c0068af10f92286c43e8a8114c615bc49281670b5e074c2f288a509f218fc005400d95c6003417f835d1092074c027831514aa0ea2006c00503ee2bac13282450226071c20a868480171c9c3154009801a000457a8af314c2000c1e680090022000457a800b0d961b242f740118a462bc2005caeb15e22b940068af313f6000c1e68009000a25540ad826500022bd453086450e1e002c249852303ee004444985950c222dfc3968bff02220a940a84011879a07dc365824508a2219a006c00b0926002400183cd15ca000457a83b316c22bbc5318aeb02b60484578841f10fa1f2c29a8bcb00262bb40008af515ca000c1e6800907662bbc5b0800b09262bac0ad8a630242107c3e58af110fa14d45e5801304ca148c0fb8bff0d0a184415283b9076e02fc043805f001a04c416380110712114c045821d04320052006c0010012000c1e68aef15ea002c5758af110fa1654132815b008a14846448ae3076e0ee40438ae507662d842498a630242107c3e585351796004c29181f70d0a2ffc30880bf1e663c3467e800d07123be40008af5007e00146c68a0b06821de45ea8e17093a017c36d82a500ee025457887cb0db239f457582651ac615ec249801105860cbc2298be30116087410c8d4b0eaa2c3c70f86430a021dec00a86d118f2153446a8bc90c0219ac34582530d0e223423b878b02660c8408b86891e561ff406d8e851ce6344c1fd401585862d0c1be84fd07220c0c23a8afe802721cc0244011872e1414205400b80022bd45778a6315d6002400183cd15ca00440008af515de298c5758003079a0024090815b15ca0ecc5b0800b15da28043f3865f12a619e4339841f11161f2c5e5887312d5004657982d1145a1e9c3cb8535179617bc00a400d95ea28b428189d117960cf2005c00115ea00fc00183b31e6615ec5b08aef14c62bac1e680090242056c00282651c563c3467e8a0b15ca36345788e7d0db221f429185950a6a2f2c0fb8013001617bc5ff8e1715c6322456189250682231c3bc841f1a262f543e58bcf02c22c8c39f8b0d01be30a470f877b1c662f34019888d00223a9c00b8af510fa14d45e585ef12b2003200bcef908ee1e2c0998321022e1a2479587fd01b63a147338e708023000436c8a990b22052c5028e851cce39c2006caf50022003200ac00115ea00140fb86cb165e219a009cae500060ecc00483cd00022bd436486cb0bde2b0c575815b04ca28044b5805112aa1f042ca86e50e76002c407807b15c50036281867915ea29842818673036d002600183cd15ca000457a80050a2a2a9c54e80c700122bbc5758013000a2bac132800115ea2ab4063851502b62bbc531800909263a9c7868003079a2b9401f83891466011416189eb10722b8c644805506f230d45788e7d015e0bfc36c895b11823ccc4d48a1114de09744ee824f060e017c21c8e670d0a177420484df11c6265457f800d14e600146c68d4b19fa282c05e8341139a2f546b18ae5000207bc6898993179e3be406f86690b261dec37481550ffa2a64446889105063882006c31f08da0032009caed0186280457983b307720edc578888715e2056c1328ae5124e15a406c88c1124a0634537896902ca20f438f80990e45003657982d10f4e1c42004caef000a33f40008af50a2a2ab4001800915e600342bd83b31df23a9c7868d8d15e239f436c8017000a36340008cfd00060024579800d15de0ecc572801517aa3ccc2bd8ef9002600645008e1680332bd401f8af10db239f47158aad1d4e2a7455385151e1a33f46c681611646399c2c9877b0dd205543fe8a99111a20645bc8e410342195458783190ea9004e0008af5007e000c0028aef15e22bac556851500122bcc1d98ae50db239f467e800d1e6615ec77c8ea71e1a282c6c68d1300d62f540b08e670b261dec37481550ffa2a644468819013e39f45778af10db2000457a8aad1d4e002477c8f0d000a14540018af307663ccc2bd803f1b1a2b9467e8a0b076e003457583cd00261b2c36485ef04ca031c3a78d1300d62f540b08aa7153a28e40fb8a110cc6399c2c9877b0dd205543fe8a99111a26a4127825d02b621f471584bb09d6137c52e808d16f22c8c70b8b15009a2b542dc85750bf61f7200bce6700b100565758cfd14162b94689806a802700140008aef15e22bd455685150db239f467e800300122bcc006857b07663be47538f0d1b1a00540008af515e22bbc00183cd110a00145758aad0a2a352c6b186d91cfa002457983b30af63be47538f0d19fa282c6c6803f001632241a087791aaa2f546b581611cce004a00ace6700b1004e7998cfd15ca164c3bd86e902aa1ff454c888d103201fc6898bce801b282c6a580bc8017056c13280d30a41) (ReplayFast.packedGroup 4 0x2bbc733887d0db22c546b18535000e1d746aa89cd0eee35ac5ea85930ef600345a58b0f1032223423b878b02660c8408b86891e561ff454c8ea706ca29ac55f400d95e22bbc36c8e7d1cce1af47158aeb000600140b98d4b001633fc50580bd1b1a000457a800912ea298c29180070eba1ddc2c9877b139a2f541e6887d11da0934615853f1df215ec0ad8f0d04ca27540f981f103023ccc0f285e9084200340b9824d185604340d7802511e60fd40648be8801b0ebc689800c801f2bb45ac8039071211e414a8052801b223423b878b02660c8408b86891e561ff406d8e85113a39c42e68088801700145758265000609340b989d5018e00345788aeb02b60014001817311be141427e800115ea25d40048265049a1f9c5008aef14c621f458a800f11da0f340058495130e109428481df034a09cc031838d01ed00365768039122a0e24086847901dd002e341867f0c2e0cf2004c00515d6099400185151179001e67f83188007000457a8aef14c6002400183cd15ca00145788a81136e21f457581f70d961b243778b3d14b60994063887114de277455382450016001c005800500022bd4001800915de2bc457583cd14c62a0443e8b3d136e07dc1328245030a031c57289dd14de1bbc4d486c90d9604c416182d915da011c50080d71162)) (q (ReplayFast.packedGroup 2 0x160028aeb04ca000c126817313aa07cc0008af512ea0024003849310b62bc446087db054e2bbc20d8a6310fa183a003c00515d60994001824d02e627540f980c70016003c5758003000a05cc6a5800b19fe282c05e800115ea25d40048af10a7e3be473e8e2b0af63c340c08f3311be031c1328d8d0d7a) (ReplayFast.packedGroup 1 0x2ba45708ae700022bd40028af3127e2984004800312ea148c578400580022bd40028949000625d457889b715dd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000008000004040001000000000000080085000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000008000004040001000000000000080085000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000008000004040001000000000000080085000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 84, 86, 91, 103, 156, 174, 182, 207, 235] 0x80000008000004040001000000000000080085000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
