import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf616c2581b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x87)) (.fork (leaf 0x12223c46889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbcd722e2)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x114a27)) (.fork (leaf 0xfe1dc2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1a233c48851)) (.fork (leaf 0x1021842e851) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b22844c889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021c437869) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xcbd9031e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21a433865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be35c678c7)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14622c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe65c5250)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1742a84d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11620c05803)) (.fork (leaf 0x16a2744a893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c64869)) (.fork (leaf 0xde1ac3382f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc4581300)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b23544c859)) (.fork (leaf 0xee19c31827) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3545a895)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61cc3583b) (leaf 0x148689288))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe05b924c)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe619c31843) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1422744c821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xae15429813) (leaf 0x123816)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d21a432829) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11a804)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15623c45883) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xecdd2254)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232462889)) (.fork (leaf 0xc21742d855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x72064)) (.fork (leaf 0x1a228448889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1da1b42682d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc0d7a2f2)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c6a859)) (.fork (leaf 0xee1bc34867) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c440871)) (.fork (leaf 0x15e2a4538a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1021e434839) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdd5b324a)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c69893)) (.fork (leaf 0xce19431823) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x122814)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21a433829) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc738e3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15226444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1298a2)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 16 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xbe16c2b81f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2644b893) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1101e9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc7d8830e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10d1df)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1622bc568ab)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021f43a83d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe2dbe37a)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ca19431825) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xda19426845)) (.fork (leaf 0x16629c51883) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xf21dc33857) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x124818)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da39452865)) (.fork (leaf 0x1d61ec35863) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb7d68236)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2744680d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x102159) (leaf 0xf05d9256)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 18 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19231c62889)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x5a034)) (.fork (leaf 0x14224446889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1b43282d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11d88a)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbe16c2b853)) (.fork (leaf 0x10e1a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdc5b124a)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e6354698c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1021c434851) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcdd94242)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ce39471863)) (.fork (leaf 0xe21a433849) (leaf 0x11862926c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x18628c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe75c738c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xc217c2d81f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12222408809)) (.fork (leaf 0x1aa2744c895) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d239464869)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc658523e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0xde19c23827) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3945a8a5)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12781e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea19431825) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x10f1ed)) (.fork (leaf 0x1ea1d432855) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd55a3246)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x139842))) (.fork (.fork (leaf 0x109147) (leaf 0xb5d64234)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10ea1b)) (.fork (leaf 0x1962ac45883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee5d53a8)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d234464889)) (.fork (leaf 0xba16c2a81d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2402803004003004)) (.fork (leaf 0x1a626c49883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xe21bc3384f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1bc33863) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17a2b44e88d)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1ec3985b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdf5b724c)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ba35469855)) (.fork (leaf 0xe61ac33863) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e61ec39853) (leaf 0x140850))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd1d9c244)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21a432829) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1101f7)) (.fork (leaf 0x13623445883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xeadce252)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c234467891)) (.fork (leaf 0x1be17c2b81f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x117197) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63b4758ab)) (.fork (leaf 0x10116f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc9d8c240)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023846f8d9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1722dc5a8b3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe45c124e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ca1d432825) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac678af)) (.fork (leaf 0xee1cc33837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xe21b43582d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf25dd256)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x5602c)) (.fork (leaf 0x16224447889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee3a473867)) (.fork (leaf 0xe21b42682d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbdd742e6)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ee35c63857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10813d) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d452825) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdbdb024a)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021842c821) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d893) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1021c437831) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x121892)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0xd219c32829) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac678cb)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14624c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe6dc6250)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23a472869)) (.fork (leaf 0xde1ac2782f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x11f80e)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ce19c31827) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2d4568a5)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe0dba24c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1c619c31823) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1622b41882d)) (.fork (leaf 0x14227448821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3945686d)) (.fork (leaf 0xf21d432855) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd45a1246)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da39471865)) (.fork (leaf 0x1d61b435863) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb4d62234)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15626c45883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xeddd4254)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232462889)) (.fork (leaf 0xba16c2a84d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2102202402803004)) (.fork (leaf 0x340580a012223846010) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10716d) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c64859)) (.fork (leaf 0xde1a433827) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1f63cc698b3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12681c)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1141d3)) (.fork (leaf 0xd619431823) (leaf 0x131832))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xda19416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61d439833) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd0d9a244)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1d21a433849) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1922a444809) (leaf 0x148860))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe9dcc252)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe17c2d81f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xda1341680d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x120810)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1141df)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac578ab)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021f42e83d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xe3dc024e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee3646b857)) (.fork (leaf 0xea1b432825) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1de3ac7386f)) (.fork (leaf 0xf21dc2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd7da8248)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb8d6a236)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x10f18d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xf15db256)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b232463889)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x6a054)) (.fork (leaf 0x1a224446889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1da1b43284d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbfd782ee)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219c31847) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x20238440861)) (.fork (leaf 0x1161a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e43a859) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdcdb224a)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635469853)) (.fork (leaf 0xe619c32863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021c428831) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xced96242)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d21c434867) (leaf 0x13783e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc728e3)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15224444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1de1bc3382f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc758723e)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ce1bc33827) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de39c578a7)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x104a07) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe25bd24e)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xca18c22825) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1722dc1c837)) (.fork (leaf 0x15629451883) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x102175) (leaf 0x141852))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd5da4346)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d2394628a5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb6d66234)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023f4768dd)) (.fork (leaf 0x15a2744688b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12b826)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d633c658c3)) (.fork (leaf 0xba16c2681d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13a2644a893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1bc35867) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xc357f2fc)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b235464859)) (.fork (leaf 0xde19c31827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17a2d44e895)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x144858))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xdfdb824c)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1aa34c4a855)) (.fork (leaf 0xd619c31823) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x620bc1682b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61cc31833) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d21e434865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb2d5e2ba)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1181f7)) (.fork (leaf 0x19623445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12a824)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e234467891)) (.fork (leaf 0x10aa13) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x13a2540e815)) (.fork (leaf 0x1722644a889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da3ac658ab)) (.fork (leaf 0x10a16f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xcad8e240)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13683c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc5b8b3)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1288a0)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x133836))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c6786f)) (.fork (leaf 0xfe1dc33857) (leaf 0x1428d4))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd9dac248)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xda1ac3282d) (leaf 0x125643274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x85)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12c8a8)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce33c63847)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x4f01e)) (.fork (leaf 0x14224447889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xe21b43284d) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbd5732e4)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee35c63897)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10213d) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2b452825) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c4778d1)) (.fork (leaf 0xee19c2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021842e821) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x104139) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22e44c889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021c437851) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x121812)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e639c728e3)) (.fork (leaf 0xd219c32849) (leaf 0x11762726c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c678c7)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x18622c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe65c5388)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e32c6388f)) (.fork (leaf 0xba1542681d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2744a893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d239c54869)) (.fork (leaf 0x1de1bc35867) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc4d82302)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c23746a89d)) (.fork (leaf 0xce18c23827) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee35c5b897)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe05b9370)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe619c31823) (leaf 0x107607262))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822844e891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3ac5686d)) (.fork (leaf 0xea1cc32855) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x123896)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb4561234)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x19623c45883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xed5d3254)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 17 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232462889)) (.fork (leaf 0xc21742d84d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x73066)) (.fork (leaf 0x1a22c448889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc157b2f4)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23646b859)) (.fork (leaf 0xde1a433847) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e440879)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1021e42c839) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdd5b3364)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xd619431843) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1422741081d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61d439863) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc214426811) (leaf 0x122894)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d21e434867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63cc758e3)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe95cb252)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c2344678c9)) (.fork (leaf 0xbe16c2781f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1101df)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x114621440))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1da3ac568ab)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021f43683d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3646b897)) (.fork (leaf 0xd219422825) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xea1942a845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3ac738af)) (.fork (leaf 0xf21dc33837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x124898)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca31452865)) (.fork (leaf 0x1d61ac3184b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb8569236)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xf0dda256)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a232463889)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x102131) (leaf 0x5b036)) (.fork (leaf 0x16224446889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee39c53867)) (.fork (leaf 0xda1942682d) (leaf 0x128649276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbf57723a)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1a433863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1b235c2c857)) (.fork (leaf 0x10f1a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021e43a869) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdc5b1360)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e635469893)) (.fork (leaf 0xd619c32863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2844e89b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021c434831) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xce595242)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21a433829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac728e3)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xc217c2b81f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239454869)) (.fork (leaf 0xde19c2782f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc6d8623e)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1151dd)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17e2dc578a7)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x102a03) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12789e)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ca1d432863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf61cc1d833)) (.fork (leaf 0x14e29451883) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1181ed)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd5da4246)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3a472865)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb6565234)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x110a1f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeedd63aa)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d236464889)) (.fork (leaf 0xfa1742d84d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x640a813024043084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc357f23c)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a899)) (.fork (leaf 0xde19c31847) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de33c5788f)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xdf5b736c)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1aa34c62855)) (.fork (leaf 0xd619c31843) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xee19c1b827)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e61ec39833) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd1d9c336)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1d21c434865) (leaf 0x138840))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb255d2b8)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1141f7)) (.fork (leaf 0x15623445883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xeb5cf252)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c234467851)) (.fork (leaf 0xfe17c2781f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xba1540e815)) (.fork (leaf 0x1722644b889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f63b47586b)) (.fork (leaf 0x108a0f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xca58d240)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846f8d1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x115623444))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x128820)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ca19422825) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xa213c2684b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de39c678af)) (.fork (leaf 0xee1cc2b837) (leaf 0x142854))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd95ab248)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xda1ac3284d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xba56d236)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12c828)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x10d1c7)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5702e)) (.fork (leaf 0x1a224447889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1b43284d) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d80a)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ee35c4b857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba16c2a853)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdbdb035e)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae35469893)) (.fork (leaf 0x10218428821) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762744d88b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1021c436831) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcd593242)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d21a433865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18624c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe6dc638a)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xc217c2d857) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x16a2744c895) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11f88e)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394568a5)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe0dba372)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1b432863) (leaf 0x132834))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844e821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfa1d432855) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd4da2246)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca38c52865)) (.fork (leaf 0x1d61b43584b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb5563234)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x19626c45883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee5d5254)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b234464889)) (.fork (leaf 0xfa1742d855) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x610a212422843084)) (.fork (leaf 0x1a625449883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xe21bc35867) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11e88c)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23646b859)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc4087f)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdedb624c)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1b235469895)) (.fork (leaf 0x1c61ac32863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x15a29416825)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61ec39863) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d639c718c3)) (.fork (leaf 0x1d21a433829) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb155b2b4)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x11e23445883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xea5cd252)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233c64851)) (.fork (leaf 0xbe15c2781f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63b4758cb)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x120890)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x116a2b)) (.fork (leaf 0x398370680ce18823026) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63ac5d8ab)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xe3dc037e)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be35c69857)) (.fork (leaf 0xea19422825) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xde19c27847)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xee1cc33857) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd85a9248)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb956b236)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf1ddc256)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x6d05a)) (.fork (leaf 0x16228448889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1b42682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xd219c31827) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd219c32863)) (.fork (leaf 0x1171a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1021e43a839) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdcdb2362)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xce19431843) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13a2544681d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc214426849) (leaf 0xcf597242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21a433849) (leaf 0x1378be))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de3ac738e3)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x129822)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe17c2d857) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a815) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x10e1e9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc758730c)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1ce1dc33827) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee39c5b8a7)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021f43d875) (leaf 0x1458da))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ca19431845) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x20230440841)) (.fork (leaf 0x15629c51883) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x10c175) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd65a5348)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da39462865)) (.fork (leaf 0x1d61bc3582b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11b806)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023f4768bd)) (.fork (leaf 0x15a2744888d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x12b8a6)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2644a893) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c72869)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xc3d802fe)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1ce1bc33863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba3544e895)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xdfdb836e)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba35462855)) (.fork (leaf 0x1c61ac33863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61cc29833) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd2d9e33a)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d21a432849) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb355f2bc)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x13623c45883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12a8a4)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e234467851)) (.fork (leaf 0x1021842f851) (leaf 0x130830))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722844c889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1021c43786d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcb58f240)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023846e8a1)) (.fork (leaf 0xe21a433865) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3946a8c5)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x12622c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe5dc4250)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de33c5786f)) (.fork (leaf 0xfe1dc33837) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12581a)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1b43582d) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbc5712e0)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7)) (.fork (leaf 0x11018f) (leaf 0x14b866))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf3de0258)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x272c837c801121941b650180a1086e03b2835c84d141e10c42015069882a1012833ca070e2e2a6c38a506586e24022831c6950e29418638d867b0df93bc67789008a0bf03c4501505d9a0e200c684505b99d2405c675505997ba1a0c5ef505783a2281a82aca0301da3adc079505391be23848054ec186523b041984f7d940a1bf454c86faa0672d445a9902d8c5e2822817cbcf202a2f4281ecbed17de40e681c86a10d46282c0aa8a12a073281c0a8815314161a94509503597ba295c5ef50319812302c81fc17f031628143638a06a08b2fec80e8bfca0a32ef45dd8a531729413e8278bab1771413e827905120762df48248b6f208a2d7c8208b4f207e40c481a9039207a40bc8168e931d222b7a816d02d15d940be8178afaa07b40f45825039a0722c4a81ad035164540c68188b32a07f40fc5a05051a0764124823904120862e445c98b7f17022dec5b58b6d16c22d6c5a48b3b20a240dc8198b1b163a2c5c5858f7d161141465958b2501d6280a827d03b2092411c5d28ba7172a41345c68b7b16da2d645a88a3d16a541365ca8b7f14962e02825d04b160e4044584504ba0662c2a81dcb7120362dca824d047208a2d72823d047209240ec81b9033165a2cbc5938b1b163a2c5c5858f7b161141268218b3ca08f41045a55045a08a410c81f8b3ea08b41045a65043966a406459b50419686404c5a2503fa06240ec5985031a06a40c45905035a07240d45885039a07a40e4581503da07a40fc7488e8f15b940fe8168aeaa07b40bc57c503ba06240dc58f5031a06a40c45875035a07240d45805039a07240ec7478e8d15b540ee8168ae8a07340bc57b5037a06240cc5865031a06a40c457f5035a06a40dc7468e8b15b140de8168ae6a06b40bc57a5033a0622bf481990351d123a1c56a5035a05a2b8a819d02f15e140c681890331d163a2456b5033a05a2b92818caf3205f27fc577502d93f62b82815c009152e002a814c009152a002a813c0091526002a812c0091522002a811c009151a002a810c00914de002a80fc005145e001a80ec005145a001a80dc0051456001a80cc0051452001a80bc001144e000a80ac001144a000a809c0011446000a808c0011442000a807ca0113fa286a806c9ff13f62862805c9fd1402285a804c9fb13fe2852803c9f7001540164fa800aa00727cc005500193de002a7ffc9ed00153ff64ef800a9ff726240054ff9930e002a7fbc98500153fd64c1800a9fe722fc0054ff1917a002a7f7c8bb00153fb645c800a9fd7206c0034fe99032001a7f3c817000d3f9640a80069fc7204c0034fe19022001a7efc80f000d3f7640680069fb7202c0034fd99012001a7ebc7e100053f563ef80029fa71f740014fd18fb6000a7e7c7d900053f363eb80029f971f540054fc98fa6002a7e3c6bb000d3f1635c80069f871adc0034fc18d6a001a7dfc6b3000d3ef635880069f771abc0034fb98d5a001a7dbc67100053ed633780029f6719b40014fb18cd6000a7d7c643000d3eb632080069f5718fc0034fa98c7a001a7d3c63b000d3e9630c80029f47185c0014fa18c26001a7cfc611000d3e7630780069f3718340034f998c16001a7cbc609000d3e5630380069f2718140034f918c06001a7c7c601000d3e362f480029f17179c0014f898bca000a7c3c5e300053e162f080029f07177c0014f818bba000a7bfc5db00053df62ec80029ef7175c0014f79800e17540024f77800e174c0024f75800e17440024f73800e173c0024f71800e17340024f6f800e172c0024f6d800617240004f6b8006171c0004f69800617140004f678006170c0004f65800617040004f63800616fc0004f618b7600227afc5b900113d762da80089eb716cc0044f598b6200227abc5af00113d562c980089ea716440044f518b1e00227a7c58d00113d362c580089e9715340044f498a9600227a3c54900113d162a380089e8715140044f418a86002279fc54100113cf629f80089e77111c0044f39888a002279bc44300113cd622080089e6710fc0044f3185f60012797c2f900093cb617b80049e570bd40024f2985e60012793c2f100093c9617780049e470bb40024f2185d6001278fc2bf00013c7615e80009e370aec0004f198572000278bc2b700013c5615980089e270ac40044f11855e0022787c2ad00113c3615580089e170aa40044f09854e0022783c16900093c160b380049e0705940024f0182c6001277fc16100093bf60af80049df705740024ef982b6001277bc15900093bd60ab80049de704a40004ef1824e0002777c12500013bb609180009dd704840004ee9823e0002773c11d00013b9608d80009dc704640004ee1816e001276fc0b500093b7605980049db702c40024ed9815e001276bc0ad00093b5605580049da702a40024ed1814e0012767c0a500093b3603b80009d9701d40004ec980e60002763c07100093b1603780049d8701b40024ec180d6001275fc06900093af603380049d7701940024eb980c6001275bc06100093ad602f80049d6700a40004eb1804e0002757c02500013ab60028023000d3aae0028021000d3aa6002801f000d3a9e002801d000d3a96002801b000d3a8e0028019000d3a86000801700053a7e000801500053a76000801300053a6e000801100053a66000800f00053a5e000800d0005) (ReplayFast.packedGroup 6 0x429c5f390af216e410e8188c12a14f429c8219041176e48bc84e8ba2a0872f248208bab176541069178b9f173a4134918d099170948be84c909b1715426684c922f24624104821922d209548c68198b56a45f485c5b3522d94062c948d58b26a457336c8108cdca453345480f8d16a44f348c692830f141d488e5018dcb08723722912d2252446284471589651c5948965028e2b0a2238b2911ce2b0a1a38b289bd1371caa46fc7295137a26e284284ace75205239da910ce7d205639fa84ed09b171e427490b904916d5426e84d922120664252910d21716d14176684905d14260b94683521f8446282a90eca09135e1a043ac521b828a077c0ec5219940e078c02390eca42f2d848ae8b62a42b2eec5de86650cc2403a909cd531aca359c6ac8d5b1a9a2a0c6a25211940e074477b81d4a41f403c906d01b2019482e4d78739133d48262f786fea40f1a543895205821a40328ffd017060e47fa901c83323e948064f08961129947fe16282c0a3fb254c562894ca3f7189c3b151f98ebe28228fbce0f09b638428fac839201d47ce46591f192be25428f7d1c123cd47b65088fe91fc223e28f5c84b0c46186a8f4d1ad104d479e4109142a3cb28244d8875aa3c7383c2668e10a3c3281c3888fb91f42403a8efca0d23b62b1c43451dd942223ec55f88fca3b7218450651d98eae28227dcca0723263ee438851d786b20d4480651d5992632543ce8a08a3a708140d551d1932e2b1c4cf506586da41928e7c22d141547364a68ab512a9472e4e588d5132d47261e08f25078d471e17184b0a38b2334467900aa3871be450251c1883a283a8dfc9bb141146f650780d30866101a8dcc3311d822844243847f1e5e46e28ddc9ad118626828dccf01201946de50780d30b4e101a8dacf23201946ce868900d006e039a8d8c20d031e169c1498264a35f053411151ad903a207c80551ab8bf6015450351a98986131480651a78182031480451a589f213fc50e51a3941a219c55f8868a343218c506519f91ee28428cec95f12c628441678328a337383c48f8e10a33343741e19197913a22848075195826e442a8c9c70d140d464650884c5026e120a8c7ca11098a04dc242508d941a3f8c43190752119463650982db0986462e25d8a59096946265058147047208928c3c2db07c20f0a8c2cc93047e32528c1c6670cd2287a8c0ce5b0b12397289bce531caa44dc4d98a0ca2ef147c8bb517f91322254807517da23a265a8bdc8d911ae402a8bccc4518b545de1718342a2eb03d4501517390d62832895c9c3225545c626e8a1ca2df281c88d8a5921d945b671f90251c8145ae5348266a2d3280c14980f6a2cf36741eb8d9ea2cb383c70889211246403a8b1c0f7140545865018a3f01e1457e5078407150e100a8aec0a31405456e6bb8d88a2b337548118dd6a2a3397c8a8515794060a5c0785155941e0dbc20151538f0a282a813d0271cd145468138e66a2834504506514f8d7e1a6c87b514d938a26fc50f514b9226284a8a4ca13121e2b4448951478d9e27944a9512fa25e282a8a2c6cb2239450e2028a0ea2830e4c5398394a27f25e44a7513d92a22b4c4a7513b8e3a1c8450f51399c1e131c70851379ca615a472a513590622a6c41750279cc6409c732513390a2414a898c74f0e9a402a897c9cd0d3e1df288ec851223944b64f189f8a257272450f51298e961d24805512795121012892c9e711aa2552891cfa5201544861088264a23f1b144ab511d909e402a88dc1db140d3eae7d58fbf201d44663868ab10e1d445e2018a0ea22b200c5095113880e283a888c7bf1411443e3729066a21b27044e38a1ea217120c5398484a213324c11a8c94a20f0d6c20550dfa1be2832882ca1321ca41c2881c4b714f212e2880cfd5201543fe14b826ea1fb0c1417f9008a1f7284423f84871e02130c80650db8622436a87cc5210a461c3286cc07f21b226c450650f7a02a1d0c33b8672a1eb053c25850f38e8626c44cc50f1a02a19dc3658672a1df0f541e8900ca1db075450350eb8f761f0450f50e990562b0c41750e7936226d41c750e591b6237480550e38e862aec80588db1341437644590dca1c30de41bd9008a1bf3f8c43390dd911e403a86dc309201143660408758a1af026c11150d58d36237433950d3940e1c5c5568710a1a303ec07e900ca19f210c423900aa19b0ddc1ba9008a197282c1168a5b0451432681c877b0136161c1114fe3941a218c7f18866a18f283c83490c586d20d948045069941e0c2c83450c3868a0d2c80650c19d0a3a5282dd05b19e942fe82d8cf2a17b416c67850bba0b633ba85cd05b19d941168228c06a16f411460250b5a08a300a859d045180142c68228bfea07b40f45fc50afa07a2fda856d03d17e942ae81e8bf2a15340f45f8502fa05e2f6a853d02f17b142968178bd6a14740bc5ea50a1a05e2f4a84fd04f1795427681d8b7aa13740ec5bc5099a0762dda84bd03b16e942568238b58a08341045a45093a0822d1a821d043167540de8218b38a0972cac8259037163942468258b18a11f2804402508d93fa1fba845ca010d4d42264fe8686a10f28042fe508593fa17ca841c9ff05cd42064fd813aa0ff27ec043507d93fe016283dc9ff00ad41e64fd803ea0ef107c507507585a61fb45085073936218b43b150719426)) (q (ReplayFast.packedGroup 6 0x42f666390bca457330c85d50b9a6de42e49158cc124e23342915d22b19bd4dbe655936d992e4dae640936998d64d9e62c93659886428661790a9a062306a858cbc1242d40c69129031216242a45f08bbf214140c68188c0ca44b2eb484acb83172d425e58b9096a4432c5484b50c1a182488484a8e7aa443488474150c1a182489484a8e78a44b4884740516da2da38f49128e32a2db45b4723522da45a38ec9128e30a45b45b47225091a12238e49128e2ea12345b47215037a06e488c6e95037a2b2377a849d09324463742849d1591bb940ce81992231b9940ce8ac8dd8a147428c819905d1a2540ce9148d20a147489c69750aba156428c82e8d10a14748a468f50aba44e34b2856d0ad2156417468750aba4523472856d2271a5542d685a90ad20ba3432856d2291a3542d69138d28a0b7416c85a927119b142d69158ce6a17f42fc85a927119ad42d69158ce4a17b42f485a927119a942d69158ce2a17742ec85a927119a542d69158ce0a16742cc85a90a517ca42b2859d0311821485e90b90b32156428c5f15217a062303a84bd097242e40cc8499037212248b29b1c68514114d8622f8a1308ae2324508535f91a619e43a192caa6bb36fc83b8dbca6b710e450151b5a02e0cc476091b505814d6680a8185029204aa903ca070e36481a9abca0f06e610c49245355941e10549265261935e28444da89b124c2121a9a9d01508a204c40955209940a1c7c904524b935e492a8f5d01323d54d464e78a0b139627448d78a12a3a7281401c91d2a69f404c04f8078a32b28442629194a69b404c03f836100f144b680a8183029604aa815d02b22594d2e4ad896d12a141868308a04a1ab405486a5349878e29e41e45347879629041e253458cae2a7c32e534384ce2984135534194121d84550875ea67f4074262814503be04dc0b55161a2c245d2885d10b1421453e46e914ea67b406c05c533b8e22281a99cc4b114254cde3c18a0aa66b1dfc50553338eba2822998c75b14114cbe3b08a08a65b1e04505532b8e26281a994c715140d4c9e37f8a04a64b0e3c5065323a02e1f8a812d02513154c8647c8a10a63f245c509531d9222284a98dc90d14254c6648a8a12a05340a42db5317881a283a98ac40b141d4c4e2048a0ea62321a4506530f90ca2832986d03914021aa2985d01705814c268ae8a010c6d4c1e4338a0ca60b406430a530388fe2842980d01502554bfe1c68a0ca5fb0e4450652fb872e283297cd02308914bde1ca8a0ca5eb407435e52f3a02601e2978d01100554bbe0eb8a06a5db407c17e52eb890e2842974c47d14214b9e2418a10a5cb120450852e3890a2842970c4b314254b7e25d8a12a5bb12e450952db896e284a96cd01d02d54b5e0e98a06a5ab06d450252d3835e2812968c1ab14094b3e0d88a04a59b06cc502508ba072422a965d0150ce54b261138a0aa58f08a450552c5844a282a810d02105694b0e1158a0aa58323f450852bf8dea281295ec6fd14094aee37b8a04a57323fc50852b7a05227c295ac75914114ace47a8a10a56303bc50152af81da280a956d0130c3548c681585bca08313242678a1ca14b42948208bc520a22f1c5018bab175e2e649188b7f01aa2e02820cbab20814aae1498270a2ff36748bf8d9ea553282431689b10d061d62953c1ad14094a964e6874723a14a8e50985831426053c8e352a181a20334804529f8f6a18b432c529d8e62437294dca070286077c88d529994060a7c02680eca52f30fc3918c40a52b0d6c8778398a52703cc5015063940e1c6c83152919136227c50f522da45a2ca2820d041176544de89b8e58a51f44dc72b5033a0662d5290bd21716c94a3601c8ec706554a2e185830f12f2252a944ca0b01420a7c90f5287941218ac94152858e1e281a941ca090f161d72895c95b12c244aa940ce3512ea38da93fcd59069a356a93ecc930f1e325293dca090f1219ec3b052799b3a22446cf5277a0aa4032794c3291e520caa93ac72b040a403c939d01f201949c66679239199949be6508ca3192632546438a6d18fd49b63be8a0aa4d7283c2018a49081949a64be85231425499e0a784b8a4cb0cc4519832ca4c70b3c1c75261859e283292fca0b0b06026490f51aba356280a92ec45108ba1194508925b92be47f292cca0d21de495e506835b082a0e5a92aca09133a1da43ae525383b2281a928c14d0296282c3e58a06a49f26ac4d38a1ea49b0d6c204524b942226c44da8a0d059e11fa924c40914fa100a923c979235a252a922c88d1112287a921ca110596130c24152419416028491fc583243d48f6292817309ed48ee36586d1201548e614e8a02a46f09dc1335235843608648045233940e1a7c8c9504b87da2244506509f8dbe1b84805504d896a284a8e3c52b238d40ee80885eaa0931b6c36a900aa08f2844260910aa09f28243b08aa90eb9426e50489af213b19e43ac502f9de63c74804503d94161a5c3c4877ea08b280c82f8a4101ed40d61e983cf143948be9179035208a40f48538beb205e427484d904f208e412481d8bcb179a413484f8b81177a19245a9509f96b22db484f8b7f17762d840748a02a13f2dec5b48b79171e2e845d58bb4a137426c5c4909f20a22e7284ed09f20a242745d08bb7209e2f3281ad031182948be6148c27245e305c81a8c18a45f) (q (ReplayFast.packedGroup 6 0x20b2a68c6772015533e13b816f04d145267dd8fc7229152ee50487892975533661f87251881532e5098e0122724e947038e17291953264e585871425522e260948aa98f324c3cc8c94a98b09ec13a8a1ca9872674569899aa9833e4c9945497a73a4fa49cf8db52742424ca4b54ad8f0e52b2a5bd4b7142552fe2188a02a97b1a0450254bb941209f413b91f90cf62812a5cd2cb201552de170918aa96b3f048fc54afa95e280aa59c2990a5248c2a58d00b0cea4b2aa57c297255d52b63c68a1ea95736546d351e180f64bca7cacf731ede3e548f054a999ee515467c54a7852e52960c48264a8270144a0954a3941e032420e9143061a0c1c91a512185264482a50cf3f1439527e20c9142a93b4aec7cc92bca937256c4b08a1ea93348ec4a65497a74a37a4a4694959bee524e7038e16a92320044b88830a097412c806548f9c6a14b471b548da6e2488c8139373216e4544852548b897e2872a44c78b201d51cea398a12a90f0a6450e54858526280aa41ca0f262629fc8a154818d7e1b0c805547f98e2321aa3ed479158251ee2fb8979105951e62fb8979105551de31292aca8eb19ec95a5473897e146c96e54718c424ab2a37ca0f01921064989546d84ca297c135546b94161a4c3c49336a8d33f1c7de9336a8cf18b43df8654a8cb1b1436e92371409518e50180d3052e4a4aa30c7b92891517e5058583029e4a22a2eca0301a60a4c95751bf937a46fc506545ba56a3ea48fc5459907e20ec50f54578186031c8045455a0ea0b4450651f5a3ea1e643cd9454a3eb1e5c3cd879d0f3247d450f5455907a403aa29c96f12b22552a28c50100760ca2a27c5770b0a265a7f8cff11fea287aa26c21127f1512e172888507813fd67fa8ff9129d512636087aea88f28149698a5525a9511650682cd07a24beaa21ca051e524ffc9695441831e0644832543f8dae1b4c805543d82f24022a1dc7e70fee4c8aa1cc431017e103aa1bc82710563f6c8f0543588a2113c80454338db225e44a55431865629c4197542fa5823f948cf542d8cfe4cc2a15c7b30d9e1ebaa14ca0d0c564ccc7d79306a84f46fc2b1899ca7f303249fc542583d207bc8775423923624748075361a6c2112c22c8a11284326bc4cc541b8aa6506aa0fca0d14220b3c98192eb1e024962a0eca0b2586290c8e7541ba37e2662a0cc9cd1415505e506940727fe020c8a0541585864c2aa09c02f018e05c4978541185c24c2aa07c1372599503610b82152011502e01993faa8130b1c985540783be078c877540582924c02a01c46308c24022a00d2d114ba4a9a9ffc1df03c640329fec0d30862103a9fdc2cf0a160ca2931ca0d237e26bc5088a0d218a105493153f9852209dc0b78270a317462c50951bfa37e15a450853f7940a00e40f192cea4b71b3c92d53f5935a232c4cc53f38062063497853f186320c6c80453ef91a2234c80553ed8e7228229f5c8d11fa71ff49914fd79fae3f4c98d53e99b4e36a48b38d9127cf35ec6c053e59be2380a819cde51b8240ca9f1cda11b614f866bf8d92a7bf35fc6c753dd9aba35c29edcd351a9148a669a8d4ea45748ac91453d9993232b2818cc9919654d9e9b28c82a6df31b464150b998da3222850d0a118b542c68588c36a16b307461b50bba16230c282ecc1d186149c691392711abd489e913905d1a95489e91390bb216a42e467f5227a44e34da85dd36d21764dbc662536da6d64db4657536ba6d24dac64d5369a6ca4da46425365a6ca4d9c6375365a1424d9462e50a1a152428462350a9a16242a461950b1a16240c460f50fd9d323a5c808804f21fa00aa9ebd35b115d4f5680980c100fe083c03c520f86b220dc4208351241d49d639281fd24e94f4e3e8868ea7a31f4431c53cf916e22aa9e6c9810fe94f2e4c086aaa79327ac4ec53c793d624c29e2c9eb11654f0e4f585fea78327a449753bf93d21a229dec2a501194eee21e82e8a77310f408b53b7887a022a9dac43d00b94ece29d8514a76314ec02053af8b5a090a9d6c5ab0ad944de2d583f0a12b16ac14152258b56082a84cc5ab0111429e8539098a42f429c5d79217244a2f0a858d0a7216242545d8516da2da44da9bad16d26e94dc69b89374a757383470e53a99c1638729d3ce0d1c354e967058e1aa74737ac6fe53a19bd637ea9cfcdb9206d4e766cd8daca73736646d653999b3636aa9cbcd991b554e566bb8d8aa72735e46c453919aaa35a29c7cd571ad14e366aa8d6aa717355c6b55389a146350282dccb920b54e1e65d905aa70b32446525383991e32929c0cc91194d4dfe6318c78a6fb319463d522fa45e314a9bdd22f18a142665d790b0a14f429c84c8b86a14f2e0c5cd50c19cda4302852ce6b218142be7368e70a16f39ac7385379a6f230ea821d379187148be9bc922f187942ce8598c20a6f34de482190b7215e42948538be8a6f342cc6125377a166308a860ce6f2181409e7309026a26f394489b53759c9e44da947ce4d251d4dce725928ea2db38a48b653719c4e45b2916ce252459488e711922ca123388484850379b8e40da849cdc5212545666e191592446373a8acd1591bb549c66a3905da44e34ca851cd05214542ae68190aaa15b3404856522999fa42d2913d0b9244e48a467d905d1a1548a69148d18a44f489c693505b9996416a85fccc9217d) (ReplayFast.packedGroup 6 0x381c70b922326e645444f39592a12700cc0bd92a6a997283c862949ea743168c9fa539f941a4bfc5429324aabb40748075533941a26c483a5281941a45cc987548da91a4a04a99548d94224a0470493ab2b5252329aed28126ba55746a9938b22b64e5c9cf93a1299637dc6f490931b6a369c6ca8d85242635d2a9fd28126ba55746b38d751ac254faa47d48f185a281c5028c192a1242cc61a8c48a92f4a049ae955d292d57ee94094caabf34a04a46536ba6ba4e7a819d55d26ba40ca848d281212145669ae9158a6ef523c9bb522ba95248aa856d4a921595656a47959526d632ca855d4a921554e26a549388a087523c82155f7a91e42ca858d595291e42c29bcd48f26f1489ea4794a92b2a489a9b3d48f2b2a4d9a9b4d48f2b2a4da2938d595291e52a49388d70a1775654a4790baa6db523caca936cabeb5654a47936b19594286a479595214142a6a4795952151429ea479595214d4d96a47959526ca32229bfd37b26fd4df69bd937ca6e34a049b8516da50245b29bad28126e948b6940922ca4474a0491153a3aaba4e8aaf9d55d274157c69ae9092a06f4d746dd9036abdf55746f355edaaba37a2af5c6450c8e402aaf4c57f0a3a10d4150859b2461579e322864720a557960a69300abc7402483282e1078157860c181872011577e50682cf082a0d6c99255dd9426053c96155db84da294413755d9831e064480455d78dba491aaeac7410e72282c148959f14a209b2ae4d26f18ce31c2904ca05241217bc38f95c8aba71e6c3cc900eaba310b488b55cf8f16413a88ac2e522295736424884b201554f64e689ad2a79572e50180bf2525572655391c2a28328341ad90ef2281571e6ac920f1ab557160189430ab870f6c1f18a1cab830d2c01b832ea68716a44f29342ab7f0c1c1869008ab7b1d1c4e78996ab77281c4bc8f9528f549365078419249956e650589cd0d3e4cdaadbc9e5286556d65068419228149269248a0eab6728346be9167297d56c65058583029e4b12ad7ca0f0b4e41a2ad6c8c328464b02ad5c189052209b2ad4ce171c32466c7008e04ab4f0a4c05e826aab4b5654a4790a922f2428494b8c2cab470d1c1a48a1cab43281c148814f24a5567e39c87411416084c148826ea20f283c20c9106aa634a04704953127564dd4911959da04e4dcc8a89592ab37427c4a555998e762822acbc5a90b464742910c91f09ae284a917ca0f0616564620e9127a24e444a84bc7e9233d4deea47937b212e30ac82c9591245d425e821922ea0b3542460b555d9bc2238c6f1548f97ba523c5ee8bdf2aba4164504555d82722812a47ca1126c62f7a940d281142638dca47955cab2b565484b85f1244156565029221007a425aac9ce73218156468599378ab1f02f414b94ceaadf02f40bd956eab1b05f4ac5c51f09ed562694b8c18ab0f281c34987252651561613e94bd2569560e50780c9293d55b60bd956ca38f471c5095581925624a4807557f8a5a14844a7557d8312062c4a6540f83be503aabdd50d288a4032abcc9cd11aa268aabbc52d0a422552abac2db07a24d1a7efcfdf263155ce171842d079555c6805917b0d3a43c2ab7c04f2adb00bc978549fa93e283aab5c9cf298555a6816862d25ed559e4e78585079541d650690750c5a46828b9ca9f22e55596816862d2281558e7f38fe1261d556eaad8a9d28595586016804525e1557e29084f6aabb25e4503542d94121e24a16555b94121e2433f91f8aab3200448c55578a1a2842aaac50b0a1a281491d913caa9f0b1caa7555382f62812a58d00b20921a44a5855518f8a1efc134816f14093efe95a8fbf266551d650487bf28e9553e16f930aaa9b10944538a0caa9700cc9784f9f9f3e3e6c3295119a232281aaa4d1a92205478604991e09fbf3f7c98d55478f1e4142aa2d0350aca4beaaa1d33925ba0b6c782900caa83281c38d869320cd54fe6b994979b0e3654a4b553d9186266aa9dc5790ac154e604d93d4a94b0a44a52502b938e40aaa9bc71b201d54d61d0839f231554ce70493ab291a54c670b8e19227237fc702552f861a0c1ca6b552d8fca4c8aa95c359064d54a661f81f51881549e5098145098a440aa92cc930f223252a91d297185a4172a90c5072051547e0a292d8aa3b28243c5862b20a140a62b39028a97f360490bcd911b4541465049331154a4cca853d0a720a2485aa72ca0f01925394a5f9312aa3726bc50454bd84ee52f450455199a723532a8bcc3f0e5e3102a8ac67b2a271efc83955119292250c4cc550f9c1e24ac708550d941a020c1ea9140aa1724ec49a8998aa1330fc0f38c40aa0f36741f38d9eaa0b281480693ff2a0700d4a235501a936470aa7fcf9d238553f62c182e307822a2c1e654b1a0a652c2a7dd4c90af2530aa7cca13209a29dc96e54f79be63812a7aca0329e7028495754f1941228347d7862b23c9530685b90a4a467281c919869f298153be61f872b188153b62c28577298553ae6348c70a9d3281c505869326523f0c8a954e7940e282c34993371f864ca2a72c41d141d538e8128a1e9f53324c3c98c94a32f36748cb8d9e9f5f3ebc7d49306a05725dc81554e185c24ce2a6fc52d140d5376509857109824132a6dca13258a4b7426091a9097e08cc50e54d9862e0c4c80454d7841a083c80454d5851609a2a69c82b1582)))) (q (q (ReplayFast.packedGroup 6 0x266455e89a0a5ff283c1b695d0a9b7536c50552779406419421891c924ed5b76b6e8a10a37f26c44d791bf249649845088f0108e64bfc76f95feabdb284497392cd254e3afc8d45037a06e57b2af9d0372be542f685e90aca087410c62653a3a6f2313aaf6d5ed274552a6af68df8a15742aca5490a31a855cfe8558d3eae7b42ac69e55f19b6e57c2b78c0d72de15cee06a8a02a9bf25fca6f57398f8a2822b9bc0d51405550eaa18a12add73dc4b7556b39ed65aca867cf69219d5cd67b688df235a515499155adab5a2842aaac4fb2aa950a6a148a08a4c726c493157339416160c04c90cb1dc20f12aa7c31306ca553a837d06f142557761b78a0eaca75a8cb29566dad4659b29d0c5a9274153264e78a0b13965324aee540fa81e2812b98ca0f085a0c0498a54bd84ee09f4a5e92baaab7556c50455518f6a5542aa9c7b50f8a1efcaa98268a94729aca5154658db25192a25c58528955cbe27d850b0a1a281436791fca89b168ca2653eb909e4faa9f9c31127e5499e509857924cd5cb6b51856aaae33db4ab8572b906e475c420955cacef383c70891e32ced58f6270963caadb0314ab65563841e035c1b8934ea05722b481551739fc228347f391732ac55ca6227836d05c247fa791ca131e463cbc25957278e7a19dc36492caae4b566481f87a704c95c8e81689fb010941fe816907eae4351544fe87f0a16b4ddc85a571f9406025494956f994221434b7c56dfadbe282ab8ec29314155c6e4e589a0a2eb280c8ba8a4d25615c669ad8a03141e5c5e0699312ae2b283c0699482ae2726c44ce5711939e2672b87cf4114395c3622d845d20115c2e3a08998ae13032c97957078cee4ad2a30c7cb0e8e5182b82ca090c5a5c0e3df921cae0336d4af856ff91c243cab75d6eb14215bf60c396fb80a24bc2b7cc4bf25d55bde46589ad13415bd642289b12de71ce4ab556f181b24022b77c5f106515bb606480e6add7508c33f9320abfb28142f695fcadd319e496556e791aa565ab72d5a3066141c646a897120e15b8e80894d6adc31c7c99556df8526432a95bc9b7256d54865089521143a522c28192eaadbb4b9497596210a1a4aeaa9dc2112a755a4e504969325695a56b4a8a10adb710cc20756d981ae4bcab6bca030526034c2199292adab0a4450355719ed23d9439a9570ada7032c0679008ada3280c9498a3722e95b3e8e291cca6d74dacaf956cd9a6234e2b65d19b14255b26b5896b514395b1e85490a122f2542461556c594064a4c51c9162a2b3368caf7d5ef1b664562b61c9251c215b0661f81f718815afe501805322ad54de38f9536a53b30fc620951725395af67e2900ead772ef45dd810714055ae65088ded1be638249d59371204e564c8a893732b5356a491156b7a272459450956b59ab20d5c6ad56b3a38a1fa499156b19ab60d546ac50339ab22a0c6ad53e3a7c640cab57d19b1c0a5ab66f78df2accb281c0c49664ad57169450756a98dbe23644a556a7940a4b5451a92ccad4b1054506532da65a2aac99a56a3a37e2822b50ca13098a051ca7c569f8e6e18d4a38569d94060a4c949506f92e241bab4dc17702f64022b4cc9732d2f41244a556958d02257c8cf50cfa19e51dab49cab923b15a46a45810f022646a2b47cf2d20195a365058c7d24fa5a2e6438c9cad13284c29092db14f2597aa4ad5ed2929486e90d8a06ad0f3b7c9a4510983c606da8c2d18522122872793d3391e4e4b7293dca090f7e49eab42ca090f124142b3ec0312cf95a0e0188328a08303fc080904121a149be651926f18fa321ab40ca09136218ac8ec567f84da291c13251bb939646eab3ed009234e4bc2b3dc5f90d8659e62f6903a9f5354947d4900eacef134c50e51af9416160c8d75171819659ba8fbce0f1c2247dc8b856759926574c64a5673940a09dc969567183fe080c50e5621ac421a0c502566f813a4bcab1ec4c709be284c80689212c7959b64d89652a51b3ca4946900cacd7369cb34ce171b6a381caf89667abda37dab32c52520ad598e314900eacc3284c2909338acbf284c29092dcacbb135448f8a12acb74abc52292b0a56728240988135140a1ecc95a536394224d8c9595659a22a4d1ab2bc3c714ea0f1297eca0d25f628ec97e551b859a4032b29ca0d2ca60b3ca8d8a10acab408c50f5653941a108c97d531d94264c7c556931caca302841e3564f80924582b26c7b50c5a1952b25d58120324032b24c7411362268ab18d631140d591e80c964587c24032b21c7411411590601d92a6ac7f26c495a563da032403a7ddcfbb265558ee7958f2d24c958e650882cf23714bbe50392ef146e494ab1bd62928b558d60ff8203206958ce4bd9070ac4f589c5045631808e58be14f9056ac5b28240998131256a26bc508562b940a588496756298f661edc96956278e824872b12c137098a1222b11d05f1da24abab10c13926c62842b0fd61320aa58768e4900ca2473e2c7ea9122ac3735146b196199a624f6ab0bc5790b12267a888d11124395666acc8213141558564e68996ac27280c07d80972525584661f8c4103fa0814806560f886e583605083c0ac1726bc87382cf1421582616784fb0651581e9538efd25a558161648330ac0703fc0808a1cac03050498055ff9e624032afeca050d02257c95d50b39c024e949b890272bf6) (ReplayFast.packedGroup 6 0x520ac1fcf650bf260faa49d2232952524a7dbcec320196186c309753141e284c4b98fdf1f6e616c50695cd0db6265494598671fd63f64c16907723b62822c17d839305d6186c2d8feb1fb24a02a41ca0f2492450ca41935b061e44d2c2dca0f06b6616c20a8a0f30ce61847ed8a132626610c98a830f12e616a4b4c8fdf1eda1fe4b989864b0cf10c45015865a48e46b4380882cb0c74a8450158618e8a2822c2fc431140561762d485a31341616e50780d314056166b338e06ad07108cb4152b99422246c95c543d830250f2c2bd3db30ab4f6491558538be200f450253d5813e0d849ea5851807a1952c27ca05050e09cca0e82311e22403401c92d2a63b0f2452183ca9fb73f6c7f4931cb09b0b3c974584bb0724a5c50296112d765b1ac24cc9304723252acfc0c902de09dcacf5847847a319c64a8c712d15611614980d328d93fae7ee8feb2639590e0be82932b32169c069964304c9610e507931515024c4aad5c5a72b55610605f9314b07f46b4a69583d8af64a22b52d753108a5a9498a583bb05e60e65bf8b8101aa280ac1bcc73190e5eea7eccfd91fca4c72bd2c0a12f4960d6b9e8d50a3b718b48ed5833817e4c4ac18d009013e0f02c17cbab214d60b6507931714a24c529e8c6df25954c267d387711ffa4c244eb93d113b960ae084835325f160a675e8ec50659609e75d8eb506595d3e209974eb023025cc08582593621ce4a76555d87c22274aae58238b0653b48948a0aafe3280c14997f0b03b284480682cd21f558362c1960caa37546c877981d2019583e17185832c1d60861ea981f812e4d22c0ed1a925d9606e6ac91d71ab560666b292131ab2356cbde8d39106e59d4c0bd379193a32c2c0acd5930275cac6ad5393a0624f649bc922b2e7e34ec9c79213272560461f39348b01f157c2ac8266b01b0d74804580b9e064032c04c35f2ffd601e777921eb00b0f0454283c2b0073b7480657ebafd6265ac00d5b32bdd5ffe8779575078e025c80657fd867a0ce4196576da4525d129c9cd75272636149cb8d9526d6369cbb690b2aff746ac19d8826ac3b3b74b0e51759d8a45d2bfcca11026e13149745761a5065d82bfbc13126055fd68d5804f10595fce9928edb25f55fbe506862d2fdd42f60a69352a6f34de485e522ba6f248aa85fd379217d4e1e9bc9386a0b74de482d5227a6f2489a938d37924e15fc6501843106b602849a4905521dd5fbe50689b123415fb693a9284afd72aec4d057e9941a403487782c925ed5f9e8d7820d14155f9650890090262574abf1c58301320f12aaed55d2019574e50894352352442abf0d7e12ba61e24a0e57e1a01e574c3c5941cafbf23544b88954ae0f28243169706a3cf283c1b3841523cd5f761488264afb7034402692f0afb3280cbebc0a12d395f5634c935ead2f25e4b4b57d3a85e3f1c80757d187963b541e057cf8aee16144cf57cda0ca40249f89410af9710541ad840eaf9326c4422899aa92b34e46a99213271635d49c98d85272e36549b58da7274a5c04a4a95f8af8f19dcb1557c5919e5ba2ac9cd811b2e4e749b593a526e2409cac9915126e6488c70b8e072cce5c046d393e92f8749e46c654eb994249bc93e94eaaf835974910900ca9cf143447288e326055b8650385f72dc15296ae98a08ab5756ac52394a4a9d3282ca748aa329cd5efe61f873118815ef66ac88411ab55eee64f8c6726dd5ee66f68df2ac974884b2556bda93a5af495e57b78bee210441457b59bfe125c70057b39c2638548cd8def27c958f67078e11124658f2bd8d3032c43588450457af941218943a292b4af5b17dc38f933aacc7598c50657aba03e403ab25d65d2c953be65058293258e3be490f57a99df64b7a780cf0125d5598eb3190deaf4f5ce495a5751941a222cba857a58526487abd1cedd258d5986509814f2cc15e8604a96c4a8fb1d0c3a2900aa5eb19ec3c4871b25e93e567ca947caf3f1a7496555798e7255e2bced753132d5e6eb518563133d5e6628685111422257c5025797814210c41e05379997e5ce465e53a3a7464de4bca8c34a6f34de46265795987e31046168a6718555e4e6b797531ad958f6707963d1c215e46a6f978f92e2284abc6ca09135e4ad2bc5d3ef29715e265048741136218b4b1087b525695e1eb51854f133d49a6934851f26315e164658a10af0713ec1628328af0307940f08a1caeff0c3c8a1577d92aa2acc4a5577b941226c439c9050aef3280c2189054aeef284c8e3852b05c62a3c9705775882a0b3c7605707941226c43df87432e0d5dce37886f325695dc66508c9524fa1d445058c5718be5722bb7ce171b2a381c6d3976dae02599aba6ca0f06b610b4ba6576b983242d45028c4918965424615905caed337fc4858e00aecf032413b916aaecb0a4c501516ba2d609a2bb1d077260d5d3650783012e995d867df900eaebf281c8249192aebb368c6d292791b1a4f7abadc979223d5d66502871b0cfa4af2babca130d3e25cc98d5755807a40eaba9c373141d5d463f59280acf746b4b3d4fad9f5a194aba7c41b14395d3620a9316ae975734b595749819248baba3c1eb03e643baba2cd6124fe586a9c0c9ad215952664af9498a70b4e149c08c93192a322c63f8a6d18f95d0e50889af233d5d0650489af28b5428e74d8ea120ca0b7421683c0a15b)) (q (ReplayFast.packedGroup 6 0x13a4c6e98d72b3213b4c6784eb140641acc7194c32a225e4c277979131be2824c708a070c5a63acb9c87bf22d609a450592392ad62734509843131aa5f2c7f191a12b0e3dc4add85f7222a3f3484798d92326201c9988fb1277e58844799088ab0f2824a4493312c4223ccb5395ed2b0e63b2c75d8c709c613a4c6e98cf31ae280c27684eb20d6282431698e1140e5664a619511262263acc6b98c731ba633cacc8a0309da13ac83598df1412638431692b51f7e281ca2898e329865e44846979331ae0834c6384e309d26374c679599140613b4275906b31be2824c70862d2622639413c92b52c423efca2898e3298613bca6a97911396284c28b851d31ce13b4c6784eb140641acc6b9599318e138c27498dd2986272c509979314126384316931131ca091413c92b52c423efc50384ef29aa46ac2fb954b21ba431cbb192811d8223ccc3558e7a9a6639c47998e92a9a444c19883291e666144907819f291608fc96c58e99f3e63a2846c43131aa5f2c0508fe323424c1ca14945d11e6403c8d598a71f3e3f34415908d1fda40149e293d6b1d7282c3b489cd0eda284c87c843131aa5f2c2fb98eab1db406c80758eb9fc65d829e2d3c50fe54b660a392d8b1d3437443658e7b11a5284ba78429222561aec3592e6b1cb28243168a072986544427684ef09d65e448b598d9141617dcbb0843131aa5f2c7f158e39282251c4cc58e189d2138c27684ef09d6557cc4b8a133196282c106843131a1637e27184ed09de5b1cc6d58dd93622822c6dc4eb09da5664c648a0b25fe535ac6cd16b04d2282c91c876d2325632627484e309da13bc275958b2ba2632450958d7b19e631cbc984e909c613b427784eb28da099c91c9739141226c43168a0320d6529c1498a0714161ce4c6593112a22530c50984310eda43e42fb976131aa457c7f158d5aa9a4e4ac69c35b20d163468329116b137626c32c55d1aea65742c67c0d3140563367f18faf201d632e39c98c9939a530ac63ca0f318e13b4275988f1405631e0698a02b15300b4c5458c59f22194ac61d621259963064dc955ab17f20dc80758bd84e662ee1448268a9ab09cca6a56c780664bc419b832caf73459c6bd582997765aecc14900ca9831e2c3c494ad106a403a916c5f92ea95ece5098dff1c0a5eca9bacd912e02368cb3395ef1c0e37cc70b8e0526ea384c813922d29824dce9b99150abf709ccaed570f86520cb479a970eb0a33d04507974f143a3ccc889579389c613a4bc4979309da6144b9b84eb140641acaf389e52bf62664c47d88f141d57ee3d49850af275a8c4d69302b0a3282431687b50e8226c427484e309d6614498892b52f2609449ab8a02af2713b42718a0f0f6a18b44d884eb2f26553412891131512450abc9d4510caa3eacc29841506516146504862d0f6a1d044d884e309da4ad4507985128a25e4c37794672a9a4e4c501579389de138cbc492a70646283c276979314054e4e5079793886246dac25d1ab20f9619ec33984aa3034604bc98a132272387c85c936f193a4e4aa4ad79323025252ac9d1812b2552368c094a9291a57ecbdc5839b0ce60e4b6356b9a3025ae2859d181216562e68c0948caa634604a98553faf264604a9f535daf2646049ae55a5b0ce60e4ad25497a302525aafcd1812bf14f76bc993dcab2b60e4c339594a72b5e4c9ca515baf26456a858d83921614d9ec1c986726cd4da6c1c986726d149c6c1c979330ce49c285dd83921754db6c1c986726d957d6c1c98672be94286c1c9867214142a6c1c90a8a14f60e48535179b0ce45e29b2d86730724d929bfd86726fd4deec33937b18c631ea813d181204d45468c09150b16f5e4c6b958b5b0ce3182c59d86718bd62c6bc98d74b15f025496258a5b14a0cc2c56d1ad2d656146198954d28a2614419657c78cee5884be38f0d254d4c4682797b09fc33e7c86e900f1fc24c42c55c801263d62a602192f0b14f3e7ca3d5317a286293c98b58a5aa9a61427d5cfe31f55628e21980d3222d5b96ba796e4b14308d4962589f80660ca2a44c7892911627601990fcb1375534194575793a65d5ac4cc03301a243f2bd8d33326825a8cbd8589780665f6ac4ad6212569624e14681032e3d624609f9300b11f10c48aa54a1a5ce5284c46d3031e9a4b9aa28c41d28a1489ec3397933072489c9ee986f24e156768c093752b39622e47188d52abe284aac0d7c1203656029b1d62126422b2c9b15889993e31a49b7588786be5e72c42d79925a55906bcc895f2c822812c41d7c125c159862c19660ae8719e4ba15031a0624de2c3eca05007661f2c40c8d5254961fe4d7970ab0fb2814098987b8a164a9a75bceb71d8645bac3ccedf1d8a5a3ac3bd0c3286161d6505814f283961ce0a0812d260161c62858326b0df40cc6a25181a30261bc5098e5b13aa39728c0d181141561be72d85851cb94df6c338c6126f961b6646926ea6a3280c219829328ba013c80494d726a161ae50191a92c4610a421a948ab0d340e42c2890b29f15d1e4f288d5133d5096a129747206952d67e394b4b0cb1e3c11e8a0a9fb7283c1879737222e10c45014fab8ea64a7c32a8f971f55476e36e8175140d53462f694d09fb34ad47d593329fd704c4a02586798aa566462b55c9941631fc64595c8b0b7283c064841d2285520e507841d0192) (q (ReplayFast.packedGroup 6 0x642680d8fbaabf3363464594eb196a42fcb9e8c87193a4e3c6a88cb11aca4de4c588d39272a3534a9f588998e66222b35d66b2bf1424e8498a04b11331f4b468c873111641e6c68d8731e964167028d81320737ccc80cd9122b163fe61f9178b1fb32c49bc58fba2f231cc64355ff87965f44aff58f980720d2c19658f781423be2c7acd95273a4fa49b598f3ae024e94b338e0731e3385c95cd2232b39422e0509298a6170b7498557cdab86024c1e452d986025d3cad1832eadcb0c04b72589f866228d4197536da6da48aa757c0cd013a4aba9e2d5bf312d638626f84e12019449e8938a0eab03383cac08e10af73283c05f922eaf5b5eb4503575d9b063644bae97b91b45636e13f92d2b01f025cb6853f3809a02ec9f958c3a6664cc4b9c98c2a7874f0c2fa53418cf64d02abcc9b12af149a6050965ab19350e49ef564991aa27944e59648a8734f6c9ee5199ac424d02a85ca090c563ebc82858d5883a0ca2c47d65b14055c2e4d8970aa6eb444c8af9762b1b3324cc328c949e13099478482669f573eacb9d98d9140a13b42758a092e0e26c49ba95e713ca191c3a095cd1406623c4cc5375941226c4c6c862d1f565cec27684ef09d64dd42908a07140641acc6a971d140a1b1450487bf09da13ac507988f0862457c7f193bf2a164012b8ed5990e725c741325375941226c4c6c8a050f7e18b47d5973b09da13bc2758a1311aa280c8358a0f31aa10c4c47939322be632c7f18a0b22d60a4c07282652b3254444cc93bf127617bc8e18f9d9f3a194a9dfca090f7e51d4a14900e9f5713b47d598d514056146c288a89277d622e4df89a0aa03281489d95009f5763645028fab0f7e28227d5ca0f31b228147d5970509d2138c9549303141218b4a289311311626c4a3a97070d8a13b42758a030862034c835937501a6623a9bad4c326ea235449a8a13200a124c248967b20a647ac8ae8887233260149834fab941213bc27595990e821ce45058a0f14065ec614980d304c9589e04b810507b64cf2a7fd7a51415490624a9240a4d72694a6154a79ab251646ad588bb1b2281427484e309da13bc2758a073116283c504862d1362529cacc921d28ea4aa498892b526061554501843126ea5d4c425884924d65344a335375936218b427684eb1332544449d937529fe6332a53ca09136218b45038a0f09de13ac27184ed3116636450284e9140610c4a5389e52c4e1d04bd892b501a641acbe589991f560dbc20e9438a6eb0dfc20a9316a1f31a649655759940a1b144af9758a8a34bac97396a33129468e069988eacf73d8cb3d54a781a6529a91ec797143d4c9e502871b0cf64c9aa7fca050bde53fc32f5121941226e4c63c6812d254016502871f0bde470ac6cd8d9141d561e6159587140d636627684eb31b240148358a02a00b13ac27798d9200a590cc638a11135a232c6f684e909c613b450191211952535491e8d451412319caad97050c5a49f49bf8c192bee4e8cc5a8c75270a416c8d184eb31b2280c276988ea34739244cd95112a7a55ac6d78a131c02363429085170a3a10c4c6a93931856457c6bd8fe3234634c4a289215218e106cba79389172a59dc1f2983b1b3a5dacc598c7130da32d485f973d1aa24e2c8ad939726d64e9487c973922d631f4b468cb126f24dd491593d926de2eac85050f98a42281c98897610ed21db42fb90f89f2f3e5c32c523d89d613bcb219121135a232c27484e309da48f4ac598c90866281c50989cd0d3e2824934862d31de445c47697a7301d448627684eb13ca623c9fa56438e722822802d8d909da13ac802906b1405401680284eb31b213bc505916b141218b4b9c98c71422590cbc69621135a3efc27184e92622426cb829767119613b4bc88a03224246c4149899b27ea544413285891ffa278cc6d820f31c2281c9e28a131d5e631cc6c8a11119626b4505900509d613bcbb3916b2e72590c501912105260994c6d8a090c5a138c27498e1278a284c10798e323623efc2769791313e4b64be64eaf93ae028421898d52f9a276c957915f28523f8c75793cb2356403c967908b0e564caa863c4290826444ac4fc415313e431a9e2ca0714224fd449d98e32a22266c5018293141218b47df84ed09d65e449e292b9014210c4c6a92af22be50a432991ab201e629c7cc8907265563be9df915f2fdd4f165018a090c5a4ae47ec80a108621994b4e58e1b1c2280ab21ca0b2c86280a802d00513ca631c50898d909da13ac9e293f520d6280a9e2c74114114016c6c84ed09d6623c501509b941218b484d52d9aa9600cc8d58329065a534caa6884121bd427631689b9213941be8378a12b0a355348a158e98daa1a64be2586b8066552c0de92ceaeaf2004bab58e7ab8e3582c72c4311405561e85d9586a11b17e481d4fc38bf23f0a9dfd54d22253f4e3f48fd2b1b3034c501508fb0ca40327e6d507201a56ee6ce83e11b3d561e8bc958930714dd66a28d3b24263534c58961b1b0a4dd2b23cd9d1b3e541cb239196b1d73cb41e155ad94223dc47ba867f2b594ae650887eb2571637e3f487ff26453eee392872b201d3f0e7e18fbaaf271fa49f558cf8b1215e44d053759b2a62dc6d38d8126e9635e6498c9ca0df274c83758c7b18e283aa79c43129e5636e50195993192636c505804f14d241b2c63d8c709c6) (ReplayFast.packedGroup 6 0x4eec50859039b1a591cae38da71ac25c04c5b96671b02640cc5c5999a5a658acccc53bba5d62954972589d819e627283ed67120193d0614b82709fd705b47f5593d93ca5c2a7c4c5a90b4626c44cc50f39362632aca1d9431405531e93e8c7ea41b666c91551659c1e38448b284e109be483296ad44725aa58848cf5269a4d2280aabcca132af2283c50488d513ca531cb855579941226c4abc8a0b140a43cc2858a0f1f1200ec20e8277019264fcc9e996930e254bc7a0907d060e281413b8a1311aa5e447af85a930ba0fec1fe85371296162429e91db277661f49499082a0fb5d941354f899f1239245028a092af2284c50790f30a1634c460c95f727464df4c5a8c6718ea4e14654905b271226c463f8a0b1bfe5e4470f862d30765dacc5995c918e232d464390bf2e7a41f45018bab08620284c2280d30526645cbbc945d2b32083ca97820d31de0db41a090652d36351401998972aa653546a8832d140e30ac95a938b1e824174479962b0a6a656c6f78539292e4894c845293813e56fab0ed7392f1941f67c48a0f1426235450489b12af2282c2d48a5130ba26642c4959920fa0fec1fe8a0301420a4c77c9779258e5874949507d941e41f42188a02a0fb284c46a8f89141226c450785a913325664abc8a0b30ba16245288f5f140a43cc28597911406028414997a51df25de4963929328ba3b748d583410392403429891c90a7a0fd49da8329006641f27c4ca0f06de168cc8b8a029eff324c64a908f8472423a9e2d5bb321543ce5098a092af237fc6338e1f142237b48cd8a0f21e616a49e29579141e43cc2d48a0514160844c228a02a78b3924be5ca0b140a5f2ca97984514055f2e5058ca91a623064afb93a326fa62d463a938520b64e2463f983b2ed662cc6388c872b9232d485f973d1b5e2814c4c8d451aa24e2ca4b9991140610c4c2280d3322e083c10697cb31de0db4b4d93c51af61fac615992320ba4de4ccb8cb0b133282c5028a03308a034cc8b820f041a4bfcb4d989920c943ce5078a111426235450489b12af2282c502979121e62814abc8a0b141e08442d19845140543ce4cc89a1328e43ccacc89bf138a46b4bef98df28a6252cb4b895d28fa476c5038f7f1f125754acf9739268a460c50184310142518aa4bd36f2f76525ac20c4313081525e6988cb130324de4c588d39272a525ab35c4312ca1531e1b785a3322e280a9ecc29f255d596e050829f2cb5525e6c68daf292e62dcbb6922b27b2324c64a94c70472571cb35953f1af63534ba68d44b34f62dca5fd4bf2bdd665e63f8c9d2f76665cb3a59a59a8a3532cd1d22b27b266866498c952cea08f411c9272b1e3381ca9893ab1be637bc8cd98f0b06710c4c1958db83c2636ab55d4a91c0d617eb9b985f2491421e8d59086aaf3284c50495791362632cb558a0f06de280cc8bd917141d667e6ac883b1ab5667641b83512456642cccdd91d27b1619e6b08d5918322814bb68d612456356c9ec883706a2619acccd7392d25619ec859368b2b72e5460c995b22f2407cc3358bf9ab2356cbde98beb32f53bc8bc576d9a625db27cbcf970ca9665688a9804b327654c8065991983228145038c2d2a1264eab0dca0504ee61ea819d8b72066586a9aecdaf26b9663e6a69948b31b4ffcbc084272fa164be218992eb31736746cf998987ba0f9450e598786b640d49a4587b940a00ecc3d598586b640d41e55983985a0734615598182225a42ab7c3172add65fe6d3936b2e02599c859597d8926124426295feb2f70a2c1375979940a142c849597782f605dc832995d2d3565d665a90beb2e742f4b785971941e16a4cb7c43101a64194924595f81b24194caf596d9c1e5f04708596b82f605dcc18555d87ce5572cb4c03b31a9471684f91c512a5659e763968eb2cb3124c595963929e2b2c4a55961af32142cbc28952a0f7383c8f19677092640d421383caad8f5e4406c830d2d8e00cc978832d304e41ec7a093b50a7a14cacafc0d72de26576adf9410b2b72e5460c8a0522f260e4a669214b2b305dc85e5831a0ca60c2b02c3452c09655e149826ea703232c9c059559bda36346ca939d26d628446c093e91b225c046f695932cce383c708950f2d72135cb239158b2a7025c1f383c2b2a3599caf796b8b29f0364c9c594da4ea3102b22d6452ec5652e0fc95a2b27f64dcc9f59499ac262daca3c9b10e8a2662ca2c03b2ce5650e14f906cb2830c04ac85129939a44a48e8593fb1aa283ac9ec339067a4992c9dd05d22f164e618296c6b26f0c3c50759359b023642c99cd9d1b3e3f341f283dd2ce164c61a292ecb25f02741e0592d92a22adc4aa592b82924a229e2c371278a4192c94d8e11c21649e21892a124916496950966eb24735449c5915b1a62363469c94951a9a36746cf953f11423564c09cd512716456c6988d8d1a7252546a69507302654fab35cd8d2b8e591c6b2939731624dac6c293a51b2a59aac90d17918e5420e8e483c1222a420aa73d4e7129d647ec7e9494b23b45e49b7591b8862280ac8ccd9d1b3e541caae59178862034c9245915a51e4542c2bd85727b9644e9ec922b27b660549ee59119a763532aaec8a12ab9643e1ad982cb213281c7078e111e0a248426f820932124032c86d36f30a93d0e6b098b71b013cf679e8f432599642e61f8c412c22))))) (q (q (q (ReplayFast.packedGroup 6 0x28148a88a0f141218b44d88739215a530c7c48773209e5ce4a4680d3140552368b5817702f665c45015941b282283aa2ccbab214d640e502827702de4634a825923a0125916adf954aaae70b6c9a351519412319cabc8ca924e24544ab98a0f141649f460c95f7274662d463a8c7d1916328465a90bf1a625cf49be938520b642ac8798e011c92281470f964506b635ecc918a052af228246338ca924e24544ab98a0f2c8a0dc4cbb835b1af618b4505927d183257dc9d198b518ea31f46458ca1196a42fc698973d26fa4e1482d90ab13621ce4a6189c9138643cc7248d8d1c3e4e04aad89e11b5e640ca2c938f22b65234502850b14121ce44d8835b151218b4c12979105c614ac19e8339329e281cc4f906520ee5d8c09897ef1fc623cc8f2978d29e2280c3b6876929125ce4ca985f72fda5a9aa46cd451aa23594c588d851b2a4e7450180d329ba2e54c1d948d2ed60a5cc59955118e2413cb46878f19624cfc9bc96471a72669aa46cc2b140e3064afb93a326fa62d463a938520b6282c93e8c7d1916328465a90bf215634c4b9e938f22b635446b298b11b0a36549ce983b2ed662cc638968d19624de469c8d4d1ac262dc6c093e91b225c0481b948d2bde368c6ce8d9f113a48545d59866b207282c9388daf27022784abc8a0918ce32a4ab98a0f2c8a0d6c6bd927d183257dc9d198b518ea31f46458ca1196a42fc698973d26fa4e1482d90ab13621ce4a6189c9138643cc7008e491b1a387c6f69459271e456cc818e1f1b1a55e465492711c9228244d88a0b21e655cc6339151141e59141ad8d7b1b5e37b4502837132ee18b493e8c192bee4e8cc5a8c7518fa322c6508cb5217e34c4b9e937d270a416c8558e010a32149c19e8339313e0fdc20d84132ec660ecbb598b318e25a3465893792dca34c470f8a3514065354a4a92d8adcb280ca6a94952dc9640e6a28d511aca62c46c28d95273a640c9bc8cb12d1a31c4c59983b2ed5648e5088def2272142c8c8983b2ed662cc638968d19624de469c99230a160d6c6bd8d8d067a63e47e6935cb24735146d79922b34f369c6a697011ac240dccd3948ca9bb2814285827732d261f4adf5495acee0f946ce9494ac8b55ccc8b8a02aae732a45048a0b24fa3064afb93a3316a319c63a8c7d1916328465a90bf1a625cf48a8937d270a416c85592710e7243cc72495791b1a281470f9573141e4e841ad83fd07ea28446f78daf1af644e428591911d823f34c1d976b316631c4b468cb126f234e49098d5331624e2c9ca8d8532fd55ceabc92711412282c39c8ca9141e4e848a88a051422142c8c88a510b2e3d7c4d894c31392270cc1290f31c9218b4ab98d452c8a53742188a02a9bb28140b78a59183257dc9d1937d316a319c63a938520b62824505927d18fa322c6508cb5217e42ac698973d1aa24e2c6d7862d1422142c8c891391bde1ce44d88d8d1c3e537424993bb25ce5144b1081310f864794a2c87891aca591cc589395272e4dac85996672e02369c6ca8d851af610541c3982d2692666c5015645941e59142188a02ac8b3064afb8c2b186a4e8c9be98b518ce31d49c28ca920b62824505927d18fa322c6508cb5217e42ac698973d140a55e493889b1304a283c5288739274228442859151232218b4ab98d451aa24e2c6d791391bde16a4a6189c9138643cc7008e491b1a387cb22849305b64eec97394512c421f0c8f294590f123594b2398b1272a641c9cb98b726d635848598d4d2cce34e4b8093791b4e32c46ca968d1b0a31c46bd98b3070e31249a48a03012e5842b22ca051412282cc1287392fa20f2cb22908332ed59169d08a051422142c8c8972914a2420cb22813125ce57b424a824b26a565fe9cb8d9532fd3c2616d900cb3370274adf54dda31a281428597d129ba663480693f700725884bd392d2a10764bc5015645a01256fc019954b065a609cb47557385c610b4ab983012e6263e4be890ef2c894546504927114161ce447189b113322784a6189c9138643cc7008e492af2387c8a88a0f06b635ec1b68371151232a45048a0b24fa3064afb93a3316a319c63a8c7d1916328465a90bf1a625cf439c88e31f1236bc2458e0f26fa4e1482d90ab13623634316908306da28141b8969b06b635ec6548a09141649f460c95f7274662d46338c7518fa322c6508cb5217e34c4b9e848b1c1e4df49c2905b215614642938301333637b419c8341313e0fdcbb1954b20ca60ec779976b1e1262ccba78c7107ca5a346ce991ea1073514a2c8d51272235948ad98b11b0a36549ce9083141218b4502969b1a621ce44718a0f1f1236bc60c95f727464df4c5a8c6718ea4e1482d927d1916328465a90bf2156114428594352b7e5bc401998ef30765dacc598c712bf237bc23888f32c39420e5088ded32064de4658968d18e262ccc1d976aa2a32824505873911c6283c7c4991714055876b0e92a6b3375a6c228850b286a5bc4c9c5459941218b45048d591ab65ef4a2c88370f7a5d82938ca0f0b460dbcc8b8a02b08f45e480f98472c214f165de810b1775619e6a68d3118322814c3398b71b024fa46c89701206e5234af7975d1b464f1493859039a6234e46a6992326d6383c708950f09ae640aba2cd612e8a571c91594cd33354a3e8b69091204e4a3c857915121814a4e2138a1ca777) (ReplayFast.packedGroup 6 0x6174c228a02b24752348a88a0b2dea2822a46ca0f29de280ac5cd28b32c265a291ec69b26bd47566498c9523aa48f2c08d17921715b1e9b7990b22f146f618091bcad67319cafa596b93c226a44d051f5a8fa5f22a3bc5a328ed4a3e911928eaf4b430c197586ba9124cd2803c8c1142151de1089844a62364dcc1658139f92287aaf8c25b04be487a90bd2172be14b3e9668a31259d523ea4798b2a9fb10b4a7e576baed662caabccd63316d45468a889e522a255e4c098a09327a232c4718a051422142c8c887411362530c46a88df29da5bfc31687b52bce5e2498892b51f7e490c8448ffd0d164f24a3b87af24aa401c4eb5477940a1b648ed909f140e4fdca3b900d22ba1dc4c328a0b052256c2bdad0d12da1604e50794ef140560f62bb836f14065e5c1708431014260f410a821725424a64af158ad8dc262b484f577191e2239cc9654ef86de168cc8b5899a0a664f2c4ac8e3089a64f29bed69b255561f6502827702ee61f2938cd39331d65ce10795e2a007531c64e54f19eae3d3c50e5151941218b48a889b12af2281450794f11422142cb94900332e6400cabc8a0524e2454450794f114225ca428591391bde36bc60c95f727464df4c5a8c6718ea4e14654905b1a624e24504862d1362392470f98952b3229a4107820d2a5e535cb4d96f1224e614401999392a96554c20a8fe3065a35140e798991f7e50a495a983b1af630ac63f900f2c425dac82e8c8b29de62ccbb89179196a60dc85f8cb12e7a4de4c098e012f6a127c9735895a00628148a88a0f308a280acb9ca0702de0a44cb99599041a54bca6b96f12aa66254c355003aaf228149389151141e53c450897290a162824316858313625e4452885a92006281cbd2996907fa0feca9791f523b6095cb4d996b2516404c04f84a911be414c90f85f92d655e96502957922a2283c5288f5f29e22844b94850b141218b44d897a52a5e092c12e94d70066552c194832d25a6581c8d581cf07e61054bb183f52d8e0284c0898b8af4b2814abc927122a2283c52894f114225ca42c197a514b205bc14881cf217a523490f809f32455e96502957922a249c450794f1142228242d496ff14a25ca4285858313625e44bd2817702f6095cb4d9013013e558caeb88e311be414c8c885f92d66432c76c9276af4b2814abc915124e2283ca788a110b2e5ca42c190bd291a5e941fe83fb061a56fcc18809f2ac6126c254849326924b249dd83891dc23d54b9193bd2e595e96abc927122a2281450794f11422523452885971ebe142c2c18a0301420a4cbd292412dbe09bc24e93bb25ce09cc7a89590a3eb281428599692a5e107401d987104ee5374b399607013e4784c5c500394a25ca4502850b02de400ca97824b29ae00cc8fa954aa0070a44502816f14b229442cb8f5f2e52142c2c190bd04de5ce41399899243e61d404f95bf201200ccc35970f2c42400a8fac1bd25a5400e11f91d8b133282439c94c30ee64ccac5cd96726915ace39c94c30ef61de4baf53bda77a15baac8c1a52e1d5236504862d13621ce4a61877326665ce4aed8293140553c6502957922a2283ca78948d2e5256445078a090c5a5664534820d2a5e535cb7891272aa65acc479978cab236114501597382de65ccbee548da9e228148a88a0f291a54bcc228a02a91b53c4507948d01925642a46ca0522a2283ca788ded291a5664c228a02a91b387c5048c672af249c47248a0522a25234a7898b9183257dc9d1937d316a31d49c28ca920b634c49c48b9530765dacc5995c9196a42fcb9e98991a8a35449c58c7f18e2321cc0c98b1272a36bc507862d13623634a6193f5200627848fa8a69041e0834cbb995f30a2449c8b584150836104cbb196b32e7209cca148fe32f1a413c7df900f11da48547cf8e112f963804bb489092eda278450797910bee51ec414894526b63fb488b90652a96073c8c9932b1f921ca48a6576d940e30b4cc8851b2a1214a4c1b8a1d196208fc9bc95b11a7202845d4976ca3eb283c5029845140562e6507848b093e383c70097caaedb34c4afa922b27b65db4c5b8d871b2a4e749f4936b2e02599cc5c8df32bde5d749ee92271ab2356c6498c95106e47d2a78d8991a8a523493888cb140a55e48a88daf141e160c7248ca918ce2824bc893a10b5256643a28743235a658c4aa91db29e25ca447790bd320e0fec18695bf3062027c88a84a92646487cca796d4b20f28249388a052af2454450788cb2f2216a49d087430e8a46b44aa8c67195239246d7948d31323514cb1979929e223bcb5991db2b3242f452883290066419498a843114055ace83b84152fdd53c6a788e012742566469896b328be280ab59cc192bee4e8c9be98b518ea4e1482d938930765dacc5995c9196a42fcb9e8d51271631fc6388c87303262c49ca88cb2f2216a49d087430e8a46b44aa9799140a658c8ed95990b2e3d7c2c18e1f140e30acca786db20ba5acca1d9997222a32c49bc8d391a9a641cc5b8d6114065ac4b5a80a11df24614ba259079bda160c6c3990732aa383c7088d7b092a13541ad907b309e0f54bf159a7941e0d6cbf6c415262953c69d095990b0612b4bd28a02b13328245029579141e14ac503833d0672627c20a90772fde1fa4ca7948d3131653e46593a10b521d143a19825a35a5a5aa46d2711196)) (q (ReplayFast.packedGroup 6 0x147c18089e532c2098c130993931f2280c28f8a0b0e8e281c3e589e510962124a1f94df31de238c855894ab1df147c503825f04c227944228a0f085a29dc4258849287e5d4ca6f930b31de2114507842d10925d4c4258ac71196658cbe79597325e402480a98732b9a57fc7c398692ebd63bec778a10a8235f1ccad953f14163d7c4258a07109250fc4228a0f0e8e5d4c3e594df140a3eac130825b04a6098c2d499611406504421888e309361264945924731725f44799869927a25d7c994962123563cf48e996a7208a14cc10092750cc214f49dc8114a82310c4503943f29be2814cb087472822238482991ad0bf25c3aa08ca07287e1f2c94592472822405434c93d12ebe58848d5909333515c3e50295e72eaa5e2495357c7b2b65d4cc8b8a02b1df5e24c77553faa7e282c39c8a08b3571074b98553faa7e53bc5015345b1fa31c4b46553faa7e2844cad8a0f1092212c50393450b4e16a482488cb33554d16cad9753322e280acd5ca0b140e491cc748a08aa7f656c4228a0f10925d4c4258a07141654fc7d5904933564d147af85970b52238c503928b140a142c227848b0932126c92390f914065884c97934725d250d4b4d8f4f00662824be3970eb3573eaca9f8def32b621146c68daf141e5d4c7248ca9183257dc6158c3518fa282c9d1937b140a66ac5288d310a164644cd6999d2ed20c0493f98f9334e60bc7e6997d1af6417497398b31412319c63b8c7124fa322c9c2926f215e65d4bfe9181033a63facceca0b32b6283ccd599ad1c022814a9f850b232216a47d58def1a8a34c470f9139108a36346d78e4919523064afb8c2b186a281c63e8a0b27464dec5028a0918ce49f463a9383191642bc65099752e7a35449c5999d30764172cd6c9cd2dcd66766a28d511a6231f4c598c71190e5a34c0c98fd316263d469c999cb357656cba99917140566a67579008aa7f656c5078a0b2a7e169c2d48a091196212c5038849209263a4923553fb2b65d4cc8b8a02a68b645c501595bb2b653bc50155258db22794adb87b52bce3d52cadd95b14165bd4504599d98fa282c6a69949333a5494ae35909a18a5d12912c955227a1b6c8295497886202fcc215469a6323f7ca34900eb2b73eac8a8590d98fa643450550c1813a4d22813d02721814d7650394790bee4d7291ad2351e8158763c798c2acdf59bc50455f98e564a12c77d97d25cd540e5028fcd3266540ab28c36f2ca1531e81894c72b29647e88a88012f2d59462189650a347468c507574f863264949f8507d87c241f28bccc7d172a60ec82e917926de282c818974f2b293d0605e8f40ae9f549490a508382fa5d9accdd73f1aa159be31687b51f7d454e50586930f12454a866d0cd2cdd52e6a1f94b8a3072ef48c18bbaa6bb3e8499556518af65942c95ca0b0af60854c9552d98c5a1ed4b495495a172400a852c5f71082534ac55ca13139662aa85bd0b7214951aeb1592b4b1af571c0ef98c2b33b34c4ca495791ab2356ccce93dab32f665cc6b5153a2a62a8ca3556e5ad1a63f284eca090e7a1ed484e58679e7628727e9c8cd1fa53d0613b816f1e813e567ca8a06b09f429c82e507b9aca62d2caac3672e8b105498b56d5a9de280aca7c09b25e54f969388d80a157281c40e91ad104a42aa848d937224d6456ca495792f7a4f6cb3a9854b21b2824633927d321941f61f383dd20f945b66fa8e051c32488c8b69027218264548488e131c2a44e46f693e4b20f3cc416b83c2a29b62a480458f5af9663d2a3dcd971b4d5eee02391a8a5334a8494c5847987e080462058afb0ca62bc505599798fe282cccb98472f753cce20993151e66627ab31cf751ede598abb6c7650ec55da6180833507e6627a9cac5a3141d6536ca68c3ea1571a64baf564b9c1e592c70852b9987e3eec62053aba9525ae470391391c2e4eac95c5155941e10b48aa574b9ece3db4ba55749941e169cba45387a70e42aa82dd05b21554e269c39388a15f416c9c45027a04e42ba85bd027216d62c6c589394af9762c46c358b5b1623612821d04331694e8e9d198b4a17f32dc85f58b3989662cacafc585142627542c48a0aa77f3f8c9df4fe19fc228329bec0bd26f95b769dd96dcacf70dbcc2f5927b24e283ac1ed83d1415542ea858a0cb1874144c6154b1a8fa52c28ded1bd141d60cec198a0e9d5f3abc501571d8e825c72c69d8d3141d431e8638a0eb1bf2314c6f4fd390863f4a7b2cf652cf55986b308a12b07f3d8cc1f56eb9eea5baa867cf63219d5cd67b59734abab5664aea5977889605cc27e955ea837238ca0d522bae720a0295bc7c3256d53bea778a0eb1d31cd4c745317a62e283a9b1d3631421553e227954ea207440c5095089ac424222840d62121015d76bae95b2b13b05ecc4e56b3ad6648aaac8ca032c06572ab27ca0301fa593a9bec27726f962de024810b20bd625e1869896a7a74f4c4b558e7b1ce62da920c215042e56faa95c0392a554ef60b8816d201157d6afa922ab12f05c4c4b5929b252383ac79d36b1b4e63ca95bc8a5256d3d563e587330f5d4b2690f8ed32585648e507836f30655d5ebab8a12a91b523450991512c922822c52d8a5065960de64e9030b127624c5015003a00660da9bcc13125415656aca9378a91b284ca4688d522a2272c5078a0532462824be489b12b32) (q (ReplayFast.packedGroup 6 0x3b7ca3159c3a01a4fdcb1092d8b3834b8425e8557254966fe21682e32fa15e16aff91a92f0a5f3acdeca03012e4d2476f92b0a00757fc8c55365b0764ddc61a996518e64d948018a08b1b7636c502566194260b8422d9660b3770b84b0659b99c2e5676911959cb36f257c4a659b59bfe241470059b3a0ca64bacd8c35b3065531e9b494c6b01f280c07d980eabeb31fcafa53d99406026c9ec52cfa59e28127c3c43508525e02acec9e52b3954a631892aca24328243129120ac2330fc6209611140a4a5c50395291f0d3bee8ae92ae9e0f3c1c77d92c4b35f282c0a19288ac2b1d1cb0a58ff882a58228c0c9cd32be282c05091c89f6f511cb038fb6a7db5664bee93ed1415515ea2b8a0eacb30df41c096592ffb0f1c9ad88269def3bdc78192c4a0531424814526f8b2e167450e597d86ce5e72c17c29329ae51b29d5ce012756284aa1ed43d0a0213dabb4d1a905b24b7a77ac9ad1de948fe505814f247d3bd69f78998b33b66749728efd1dea0772780cf01260566767828efb03b966a64618a12a12726644d0959929915c3e04e921ea26344c44cc5213a17e484a9dcd15b272d474e16c834506853cf6bc09252a8af515c8a154878512521a909d73d24254f46216805301420a7c95080f89e671d044d897bcae6b1ffcb9a57118e8e5c42c5cc1890b4e13da7c3c1ed2019435e14f90d6a1572844c77c95f1196467ac79d2a126295c4e3a09712a42734e49098d53316a4e2c6ca98b1273a63cac7cd457262946ee42291bab27308c4ad15411a01a430c0258342b1af3bec78292eeb2a3050c11758f5aa464164cb24fa99406014c14f8fa8b2b7040497c565f828a597a7eac14503b95b0eb618e0ea72b31c4b45d68b31f9548e85a99652a4662cabd0ca0301f65e827afca13028a1314a7c4fa9940610dc934549598ce31c4a4a8a08af7b267456889989f67280c07d971e9f1b3e347d995cca5b34b645044fa79f4e28229c6cd4527224e346ac8d5b2f7a354441b973d1f525b5664e90be9f4f3e9cb6a85a3141d5db64dc86792eda5f12b6ad7912daa282c7af93951faa3e9ccad8a05158e212c50789e52a7e523484f8a1332c246b43da862d140a280cc4b8431202a4274b498a112c425ca4804816f04a663d4b0c53dda67e4032c7ac1bd259964369b7983b3321421ebcc850b200e64b2caed95d20113d7e7af8fa70b46283acc6c78b23f53d5e471894ab11b4c7c557914a9ebf4e544228a0f2ea621244258ac714165e44b6a8fa71ebe656c50284eb13ca523484f894b1426253ccb188e32f325e249739303311a490c24984911eae66340b7825325994e567d38a0b272a28228b1d1ab22c54f0e9e19086ac33280c14b8eaead1b1eac3d6894aa87f60eca1f4fa79f4e53bc5014fa79412282c7d38a0b141226c4bc896d50e8e656c2908a13139a5d1a7d3d6f5141e45441b99917140552363a389cd2e8d5b56b6a948d0b46283aa46ca0b1412656ca4685212daa4e547d38e492dea1ce44258a0f0b5266b4b4688cb2416658c8d6867926be1db431691e4ad1b284489c8def1c0236bc6c68a091362282c39c927d18fa3064afb93a318ce31d46458ca126f64e0c6549975270e148470f852b1a8a28140b7950932c218b4c1d90b532ca31c4b4698fd2e7e35449c59619321a66440df98c30f161e24c5f8d65316263d4ca48d4d1a6234e2b6ad6d52ea6645c50156d5a91a282ccad852114124544b6a96f4aa0b3a947518ea72a0952365078a131416282439c99ad291a5d4cc8b8a02a1673594c5858199af64f7aa34d7392ec13e9e7d394ef14055f1ec2a927d14113e9e502995b2a123064afb8fa71092212c8248c2d186a65945058c7d274631dc64594eb26f64e146549975270e21146c68ac71c9236bc5078a0918ce1ce46388c872d1a63f4b9f97c728d213ac2d499ad1c3e284c700852b1a8a34c46a88d3930324e2c6a698b1216637b4aad983b332264349ed96192af2383c70897cb09ae3654ae3939d27d24f749b597012eba6542859cca9140a542460c95f7185a30d4cb28a0b18fa4e8c63b8c8b29d665d45048c6718e25a34c7e973f1aa2321c698981926f64e149c3938b316234e46a68a130e7236340b791390a1618b4aad983b332264349ed95792f9636549ce93e92e0240dc85994a92bde5d749ee98bf0f16635aa34cfa72ea6645c50157c799522814cad9509183257dc7d38849109641246168c3532ca282c63e93a318ee322ca7599751412319c638968d31fa5cfc39c937b270a4e1c4228d8d2ea639246d78a0f142237bcbe3852b0a4244e46a28e1f1aa24e2ca3485a9335a3804b0c990d30766642be3ca0b14121ce450989cd141e5b9cba999171405586669d92131a9a62c4b0c98f4a8d3645c5014fa794163e9c504548d9f5652327d3d6f50e7226c4a889150a46728249b39232ac335864abc539589d64e54b7a9150a46749f4c2a55b984e6503ac6bd55b31ad533e06494ceae4b034c14b9724a87f42d4cb25945b28a2812bd3d4472c565e9aa73d4e71295656ecad8a0b0e722822a9fc5a7141d44be50988d5225d656ecad8a0f141654fc5099753335a646ca1f9248a25f282c50989cd140e1a7c89795b924663e9ca34543f81a6280aa6fc87710f6209aa60c833298154fe503953f29be656c502884b1092283ca1f97c72822) (ReplayFast.packedGroup 6 0x1164933953b1e9a46940508f36a34b11642d091a5061660e279bca0f140610a4c218f372d394386870804d2a956956d2a85a12cf6283ad2ac8d514065cdcd2a92a5141e10c48459a5b2e6e191cd2a8a090f5a3db4d1b98d31419696eaf5901520ca617acecd95f139a4604b1d99d8a54b1ea4b9b87ad14162734952979d2b5e283299bca0b0d3a5e7c3aa9336b4b3283c106820f27e210c488b5a5783be04dc0db5a558b4e283ad29d6a30aa2267ad28c36f2f3954f6ba9835b2a7a2832803ca110d02257ca175063940e25cc8315237ad3648da8bcd79922f2255c27d9006b157284c4b898aab49f6874ae35a4d91aa25c44a55a4b9ece3d8cacdc8d512e2566ad24c4a520ad691e4e5971b1576265ad22d949322a20dc6ac52af86820cfc9575a439196482a7e9c81d1fa567f6508900d235267f2936d039029e49b2c31ce9b1d3246acc31954ab063160cc185a41853e014c0ee5a3f86165dd2c7fc30b31fd68f6c29865cb4770c44a055a39940a04dc0ef92ceb46f5734b855a35a23a472ac1cc1732abd561ec1d9586ab4b5694c1c8a04b4670b8cd0d5927941e4194c935a31aec651541945a2f940a00ccb035a2d941a3dbc7ba90dd108a4c3aa42d1ab290a4aba821d043187e4e8cafb8c19182e29946205a2b9412282c3c78240b45340fc0c95a27942616144eb5a25941a283c20a88a8af6728341b18852a6cb284428689669e2f2814aab8512a0f328142f89078a10b614c8425803841a600a78dcf1b1e2d467e508962b233e26e4504576d8e6a5db2a63d4c714116576832995cab2b5654850d0a126c95bee74d96fab39b4284ce656adad5a28428c0c9cb23014c9e9938a04b38f671c501528fa51e281a843c501210d6556caa8a0ea2db45b4bd956639eee598acb0c50132c159264229648b4475e4429b55e588c60854af25a21933e2b244cc532da65a282ace0c08333813bee91c8efaa8270c5ca09504ba0963672a91d5232ed5661620a940aa5274a4ccc2517d9ece3db44e5917cb43f3a9c7519610b43b3ab47549610b437160c1e15547a05a26c439c9546b43340e40e1932ab42f1b148f8584d940e05bcad04ef1813e3bc4979524bad4626c49258a0d151e6132d0ac0e3254d422e8458a02a1eb5e444b88a130b0643d2d09ca03053e6832d08ca130b064632d07d0ef2639600e509818f08ba0534af2822f1e4e3bfcc014ef1870a0f1a759cf1d1d663bc2d06ca0301425de2c9dc0393275682e465987eaa531874a945401a8022812d04c4fb1d81601e7799806b40f2824340947d0f7e5e32c9dc34b2861561eac3993ab017494c75c980ab40b5274a2d52df94264b7c52d92daa107169c8415a038f9e40aad00c41708225e02cffced91d9e4b1276acee11daa4b12cfec2cd2775412e6cf9507209567ee50785a72b0567e63a089af133d67de508902d010666068d49450aab728244d7955aa5074a0c5045219940e0a5c90c5691ad22660408691a8b3e3283c2d399f0aec3189cbb059f5940610cc0299622b3e72844225948b221567c618a98a2b3df283420c807f26494a0e3139282b3db0a4ca6b8264b3d70a3c0819020b1e7283c21998f2b3d33b8476a822ea36b25c4460977c9e2f0b1c78b91b49d73494c75c9056b3cf434411b9602b3cb46a48c55179a2f2253acf1ca5d25ad67864af803b1409677e03f9170b1eb63d4bb559ddafe6659c97d5703a5ee40b4b818a089fcf26bc4cd5909b212283aa98ca0d084600dcbf456ad8d0226bc96051bb957a1dcc8fc53ab9c924eaca5491bb2d5a54c2bd4c8e311aa5ea27eecfdd1fce20a29cecd97273a4dac9d29371204e4dcc9118e171c0e599cb8099dba2ce369aaabc9652aad628ec518a0e9e4b280c069843106de282c14997972ca2028482a8f2533b33be4806593b9856281c5028c17252e64eabd4d7a92671675e9fb900c9f833f147e08f7cb3ab224c44b8a1ea64f1efc99359d3a22a20041e259d1941a10842b382cf25f55da650997692019673e508900d059643eace6d36531f9597e509900d2352597ace5d02d2a8e2822ce4cda52bdd671e14f97a09d6b3af475a92b0ac7f58fc50458a5a4ca6292ce2d5752432518e50393ff201a05149775213829e0a7c11754b5a356209a83ec3e520f94a3e0ef814324a55fdebfb8a10a007284c0ef81e327fe0b6c80151b9afe646e2a5cc74120164fbc33c94b8a48b1f243e79244af6737fc6fa8e052f663864947545ba8b652d48075179959e2532c44cedb1d9e0f1ab26cedf1da20f1ab7dd5e12df53cf6503816f1e7963d69bb8a07185a30d4c7a54eb98e2572464694eab32340e434f921eac773aa4751809721de0f1ac63ca090f7e631ace0c3d5012e03ec99e55ffae76445a9a3d0652c19670e50799c314261d1ccd659c3908a283c4f287471422232c56397cf1756429c9bb93a3140610c46f6953f1092212c84f8daf1b1a5d4c8fe925b2f32281460c8d312a1242d4c4b996518ee670c92d8a05028a077c977924731d22822ce1d9c31d4e3aac80f82db2b7655d4cb6960d325e4d1caff8d7b18fa3cac79699c11916052ca75995d2b7e12942ab963b065a627c7008e4930a6553484e90a726ee4e8c9bd8c19216a659463b93852712387c92395eb185a6644b26988918d245e490959c3958e670c4228a0f140610c4ba980972692)))) (q (q (ReplayFast.packedGroup 6 0x5604502872b22c354245035033a0666522837d039029605248378a0a9d8b657c2bb899a9d773aec7629160b5ef280c04b964d2da14ed69da8194b5eb2824b839a369dbf280c05084372d8a3b7cd1953db91be47f2abcd9492af261bc9ed512f942625cc8975af3af122832d78ca0700a614acb1751f1918247c2d77d02d20a1649674f8e9d32495b865098147098a413285ed4d7217a4022bd6d7ad15565b82d76d7390f6609aad75cbbd17765aec3309814a9e323c4ce150f78d3243daaa3d547045d3ce699292f71e7253c2d74d937262952967bc94a4accb281c0299664b5cf5e442909962b5cb28442858a0d059e5fdc20a9985218a46e2ca7d4d7329d6b8e4229712b5c3025cae180f9078604142b88a1c9efb28144af8f7cb5bf625c8045addb3c6415ad6dc2072b8566e6b3399b8b5b33b8476c92f6ae1f657c4e7970eb5af10c41b69116b5ab2834c6e9306a1ff05bc87f526b938649aad69ca0718564a5cd5d5ad1a9d665d2d67cc6729d55f4ebe991dca2675a8cd29913329853f167e28fbd26556b36af097dcb11f280cd5e94b5311d5eee50184c3098a434421890452c265eead65ca0f01a6280aac3d58726dd6b2650580991da64b1ad4cda9914096a86caf9aa0a2eb45d41a15ac7b0f20d0ad62d9372f32139c8e65743ae862842cead9d51b396b0e28586cf14096b0650982d909864b7a9c7cc7f190d4e2e9c5938f30de3542c04c57730114176c1d905cb57f16542cc8a1cb57b014c219988eac5f281c0a7962eb32f665cc7e4f219e423cac1e55abb986a6592a2bca0f2b7e1074a2b52fd941a40d497e58f7b1ee282ab00c4512c0151263e59448aa873ae4aa19252b5473ab47539aa2af1f0b6cbc75ab994064104b685ab782fa034cb8e8a08b56b0a1c14a8a1ca92f525c5075783883a5e0a7a3c5a71e8d5f5e50184312fad6ace99d877526556ac6504873911aa69bad39c30334e5698e9149a62ae67497c2519732b22b322c65052f58d264bd2d31da6332293b4e7698ee1078d6abe90c9462b55b12642509056b557283c0698a02b5532794d5458edaf7e63b2d07c35b341d6aa684f9a86b54f6054ca45aa59d76446ad24c49f34916a8e87782c932616a864e694feb53f0d6c1b78373141a27949c05a9db2be15ec4cf5a9bac425002990d32114056a6601c81e325a54c860698a0e9f6328444678fb126416a5e5038053140e052c2959056b52b40b49975a9394121d048fc52318a5e48c2d48d1ab2f221c2c82b5a8f929669ecbc89056b51b5e641945a8b98ce531ad44c2c9313d6756cea8d9eb50f46b4d265a85941e034c5015787b2be5e1ad41d80b28396a0609b92e8b4f328142859a78b4ff61249399674b4f369e45025a7d934e2704a615a7b8db225cc4a55a79a81e501c8778039288d69de8169140b4eb282c8d79a60b4e713ecac55601825e5802aafc4fb2abd69c6bcc84fb12a53afe75f832eb4df5a8c2b19a20b4db108c01d93fab13768f4c4d5a6bb0a61bb49535a69859e495ad33ca0d06b65112acad0e5348d40c627d8fab09ed5256ad28c6726de60eca919495141240c4aca98d92cea407cb08510980724422b01c8d52e3562460979890a083410426584d12c0569966208c3f19263254c6c879b24e959ce80693ff006a59caa70d4e114255206a4090f8b4c761bcca45a459a9a6524d228d5aa40b636490259b99c0e4e9ccdc5a618b06578a985c2c5261561eeb10867730f543d64b889791426281c17090f4b36366c45075a5f813e48fad2ec14b220554fe424884b2a7e48ec4af88cb2e0a26548fe4f4781a641aaa9fca032a7e5d4cc8b5205a4fa59d4505901930924032b7dc0c500625bea797cec51e5e48147a35a5b9da23b7496258edaa2e63b4b0852a58d8a23544b98952b0cf1b1481f86cf140e0a44137588db11a284a7a3cf4730cd4b9e508813108a24b9a9acc8cb26b1552e502816f328945fe8bf9019209546965078431334d3d6650489b10c5a4cca7a8cf0b1ea23d6450e4f4db0160514806553b941a10648a050e1852649a2ba7d2390f9609a2b44ca11059a130ca284f3786be266277ac8491de965de501809d2ef14fbe9f79359935e6882979c07d011e4bcad2ad19533f95c46b5185632e21499e507926734aa284c9ac830b32ed600e0239044a6b3169c5075a59a84e0b6cab35267a4ce69645068a1126b2282c3d693813006283aa1ec30b2879600ed2a8a1308b2148428098b9861662e2933da59141a2844424909d2bd56966b9b98d30b4e283a9f8d737141e457c2188a02a6b3695450987ad26b2097c108820d041e282450793f132ee2844d2c88cb30fd696612f97372ea669645015359a6b2169c5075359a6b2499c1489a55142614843d4879f2e6e1eb450486470c8a280c507980334aa284cb9b8a03141e57a40be829104e209cc13c9359029e4d4c225997727e2026c79b948b2d11600e50889af27de267cb0b80a1341a10c4a2f95ff2d3a1dccc01904f205a5d3a9acd26734aa284c0a787ad02fa5d4c9ac8a1126a643842d38a0ea1c365dc50495e72e16283c506831b21894d6693397530f5a2824c3f86470c8a4fba933da5514261ea43cf973702fa11645048a03141e499c1b3837b141a18b44d892b52c424d649f890e0a4cf695450997370b42280c0be8a0f2bd20a4413882730a42) (q (ReplayFast.packedGroup 6 0x5bf278ad59928be1ce45044f49a5b60db41b898232bc2034c14b835b141a0dbc1b9995f1e9216a4bf58a089e930994acc8a09136253b296dc52b11c62354a9397952eee014cc118297086e034c1d980f9076a15f447188d50a560db41b895e105c60dcc0ee92db1e923c5476191a935c23b5c2cb826504d256647ad8f5d141246fca7657958a560b8c1b88053086e052cb7e98b3a9b20d0ac11d82306b628341b7837331660dbc4f2835b141a0dcc47188d5238e657cb898a08b16764f4504582386e2052ca6c82e300a614ac21b834306da052c9508145052e588c86156fd82960db4950906529b25bf4c1185a90646449ac11c14b20ca0db495094d92dfa00b414b901106de0dcc0a78a0b0a560b8c029843730460d6c50689b11411608e85688e320a6237c46a874b30465da4ab58097078661e407c583bb0766594c59979520b96d16069829704c9564e6bd8a0d1c02564ace7d18f339d6b76d6e8a06b687319c504981731fa49f463f991ca8d758a4a3557a7940a142cbd3578faf1e4b82c89d20532256d06b9c9a9a9d7700dc75d8326b67f00dca1856b9b2ca416485358f1a95263c4b5c5b3d885a0c04cd35b3bb23a41649b758f9b1f2283aabdca0d06b655ea96fca130a3e4b7aab9d3ff2ae66ce69ff83d907be5e02d9bca0d13724c3ad9ac0532325599650382972cc96cce9489536b6636a2cae45b2fa0ba6472cf4d9e91e995306a609488b65b509492990ed028a011c87758a194160a34c505b2b941218b44dc98c6a28328341ad9141288a3b5c80652e3a5c629c497255e5990e5b52d8edb1d142558b6b1695e4ad1734c483d98b52b8e3534d0e98491a726484b4550a7a14e6594c599795309d6b46d928c3531666b4c60c984ea87f281460b9297287d458685a992118324a5c8b08c16a6ff4dfcd6858f5a1726a2c9c2991531e94fee85c9a8b270a5724c7a59d993966762899c551226542c6d9290b0b16b359cc5a57cb9ace5f2ac58cd6731614e2e6b297caae7f5cfc9c553f9ae7e354ab9ed73d271542fe64f90beb1fb327cc7e5043a08631d278dd04318ed4dee821937aa7474e8c63a5a8ba74631da85cd3a326f55696ad290b8a6df56949b750b5ab4a31cac1dd83b21694ddec1d9376a14f429c85a567382de59ca850d0a135153d367a68a069e333c6478d50bdad3642f2897d12f140d653e74b994eaabf112caaf5863861a618a925d24b1421531e85094c6b6536ca450754a38d821f243d887aeac672374b1950f78d7e43da77aca0b01425b7ad6bdad7141d5eb6bd68a06b56f169cd5b5abdb57a280ad35d62134d54c2e17f930aaa7b0dbca9e4f6b9ed63bd2870d0e114055bee18296fab3bf0d84cef5309b2be4c229a9c16d26a548d60678311032262a2c92c37132496a8e16b9aa2a94b3dc4a524f41941e6c9c2d18f41246a0de4a515783ab9a3e22c6cc5a9141d51666989458b4172794d055267ab7e4692b2dc4312cb55a7e428969eb5a34e14d685449aea666aac7ad97520b56b46d68905aaa47238c4659242aed746945065b29861646daa2cd45927126ca460c95f72746319c63a94eb2ed62eac8535459b6523064afb93a326f64e146338c74b6536ca49d193771756429ad94d37b18ce31d49c290af271232a4a758a0f365227946545b29b65251643a387b91756429c9bb952331ea6b4c60b944924ce6c845045459941631fc6458ca128b2282450198d93092324c20e9b272f066c9c9fc8a08af076c8c3678a112f062eac8539523182e00ec13b816f0a164fecc9b830725166934af38a131eca6bcc85e5783b1ea2eac8535459b5a651649bb5af3a026414a9fdd28d27f66bcc0db53f98616169c148874101922eac853952327f2305c10694d7043e087401d927726b25e0c5085b299756429c9bb952335a6305ca26991514116c9e0188187061a5f6ad92d0a726ed6c8e4f288cb24b54fe69bb952335a64fe460b5b2193ca1ecc39994490d9e579c3229b1fa1ee491ad8ec14f2eed64565058c7d24fa6452d8dc0fb0106039ad3fd8d9343e5efcd3f526585964992d2bc50b34ad6c664f288d52c296c5e36085a33132414c87b95ccb62b37b44788deeb26764cc0fc81fb331566a6d4e858333516c4ea778a02b623280c04b964d25616c3ed749696b61b3aec806535382964d4a872ca090c5a58fabe3d70514214da69b497c6b61335146a69032a7b3280c21993d8b6176c2cd848a0d141e0c2c501973720d6191432390e5360a2794b858a08b6176c245069b0511aa27944b89a4b2d5268dc5045b09b6125cdcc695b0993ca1eacd26585f86b6617ab19c69b2c6563167c798c4b15746a4c7098aaabeb284450682cf06ce46e2918c2a3087648c2be3d7c72be94f66501805327b16c1e50684232c164c94a2a82cf2d296c16a778a02b35766ac5075b03941e165420b9312a4e75aec9e2927324295606ac095eeb60368e48685affb26e4692d7eca0f08624932c46d8d709c21314bc8988cacf759ec50759b1883266c2ca1ca0300a6650ad7ddac920193cae16b8f2b0785678e5058a0301420a4cc7b961eadb301f40488369041e5b62bd0ca03017a0a4cbd05af1940e14ac0a79af1053e014ccf15af994062eacc2290a7182e548aac0cd8d2b6544067d19100ac6f2824b159636acbb383c70889292cba30fc6209a1f31da) (ReplayFast.packedGroup 6 0x1d8c8d685a704c22534d7394f09ef767942d18a0ea88b6d7c8d25a3d940a142c12982612c3668f49535b1d9426160cd8e5a51af0e4962928ca03142267944f28a0f0e1248e43da91ab24a2283c8d593e2a4a3282c3e387cd24a2284c46a8971139a6944d299881141a577c20a82cf205a5114bf992fb30861e8c3678a051ef64ffc0ba90ed223669e4275903901c64c6498d8fdf0cba19544118f911fe644947fb924eb087283c21889e504c66bfcc219a4cb1036c4cc405251941e46ac91c8a0308623abc50899e50e125ca49288a0f14225ca48d59239140610c475799e50e1218b44d899bd136218b450889e52356098c77d87a50b4647ac12f826125664044c4c90532b9a644c3ba90f0b37b28142859897277a5e24a1a916f2566490c2ad93ff2dea588c1ff99bca4a328341679251142228341678a0f082a0d6c91c8a0308623abc3da8263208a588c8d2830d2b7e50d412f859d04c2165c896960122de3adc92c9425235211d4ab28ec2a4a328142859897277a50d4804916f24a204c4bfb92e703c2078cd6e8567235214a495894a0a56750d4804925125664c029f7da85222d4f8e501843101425172c64d8c927c56796cf28a0d141e0d6cc8b8a02a78745bc0f19808b3cb67945078a03086246ac4f288d53226273450580a128b9679650799e527866a7cc8b8a02a787282c50791ab140610c4050945c9ef73dec9e159e5a3561c245089239141e280c2188eaf14265ca40699917295e578482293572c460ecc1d78eb7312a6792c78d7370c8e1914b3d935731314e769fc92deb6d7319ca3f9b6ab3b739246be8a0d1b02365cced939d2e0237bc81b98f127de5602978d5cd1e655d16507835b2e894fce507830b08624fcc068818d25e2669c8899853141a5534a335b6f90963ccadb6cc6732396daeda19a7f302d6da68d49534b6cf25bc4ad894eb6cb10c450753fd861610549fe5b6392e25aa29e1cf8f2785421646199f8a67b282c04c986534b64cf2958ca03012e041421592b0a1b7436c27b53c3a7864212d0ac03b34293e467c88fd8add3231cb745b61a2ba52badafd93712e2252aa4acbab214e319c6388c871412280ca4a983736bb4f14cd05b41af225df48a8504f941226e4827905136824cc2dadc431141d6d6627d955735862532918cc2b140e6b4485d9230b2276c4c8e8538f9412319c39c8c71271d3cb66ce8d9f2a0e3cb4450889d3225615e9029856b61b588cd8659b9990e6d0aac9ce012716564c6ca91672732369c9b5970133715e8e5018a0b012a5e8a934ca03086249a2dabc2cf0665435e86b8a0ab6ab0dac5075adba1de0d6c1e65403b25e625ca015847987e3104c239adb2c216d4eb5d9610b6a3645463494eaad8b6b2cb5f5b35a3566cd2bd1d7a32d896d3eb00918d20196d36a798a02af6b280c21897b4b69728243a090e4b6934174c8e98551a8a50e4d759226b593228c9834f25941608445018f25052610c4d6455f5942228342b184152be94686aa6841523414526b089920ae8328244d7974123f245248075b47a6b620a2c06c361301946fe9b7991d2d7665327adc26f14c609aa761d21d28a1474e29580530866474ad63ce0f124e3842baecd8d2eb95e56859986f31614f4650984c527a14b6ec1d9ad318316cfe20e9b3ea7a3051c9705683859e0c34b415ae1b67a283a7a9d84f32396b466159ad0a2ab63b4c8e52dfa0f662d4c37d86f1a99593e50184332c9d3cd679a8a0ea0db280c027906ca4cb0d149324f4b813215d411d92c69e6b169c18a8f351e96280c96f80d325fe67b27a5cf4b031e51048aa96f105ba47fa8aad4410b4e10b418a91169e6b3cd450683150b4e6b2cae88edb11aa4554c9e8a089e97114c22a96f10b4e10b418a92df20ca445a8bad00f2a6e17bc7cf866526093cd62d3974ca5bf10b450180a1009e517276dca1305c6147c76d844b25be3cd48d48a03086e012405091749db70c545074f358132284c2c18f35141e10b41718edb079a0dc47a54f35941e284cab18f4b8b4e112cb9495d934e548c6c90958921695bf692f9a82afb7414cadb5803940603f4c015883920a620a786d0ad13325664a2f51f7b25204148fb5823852e608a78ad1ad2ef93d264f29880b047034c1b7982314260d6c506837300a628244d898cb20da282ac11c35b141a0dcc1b8836d00a610dc171852b3046034caf08f491422232c4d68f152b324e84786814b29b241941a1912706465f6a786d823052e0db41b895e106b628347a48a1106e60dbc46589ad1e2a566450494c329da14ac171805303ba3c3478281df25c2281448296fc9e1b14ac1b6837130465784029829703ba0d6c506836f1e9228444d680d306e64e84a61826914120c0478692310a560b8c02984370686449c7638f4b1e6a3d7450e8f531e96632c4e58a0b35c20284cb39a1a9ea74b847918f53201a025cd7089cf2b615bf64af96ac9e2b0db41b895e101a60a5c1b9836f28be09942d490ac9e930db41b898232bc2034c14b852b05c60d6c506836f06e6014c21b8f491e2a5bf49e88f1525b60d6c50683731f1228229e8ca091362530c9e881452f294f460ee97773196272c50599ed014208349e89a1b062e3bdcd6356fd9e2a3d241b683713046578406982970a560b8c1ad8a0d00a610dca2f826507fa66b41a19777028a))) (q (ReplayFast.packedGroup 6 0x4054d6f54b99422232cbe794b9052e4f8c0b780d3322e588c50599c322de3e9c79093feb5bf5ca4d6f5615940a58543709a9f0dbe573450686d92356283c501874113ca05d450997530862608450889af11965f3caba93ff052e45bab0aca0f1406034c5099a9f2ea610c437086df2b9a2834c1086d9140a05d48d59615355a0a5c5015aada08a45bc75b940703be4ffc8d497ff05b60b34976857d0ae26ab479d97810ace67f2b0ac9e50e8246acd4f8a13141e1b7c50281750db21b84ae68a032ea610c45069821135e232cbe7957527fe0a5c8b7529baf0e5ffad4fda9f141e280c21888d523562794069929b1416610cb0a5a9f940646ac3a089e514266a7c36799e5052e50ac50795e72e6e10c49f191fd208a5864505895f2aae2844b9494ef36425784b8589991d6e45bc50696a32496105477e9140a4bb64dc5088a132b7e497409795272216555cabf5a9f9426280c8d5874113ca2814d4f99e50f6a05bc7c18a0f0862034c8ab91ab0e82679450189e50f6a284c5029a9f141e034c218929b14163e0c0b786d934b26a7c50789e51196168cc3f5a59b4b2280c3a089e501a610c42d1970b3132579cdb091eab4b328341ad9821141a284c5088431082a69649ff829722dd455e14b87af04a6168c8ab96230c8a579cd059899289e47f45088a0d2f320d6ca079575201a6bfcbed8eb6b53f28145098a0323561d044f28a0f0862034c94d8a0b02de6a7c3a08a0533ca05bc5018a0f08621ed450989e531e228341ad98211fb6280c5078431142663c4506835b30421d04502816f23562794069929b14161b6414b905f22de3adc0ef93ff2ffe69642be857134013f6e3d782972bce3f6cb46944f2f221c2cce25a9f94226a7c4d788cb30fe53b4d7b97852cf64ffc50691e728660a5c8b75785942626bca7684311d4e3ab416d97852806462ac78ca0f0e82679450189e50f6a034c7c1862d2356280c218924931e20dbcdb092ad313159ee5098741136253b48d599e5140627943da80d308624a6c5059381353e6bdc9ff967b23561b6414b916eacf759ec3d754a5992a52946494eab9d5a3aacc0d53bd9ede3dc4c5f4f799eee3de4c5f4ea59d463a94c0d5a59941a0d6cd2c4fff9426280c05f874113626254a76918d1ffe4ef4a5b97bb038a0704a704fff940610c405f809d1d5e5ed40e29526b4b30f44d2c9a669fe711bc23599eea79f34c4a7854b98e0e17e4a5c5ac38e826b0a842c9cd21095eaebd59610aebb5d74af75a3dab8e3aa46ac9815063a18ac3c5904eb4d700ec21182cf34da29ecc384f839f0a3e0c3d74f53940a305ca8b8f52b4c76154d315843a9de280ac2fc9cb2f9164b64d8948d27c6282a7efcd4d24b5596eb2d8a02b6c723544f29b63349668daa79c233204164ae1859744a9436044da14eef940610c494d4ee3aaf23602876cc352d716b0e4f29358b633625cc9353f3a7e6649a7b1cf63141a283c50991ab13ca62049f18a0aa537280c14f94f4b37331fccdc5b3f86020d2cd9f4f639ec64a6c322873f2026283c20a8a13220a1ed48d59b19141e0d9c2d1991714056c66d8c948d13ca212cba996a3135e1ebca158a110e0a062c50282cf35866a14d3397f325f64ffc1e79a7904a6091c13982792286492488d90ed2b7e10bc7718eef29413d8e505929b0c8a1cfc7b190131ed2283c50991050f6a64aca778a02b257279446a87af285668dcc95825f04a62944a79818b14160b3cd619a793532495cbcd8fdf140553ce508908514064694d5081492b7d4a6e94d8a0f082a284ca799b19291a2794c4097532d4626bc50882cf25f625c4c96985f14061eacc21592d942652344d78a11139a2794d8c8733220a1ed48d5942b0f5e2814382909f03163f5c81c9a79280e091c88d51fba91247eaa79d4ef14054a6e5058a0f23564a6cb9b8a03053e53cacaadaeb32914a6e5058a0f142644143da91ab2536283c2d18a0f32aa280a94dc74113ca2354148942b0f5e28147c287050dbe062c978929b3256097c2d3825312e246b4c969087353269ac8428fdf140569ae877825306b610543da8a11059e559492c96a3256a3efcb10908934d668f4b0d868d0caa4f3c7f98fff34493f7e1ad843101426762c95c35b322e280acaad95532560c1c933c30d324d3afe7638ebeb2a30f44877908f32a15daedb6927d2da93ed65d4984f18ce6472db6d92136d944163d099e4ab2b284caca91051f6a4472d1ac6df34696b7625784a735b93a867508e9f2b7e64228fdd1fb201d496eca497caaedb5fccd2a5b5f98ce6472d1fda3f36be5dd2d88c36921794c5e4f291cb11aa45f4ba98851213e4c5cbb4c30b36bd3d7e7af9768a82b0c1ca0a568faeea5a3cc4f50bf98ce31c2db6cc7f190e6db485f5a7fb02e69fcda15b6b98fe6dac5054f7b9a623deaa78cd3927394b7e63f8a0b1a6260d4b4592df2a2e6d0c69c4f1592e23c527bdda4f348a545cc8e5a4f9a623534d229949349e6472cdcd92133714946c9098109f1f48a4abc4f939f263e3c95f59e5941e46accf289e524a23dec9ac9a0b119626bc4cf870929e2283c501843124720dcccaf9b111d5e5db446589e524b654fc13184f52ed55db6502976d141a55d49ff916f02da098c93354f1942652349f18a0aaedb232c4d789e50f6a18b4424884b213e4f8c50587692eda) (q (ReplayFast.packedGroup 6 0x4cfc11b9590a88b282ca2298871e625114d659ae0b10f2794c408a0d140610dc3a088d5139a621c507830127de098cd705a5d94261144d2e4f319e621b3ca228a0b2c2a1d044f28a0d1362283c501842d00a652e4a159acb1df647acd579002a973279450986cf1406014ca5c8a11304610b4171852b2bce5cdc18099132f9e5afc1a195672eee0514c3c4f31a88a282c4f28f3131022834d659ae09e633cc4a229acb35c13cc6505961522e228344d88a0b288a283c2168a1305c614ac502874113ca4b54c8997cf2ace5f440b78a0300a60a5c79882e30a5605140a5842d14065b14029992f30f262ca798c1dd25c23cc49ff5a558db23d5279bc14b2eed6d56daa8f36a88b282c4f2944511aa62044b88a0d34aa5df45019a8535fd6956a228a0b139a23543a089e534aa4214a46979d14225a8cc7253c3b5fe280ac72ca0f350a28140b78a0b13ca620450682cf082a4becd3c825331ca4922d2ad4ef1405463e2269821231e695402393c2a88b282cb0a874113ca1ed4a2286cf36466c8450182972d72238caf39a85355e4b643108a0d35fe283c5098a0306b610c4c10901314225ca416795e11d6e46a4a2895572afe440c0a595bf334d5ae6505944517566c94d908c2d186a5ae4d45991524fa31f49bd938314060a5cd9187411a624e248019b5b288a27945058a13364628448018a0d14066a14d7f977d2f220b3cd9082970e8205bc90c921b34a2283adadcc17309e6d6c7248a0f217e321cb6a8a0d06b62844d4282cf22ce35f45018a1313ca36346d7991732fe0984c1b8eb71f4e6874daf52d9936227943a095e72856237c47086cf0f6a4b647ac876723d6414c8d694d120756abe4709053235a59e27d3da5114196d6ea778a029d6f280c0238eb720896946d289592a00718b4bbd89e50e82644c50186cf0f6a1da43b687af21e253bc3239a36a88b284cb0a8a0b288a45c45018d8d18fa49f450295091196459c5d58c19350a6bfca928c2d309e429cc908c872bee6a2cc8a96d521724e0c9c390031c926d6c6be8c67323a60dc6d7997f9426284489c8def1c3e65fadadca0502de280c5079b5b2f120d6cc1088cb1422281428582cf2a463e9cd5750039196284414b816f11c6284caee85770ac66d94c10900322de011c2859a54a2e3280c5099b1311962844d428a0502de2834bc48a0f0c5a26c4af388df11c21ed43a089e50a1645c431689b12bce237c3da874113ca0dccb898f5924aa1dc43d791eb213d45c68b89013355945c6829909f235a5d543d792a704a64d5c92a5445a88a35f45068a0b24fa31f460c95f721724e0c502950914261d044f28e1f14062eac8539a8b322a05bc14b8a0f06b6105421880d330426bfca928c2d309e648464396d5270e53bc7249171135e514cd059a432f9e4d5c4e189c91b5e60b4aba8253355e4ffc94d957722de37b4698979912ba011c969954b230665b418f8b951ab24d9ccc751719406034c2188a0d06b60a5c502816f1422142c167929b049a4d4cd6f809d22e265dc9a483852ff24962cbfd73f279e456ccbf5b03940a2834218835b304255d49ff98972d4e6c0c218835b304255d49ff80cd04b245bc02380eb301204b4af15b03ad4e58845029897086228341ad9b03234a49242a8855b0b3243345068a053532011c282832122de495c1479034a19b6024096978d2b7e40b4866529b941a0b3c502850b08620d6cd3c9a99281e4a6c92b5445941e280c2188a0b13ca1d044d892d514265f3c0699af7288a28140b7989713ca1d0450989b12f9e5e2428593f7259a094cc8b5445a88a094cc8b5445942228140b780d30862279450589b125aa1d04be794ef2e165114c8b99c31f4e51541928f2127fe6212966c431140a284ca0792cd201a400c16d992f28694b561b7837321596216c4292d4b15b1b7cc564fff940602fc218980f1362284c3a094ed312a3ffc8c6804730854b8e5088a0d059e0d6cb94841d2af667bca1a9009025e4b8a99bcd3b1a9a40caa22c8cb13ca5c2c424884b35d251149245843838e549c8065445b386427cd735a5784ee00ecd2b559386b610c4bff598fb06e35146c6938d306a456c69c998f2b2564b68f79a4cacd3570cd9c559d9c3e3924ace8daf2cd1679650982db09864b82d4fc427078d58568d5874113ca280cb0a88d5353e1b3ccf2942b141e5cdcd82992d288a2832d4fd61511aa6a7c50191ab0e82279450299e50f6a3d8c0b78a0f0862034c7778a0b139a610ca4693372c2a46acd4f89e5141e280c0698eef14163d8cba9843131022834c108a0502de1b64d6e829714056b768b79add2aea4ffa99bd337052e1ebca57912322ba49b4d475615b53e280c8d5874113ca284c50784312c2a1ecc36794b91422679414b93e32c3250ac0698f831416579cb9494ef2bc23e945069aff234a5a34adf814b35213e96ae691d10cee43c43b69512a973257c46591fcac2b280c507843114266a7cba991ab0e8227945029615297260847d28a13353e5d4c5018a0f086228148d5961935593e9650889af11965f3caba93ff33ca1ed414b816f01a61ebc7c1916f35fe3e94bed5aadb22e6b7c12f9352a97328145018a0f0862284cd4f975323561d044f28a0d158e212442594b9353e28344249615140a280c5078431142646ac3a089e533ca1ed4b0c87af2bd6) (ReplayFast.packedGroup 6 0x319c9e7915b26da4e5c99b99daabbb280caee9629350a6bfaaeed4451406028414f95dd300e2794d2688d534f66c14b148a050a165ba44b896150e820b3ca4696a3135e283c1ad9003082a577cbf9991f32be160479f8a03140a5dd49fb9779060e4de279fd259026e4a3c9748f3f09c2688c98f853d0ffe4edcacd901320fd647e20a835b059e0284874991f2a56496409b92e9311a3c1aa46c2cf1406028414f89e512e25aa4bef9a4d11aa69ec2859a9d36aa5234ba390e9138a26fc5078ff90862400cc8f8415078e209c7f793d7116222d49e093cb2a5643bc80e8f07261a452c4758fe912595776a2289e5300e0a44b1485630af657744b897df11aa69ec502850b2c2a280c05090e91ff259444d789ab134e26349b29b6512d258ecc0283c7231e4f1c88a9407263e4c6c7f490391f7a446c496804731c15946c0389712c5251142bd8a0301420a442b19b05140a142c3da8741141e10c4b2895df280e40b4a358eb526664ad4ca897710aba4904afa5b05ac52601c502850b288a283cd8299372eea4fbad82d807360a6d8ab14d807140a142ca228a0d2f1258a4c9b93f727df27943a088d513626a7450798810f6a280c14f80a108626784799975323924fbc1319af7201a050c962944da11e3d62cf0ca0f11aa27943a089b1353a6204aee8f24ac53601c5069b0536c53ec6a2289e5300e2834db195dd0e8223544d89a9d141e620479256e9add23ec4da38a029f635ba4c03897111aa5114b0a874113ca3ec450889af33526d54b149445300e5ba47d88a11140a283c3a089af13ca6784502944d36c56786bef99e12f3225c4b5497fd2f7a4b3c0ef9944a59f106450889e50e8223544d79b550f6a28149678ea707a20b24bf495692f1a5884d0a52cf942226bc502874127fe4034967963728d64064310942326c66aa27d8c9e5300e5f7cbcc96e9140a68e47d88a0f08320d6ca869a9b2d46699cb395a9b8e820d6c20c950d2f3268e43da8a0504ee59cca8283d12a7655940709a9b25695ba6502980712e25114b0a89e5141a283cb74881d103e5bac50697892c355bae50896eb2f324714a269b6eadd3601c5069445141e2814a269b629d5b3ab40a192c5211e4cca7d8d445300e6d8c507944d14096106c208a0eb68f283c05f9afeac5302641ea99d2a6c73f449b157fda89a2812ce9d9d32ff95bae40f91c1103a64dc46a89e50e8228444d78a0d3226281401d99a9327e0caca2a96eb2c52077c946920f01326d1c36f8fb12dd158a646a89e50e8228444d79913259e58a4b15919f26c65ebc49e89032f153ec64818fb0b68f283c40f8a0d12e227948d692f12b9a18941b7930f07ce674cda383c6b32b64dcd3650e9a1d220b49ad9994b00f280c50780d32c2a51145099807140661fcd918a11141e10c41ad89e533761b3c9f18583008e564cc1091a9254255d420a9aff26aa4c5492e901327925df4bc8826101420a7c2c1814f301654bc909587fb0fe28444658a0f1406601c4f29b130db250cc9459624b627280c5028a0f30fe37b45089b13300e0d6c5099445014210c49a4940717566c9485c8c19214e6a2c9c2950913ca30b4c27992130da6b9c50295093242601c20a89af06b6284ca2280a108624d24a0383d3079e6084cdd85832f2e1ed414f9167029e38046a287411b1a1b7c37081752b9a494c8b78daf1afa146c24d8493008e383c69895932712567450298970142160ca069b03242661cc7859abf324d567663398112ed660d4b9e915b272e4dac9d2959d1b4e365483d8f79277a6054069976128956b9ed73984cb627280cd899807141e0d6c50994451406028421893493042160cbcb829f029e4f8c02395932352281409b8a130e822794167850b02de3d440e7952711c6506ad89ca1129de682ad73dae7326e5896d7f82632e8961fec038a0f06b6284ca228a0308626084cdd858313ca4f8c023959323524a84a228a13140a160cc038a03141e4f8c023959306b6028421893492f2e0a7c0a7816f1ea14a860e7952734ba238c9509aff2865506ea0d844d30fe4ba27a8ca050a160b3c99f9407079e494cd3c85290a36126c7a89624a0070d6c05084312692501c2c19797053e053c36c817522de494c02385290a36126cac9933f046240d42b38509059e5892cf5c27333d5601e50698071426585450190032ea66c4c42593c9288a1b3c3d98583029e1d044f299132c5a191cd7a50039426280c507944527c60134d918a112c2a5ca480192d93159400e5079445029e2794b85900330794f2636795e7355d62b6a6b945ea897283c2c1814f247e57c4af5d52f224d68de8479050b00f2834a228a13300e2844d1b95eb141a283c3da89e50e82232cc899a0b029e60f43b98f58abd71ed44f288492ea61d0446599130b06053c501962d213657aab16c0a10f5e1de4af89916b46f2834507862d0f6a27943a08a111196644c502944514261b7c37081752b9a68dcaee962d1406028421898972896698480998acb44f3ff48449a2727921a2a8b8d1c135d1601e50694452c2a1d045018a0f0f6a601c3da8a0d0e8227948b899130ee63d62c03cf5901a6284c501829f014256c411e82390862160cd06908b211e49dcc039a10ab97280c05f8a13053e5eec05084312b9628142c1814f312a3ffcd08947322066c04bda85290a12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dc470b90b7274f488c9b954a9a9524e9aa40d4a91c11599eb3393a69edb599c70456459b2e36a29cdcd9527354e0e6ca8da8a17342e49c15385a1724e129b8ce4926e14dce7249372aedb5db45065b4fb69e284ac41d95f310544cec6c9132b46b2adcd1a4e979d2e5912b39d6731409433e39f90ceafdb5fb45075797853e5e5a94cce9b25314bc69788a0eb4af05bcd2b5a69b4d22832b8bd717141d3a867508a0eb6d76dac50451d38602474aca7c0cb329d3da67b48f6d290169ce2259a72a49726bc92556798c8e59e2a0ac36528293d2e7a58a0aab4b42d4ad25633ac66284a7b5cf671ed55bee74b96faaeff16a4bbf50b5b07642d27a0cf41300e6ac4d9188d50e8227948be91cb10a2427c5079649141a10644e5979d142269bcba39179059e582cd1f97f333de62ac93092e91dd256fc07098d4b5636ac4501829f141e02fcd918a111426053cbdd9afd2c9e4f64ce3852b357a504c8d4943525ba6b0411093dcb5fb6bf4c198f41300e21145099b23142262544f296ff35c66ac43a08a0f2cb6572ad7ed83335622834509814f35fa280abddd7bb1f526ac2bddcf41300e5eec506884514266c8c508989513ca5bfcd719833140a6ac43a0965aaa730da4a9c57bbb562280c509814f30666bf650780bf0142160caf89afcacb726c4509814f14060a7c50780bf1422596cbdd9a11110a2204bd591ab22064144bc8862523d160cec038f412dea60cc507835b141960ce5079ab1140602fcd098f4114266c8c5088a0f3562601cb7a8a0d14066c9ca9c9435059e106405f950d0b066bf4cae826104be6d3ad58ca0b14066ac45098a0f140602fcc038f4114165bd4506841913ca6c8c508835b2a1a60cc21898412e526bfc186829704c2097cbdd980333be4b8ca1a90092e226974da7887b10ee5e441df988eb5633d04c038741141e5bd45068419364623544f2917d2396214484f89cf2f3a28445069ab1141e4c5c167972f2fe668fcc5592eb25d213c4b10979f350d45ee22598b98a4262e2a79c10d29e545e64b8972f22f2207c8bd4f41941e168c5018a0f083a648acb2ca131ebf14ac7af50b1a1626592d91db23300e6b0c7a08a02b58f456c9cc5b578a166d5abdcd79124a56c8e5029b23141e5ee4c03859f35855ee6bdc8a02ad875b0cd6396552ced635eb1898d720193e867d092be9fd708342288feab633113ca1a94d72e1d5fb618097ecabcb282c63e927d2bc9433e32290ceb5131054d4459e1b5d642a2b99d7333505601ec038a03141e169ccf09807141e169cd8c8a03210e6aac3a0844b1422116c22e953f26c21eb49f959e1b2562832d8cca0f14062814c0385a7210e6aac22d845d36316aaec038a0f0b4e6aac5068a1314062794cf09916b557601c50785a706b66aac8344f35936259baa4ad61529295eae5058a0330060284bd55087941e421c79a8a0301a653bc9ab9a0aacc3283c18c9ad6a10f601c2d38a0ea4334864ac94f359e6a1eb4c038a0f0b4e421c5089a851406598421893f11e6a2844c039087350a283cb3099370b4e6c2a9f8d3f127c657fa79ad807141e284479a8a130a4262e2b30ca130b066844b308a0334265f5c77780a12cbe013476e94d724253cd6c038a0f0b4e6a149179807141e169c50890871e6a1d04d4281890f6a634c4f2830b141a25c4c28955f206226c431699e1253e3d8ca2a8f972492477c9ad8fdd1fb1502650682c728120e7c97d56798d9a59e2843ca0f300e421c506835b350a56ba843d8071422283c84398811415421e5098521317313ecc5c537ba6f64e146339042af2f028407e8047017e10c407c51c78296471ac40c9e53101501ea1397f6a2ab4554c2a55ef941e02fcd7e5271a4e257bac95d92b141d56cec979008a7e7649c02693f2a4e349c4ad959d3b5d65aca874d81721764f14b0a99a0af57423cad85939b272430aa8bd5172f7e5eaac18c2e330614fa66c693e930de36527d8cd8d27364e5c6ca91671af653c2c37d38b30de5f2ab0acbbd0cca2eeac2bcc7f1a8a3634cdc991d1a7269146a697cb1b2a4fa2796cd311a8a36746cf95bb1e5a22746ac9856b3531b644bc9962a533280c050843125315aa636c913eac8309dcb2052f1883a610284dcbbd17764f143329918add36bac9195445860e5112b8bc4312e2d4fbe023916ea7c76784506565781320f54b2b5a4ba1e24402d65d7992885511601d850b058a6352c03d807288a6b2cca155dd86de0dcc9fa580793ca601c46a89712bba5df4d2595dd13ca5114c0388d512e25df4c9b8a0f14064f8c02393eeb4972834d429aff14055776502816f300e5114aee8a1134965ba2cf0c36f06e63ccad25ca0f103e64dc4f289af0e8223545018431349627943a087b533c2426c9785a4b941a6d5420a982cadd33064b748b95300e57745088d31140a542446a89e534f630b4bef895d28a6692c4b896a9135e1d04a2299a91a8a585470f8a0317560a7c0508fb136aa43a4ce983d1280e5e5c50289711422421c4f296a911aa69ec4d787b50e82406401c80472c5651ac8b791ed0c425d043ff9aa8af2f43bc7bf928f141e5e5c25599f92b9a0e0cda059f99afa37fc6d7916701420a7cafb90b930766a2c9c2905d324261b49c489af0e8266a48cd87b51b1a53bccfc9085138a26fc63f9b6d1d5a460c850973d0c42) (ReplayFast.packedGroup 6 0x674650983bb074a0ef48c599d129155436506835b2a195f76893952f2fb94b8e9d1991532ea28348b38d7d2d4626bcd338def2c224dacd5d93a525c53ed650991391c02305cafb8ba9214e6a2cc8a997514161ce493e8c7d1a8a28145068d7d2a1a459c8ad8c67272e31c4b7293cf29565c0481b9ab12d5645646c88d81266e61543df92832a2e3ed2894d6d920195cbe83d972ea2ab48148aa520dac224832b3ed67d2011677e14b9a96a1eb305c5d590a6b0171ce4b7a89cf34425e74506807f2c153c9e8d6977d2f2225e4793980ab17709d4c5d595db2ba5b92a04d009006246748fe5341940a06240c58183030e4d04a048a111196257c50780c920ca10748fe977f23e643d4d958a0aa5d7061c5309729325b551caf05409a6826064a2c8f410312387c0c38a610306062c5028ca9141e36bc06490653356502446a8a1322725ca4af090132a8e64b412e91e125d6283ca0488d514265ca4af08183030e4194c96825d33be280a975cd7b14165bd46c6873920a6232c6f788d51c022b4c6a289b1140a5474c0a939122b64baac96d917140550260c18187141e4194064841d30324d044d88a61031606245029409269a6934c969769103a207c12e9315225251f4bc18a0b353a43c481c921f013e0ee48ff95e0a813060c0c38a0f30324d044d88a61140a284cb9495e12a8e282c39c9409215a3c5c40f8fa49e2f281453081872682283c50997292bc2551c5058739136206240c18e0122725024be7918d2efa5e44a938f4103124d04c0c8a0b136242b44248183030e283c83280c93356404cb4b8c2d140a062c8fe895f1bde1ce46a28daf28b234c470f8ca92b6a09748f0900d20323c5c316934ea69b65c450155359a723ec49f49b22ab6b645c501595da14e31c2a04d9711405551e04f95630b06053ca6b9547243d4d3e505873913625bd46c68c172bee2814633951d2d0a4e8cc5f9915272265d49a7983518e242ccb7293971a7260369b58d4d274a65249b893e923954d069a08a0eacab232c6f78c172bee319c9d18d31322a65d4b9e915b25d54b8e9b88c71204e5b949719372a7cb41ecb7293e524c14d069a096551e820324c0c8a05141a63bc0c38183301a062470f818b1952502446a898f142644e4cae99ef00fe159cada95351afa51646988c172bee319c9d18a0d27aa6454cba973d22b6404c92692bf04ba36341d6934ca8132834211818703066034a8680c9140a63bc530818b031250248b8897126c24f54af095bf202e50548939107076e0ee42d4825d2efa69c440f8f1928fa050cd2989cd243d45c650698ef2812159c0648423030e060cc06950d0312284ccae93d500fe282cada87392a6a45c492685a904ba093c2ce97872efa4d34bc883a72a4e462ca989086a6c328345058739139a5e6ccb88a02b55765243139814a10f5a44b765535830e060c506980d00fe56d450984232a1a0324a9a5655a6822814c0c8a0d31de59546c68f410192061c0c1980d1afa516469881891c3e062c60b95f71952319c9d1908711aa284c89c995d20264f54cf799152d4665d4b9e915b257d421e50698ef01922834211818303160624c0c908728125a8cc658a0b27aa5784adf9017224e16a4d268999103e51f2843ca0d0846061c0c1980d2a1a0324c0c8a1332ba4f54cf7807f14165a8c2b395b5215a6364a9a924ca68328444d78a0512be232c340942f258203245068423030e060cc06818b031247f4bbf91f32682282c39c8fc0a57f283482988cb1bde23547008ad31afa36bcd7092eaa81303245068423030e060cc0699ef2bc256fca049106aa6b10bc1d19535269a1314b4882492a625bb2c77d455059e284434089af31dd5956064818703062834c0698192caa28349ea99ef14165a8cb795655abc256fca0a83bb220d5e7e77f910aa5d7305cafb8c6727466454cba8a0b0e7231f46a28d31140a2eac8538c712dca4f3c69c92611a9a36047bd9949309e30b43df92830bda4c9cc5f5afda72e6bf2b97d4ab2397409cb8091caa62f4dcc813534f982e57dc5d590eca1eb25c4509818714c243d42c1814f2bc2535c9a7809f2a8e48fabd5cc171756613ab60cc3f18825b04b0881f12f55623eb55903735614836902920ca80311c42339400a243448491d5a5d8f16187c82852e3a4464f3cbb755a5ab4a605ac01cfa320a14d069ea90f52bc159f6adf967ca1d743ac9a05059a0b260ead02d73904ee68128f4ce1f24453c5e6cf919710ae5a12c9cc23732713d167a28f16b67752b499650979422233484b5b53b23a6d4cd9d516da65a30b28fdcc2d12f2685a7e0ca050f7e3f04a4e91fab03353bc5014f2da2b267248b38f2d30314d063c49340ad9b5b34c374fa1ad9a5e527cdcf9b1f416326c64916caf570fa41f58a1ca9274564a4951b992be555c8dc5afda6d66bf27d4c9c135c5673e508850b339d3f569ff8fd5201956f6471844d2b79572e8b3965ba73251ecd1fd5f3347d60ce9d29178ae8f4dc4ba35ac1a7324b76a3d9b22a0b34164d5d5abd9b224ef47a159c7a14e41648585ab1a7526ac28e5d8592395593e03f9262b5fb52acd1f57bba6e642dac6ad3a92cce44e46ff4f6d9be63db2774cd312e7949869cd8d9126d64e0cd1fd3a52e0245e69b898592e8f409c8e5ce17274d45f6a559b23a6d65c049d298593563)) (q (ReplayFast.packedGroup 6 0x43d463896e5279e34e49cc8d4d26d64e949b8902726e6488c70b98592e0251ec6c099491ef64ef47bc97ab291245b2d2ecd8d272e4dac9d29371204e4dcc9118e1730b25c04a55907b302a6974829923b2ca9546e16d951aaad736bc6be981928b23d046548c172bee319c9d1991532ea3ba48ad8a0b0e7235145069167083a54348fd88d5142662e470f9139119637bc70088df15a603245028d31306a55ac6988a0d01924afc20e950d2d46699cb088a0d06b66064b3683cf07a62814c7799ef1b5e35f4a2c8f411952305cafb8c6727466454cba8ee922b635148b391fb11aa284cc5c8e1f2272380456988cb01924d04c9b95bf0296524c1e783d314261074064842f07f60e84c5d9473298a5482a49d24d0b3a165ca4988d514260ea41d683ab3572462aa49cd8d272e524c9718c2d0d8a253ca7396f91dce521a95fd1a5140555aeab58d8d272e4dac9d29371204e4dcc9118e1730b25c04a55907b302a697491d92bea90f521ca6295daa3f728148fd981901926da4ce88a0b25465d24cd5994106e616a4ca396ff1e2967464d899ab328216a496a5b6981926b845065aa394260b8c29595272822130cd5151fba3f610740648a052e926da44b8977d326e207440f912728fa6744b839782b3a328148fd974936d225c4bbe8a0d368e280adb4cf412e9247ec20e981901924d045028a132e526da4ce882912fba160c0a7859d0b2e6aacc3a8373108a212c42495432e0e46b2aa1ca130b065df4b4b97912a863ae404c8ed5353e536ace8d81936d226c450991391c023d04ba48e1f1b5e47ec6988d4528b2305cafb8a051952282c39c90ad2dea267ca9f884b109236344e489c31bde48ec8fe895b363e30b4ce88a0523f63d04ba49b69303226c450590ad10ba459ca9f8def142644e47008e1f1b5e34c46a2945919524d3ace8cd7b25fa6a2cc8a99751dd260d48ad93e4b5570a444d88739215a267c3b9877b2ef643c481695cd2ac6692e80894d72012576ca0297392c4246eac3ac9b114262664ca396ff2b3261d492f8f26a7cb282c39c89b118ce547463890eb27c94bf660b8bab214d43aeccf90eb317d6da650991391c023d04ba48e1f1b5e47ec6988d45083a6064a2c80c92682305cafb8a05195228346be950d22ce63bc63393a336d20a44bee8583029e16742cb947325fa550cbbe9937368e207440f9107175251f421390a7344226644cf918529d631c46c699751dd2456c9cb9a4b18fe321cc0b93cf1a7252ac6a69701206e4e949b8902726e6488c70b98592d5637bc8ac8d911b026aacd035b69982e57dc63393a3141a459c20e950d1afa284c89c8e011e825d2470f8daf23f634c46a2981928b228146548a0b322a1ce4cba8ee922b66da47a099d10b2e16746be981928b232a460b95f718ce4e8cc8a99751dd2456c506835b140a63bc8b3841d2a1a284c89c8e012e92387c6d791fb01924d04b51966d33de0f4c1e796c1284a46e46169abb18e25b949e7939925c636341d483a50756462c8839ae9097e56fcbbe948720de5ee2ce8cd7d303251647a08ca9182e57dc63393a3322a65d4774915b141a0d6c8b3841d2a1a284c89c8e012e92387c6d791fb01924d0450298bb2bde49348f78427085e5df4ce889791b1a30b49cb8fb4b6d36884be78d8d231a4e5cb0894932efa6d1c5d490a718e25b949e78d3929563534b809037274a4dc481393732446385cc2c96ab1bde45646c88d813556631ad25c7730ef6692c8285543af2225e4aa152fd9426160c0a794731e82032420e97dd0b2e16741488a0d06b65434b9496a32cda4bf413a95db041a54bca6b98f92ac26da2a49d3a3322a65d4c1a8a1322723804bc889792a4e30b4c0d9abb20f631c4a5596e52e0234e481b8d4d274a65249b88d81204e3644a499372a3731b148fe928b23713ed69718fb4a3f71074c0c8f4101924d04c6c97dd141647ecada89b131964d5c50155b5b1b22834af78a02a3f763648fd83732b6947eec0c8f412682032420e98d92fba282c8fd96f51b1a26c450991391c0235146988ca9182e57dc63393a3322a65d4c1a94591dd249f463e922f1c3e36bcc5d93ed1d8a3c5cbc8851b0a5229648ff835b29c947fe6bd915b23fe0a5ccc181bb1752613c61f90a732426474b7298551a723ec499b8d8127d23644b808f2d311d47fe50289b114165474b7a8d8d142644e47008ca9182e57dc63393a3322a65d4c1a80c9245e387c20e9127326e36bc13491ff2e7209eca5d84c5331662fc826939720f64454a559701206e6ac4c2c8def2e9644848f94f17aa4e3634c0c89b1142644e47008f4101921074bee8a0b245e387c893830d1b5e4fb46a29459182e57dc5028ca91d8a47fc14b94e517520d6c83290a71af6052cd45933918ce64541cd8c7132ea3674b728ee9279e456c9cc94ab2e0240dcd589859365637ba8ffcd8d1362282c064922f1c3e36bca2c8c172bee2814654826918ce52ec9d195c72c8e64549c89975306a42cc9cb91ff1af641eca559701206e6ac4c2c9b2b1bdd47fe1ad94e4a3f7284c89c8e0130323d0406498d9245e387c20e9127326e4d04bee8daf3176516460b95f7140a32a45068d7d22ce0d6caf7924d18ce2ea4213842f2746429cc8a8c7132ea5b9477493cf22b64e64ce88d8d29565c0481b9ab130b237bc4d791fb1f69) (q (ReplayFast.packedGroup 6 0x3ace50780c9141a4314a4f93d51d655ab6b56829714055976505927d18fa31c4b7293cf29565c04c2c93a935624dc4b2e90b7323a4dccc2a92231a766c24c828e18ad5b5ab44d78a050d023d0450780c931b2284caa388e32e0a5d4ca9f8a0d293e3c74a378a0d08320324228846b08de4d048fd546fa00e5a547e8946f207e4662a37d54711c626bc50296951fa251548038f4131b25d4c50780c92a7e2834a4f946f0832257c3409a11340a3acc9a190131d964bdcb9093cd074a2154bd95705ad5a28144af89af0d023d0450780c931b2551c4719705207e251449f967f04d23bccb9c958522865ebc20e923b2876516c7c98f9b224e20ac186935b20ca4c4a8a1c93f128a5ab4502895f135e1a0450780c931b2551c4718a0d2286283c5068419205a551c235846f273d450e803945b1f263e6c415935b24995c16b568a0512be26bc3408f41141e0324c6c8a132a8e238cb82841d2286283ca65841d1e820324c6c97dd25d628128a1d007342268140c3934329ae54bc78f9142ae0b2814b828a0b2d5a28144af89af0d02283c06498d92a8e238c506835b293e3c747e08a1308a211ac23794569f83401c7e054cb940a257c4d786811e82283c06498d92a8e238c50694cb141e3d0406498d9135e551c502895f08a211ac227846f268209a4ac2864f2979532e8039a11340a060c0c393432996083c8175341941a061caf090c533dd5ab6502895f1426551c47196ad08a2551c502895f11c65ab4237846b141e0324c6c8a05083a449cadf830d2681515e5078a0d06b667bca2b51fb84d24c948169584a683283c832970533dd551eaa38a0f140a4d048fd8a111196257c4d78681258250bc8559a4b29ca282c7a091012b321d143a195ab1e294406d2589712a8e28149a091fb14226064465895f135e1a04960942f215653945058f410522283c06497bd133e3f44481919921e255ac40f9101340d551e502934123f62844c0c88cb12be26bc34092c1285e42acd2594e514163d041488a0f019263649f6826934225ce44a2893f28b63e4c7cd9547141e0324ca05547905a1ffc480919929855396c0c89af0d023d0439c98cb139a3f44d218a0f31b203248cc82971405692e50791fb142226bc50286812156692c7e894e512be232c9a08f412a8e282ca0e95990e8a51f4aea95ab34b950767a080c92682551c505829123f628445029a4b135e1a048558fd129ca257c465942f258246642d391fd0da248ec7d19a06b4bb48eca4c8f812979551eaa382971405551ea7291fb142226bc4658739140a257c34092c134963d0406490ab1fa250bc9a091990b4e47f491d8fa3318d692ea7291fb142228149a08a0f3032232ca1095992fd6657c7a089af215a282c1488a13029e4b2496187430e8a56ac79354e5a3f6284450293411e82636450780c927da5c14c6c8a0f141a0d6ca72519992be09a4d0895851f4648ead08da0504d147ee8fd8a0ea38f1dcc76a52a38c5a414291fd5990e7248fabf4d9f72fd14cf62d485a71f1262e44a64ed5b3fe3b5499e58b98da21b2cae65aef9c3e6ac28e5d39932924dac8e5557b941a1064a869a1f343a545cabd953b0f165a8cd77556b8b4e16a4bbe51fb819210748fd88d52ad626c4c5c842d2df60c049518a0b0e72471c98a58b9b03247ec46a8a133172053c2c18f4101924d04148956b2e52107450297dd342202648cc92c933fe696c12594d700625bb2d08d341317247ec46a8a132ad62814d08981911aa3d041488a1313625ca44708ad30e72692c4ce95cd2022551ca6b90092bb65014b9c92a8b4236844acc945f14056846064841d11aa284c0a79a11052226c4d2e9011061a414cab08625283a41428e3ca1306e64194a7691c6a3332354509814f0b060a444d888e115a61ce4d25899d2b9a4044aa394d72012576c11794052e721e3c8cc5a5d9e82284c14897292a8e535c80495db280a5ce4954541d9426160c806908f2dc24624a0e83b9075e54bc98a5a4b852226c43b9977b205a1894ab19a4b20a5603e5018431301d62e6c0c956b14165bd46c689b11e8247ec46a8a133172387c89c88cb1bde380447088df15a6516460b95f7140a32a46d79a5d1d463aa480d950718ce4e8cc8a99751a623ba4875884b2b9a48ecb2a8d7b10ba5decc3299c1140543ae6a28c172bee319c9d1991532ea60d450596f51b1a1ce44d88a0524d653b4a6189c921d642cc9cb936b274a4dc481393732446385cc2c9701295641ec9c58d7b3292564c6a68ba932ba34e2d2ecdaf303255ac50596f50e7235144d88f4123f6235450998b91c3e44e44658def1c022b4ca2c8c172bee28146548d3118ce54749d19815322a4e44cba9a5d301943ae6ac8d5b107e43aac06cd45306a282c39c89b118ce547463898152dca42cc69c8fb1301955ae8fd88d5083a2834a86956b085a0c04d51556ba68247ec46a956b2f2e280ada7d3cf35f9472e9d28d8126e251ec8e55797941a4f545098583083a543406491a52f2e54bcda795beb4bb305c5d590a6aad735f4c0c94591e8232a460b95f718ce4e8cc8a99751dd2456c50587391a8a28348b3841d2a1a47ec46a8a133172387c89c88cb1bde380446f8ad3140a36bcab5898f1a6260d4d2e8d311322305cafb93a3322a65d4505873918fa35144658def11aa38045698a0510fa) (ReplayFast.packedGroup 6 0xa444d7954711c626644af8681212e55f4ad552c1a686606450889af140a1a0485594552a8e238c4af92c11426502429596ad141a469c0a784232df664dcae096172df61d143a191acac2f6884a10899f2c2e5d4cb2b82e331055beea0496fb1426469c0a78291141a4d0caa388e3140a28444af89af0d024b0429596ad2afa5f0450293431422257caa388e32d5a3d04abe8a13029e0a44c0c89af0d024b04a04852b3442566439c87452b5659fc7b3884f09e25b3cbf59093319e3ae4964988305b23d32be0c2e30b064f54970970d239a3ae4be080992cae48fcdaa55ab91c656643a2967f09e252628d3d343303228444d796ad2a8e238c50590ad28125d4c50780c933554d0ea049343363a282a9a1d819268626c4aa38a1308a2113c8d394092d5a238c8569753335540ce91490331b014d0e506954714265024228844f234e6b82a04ca0f303250244d893432d5a551c4718a052b563d04064934305226064502940914264bac20e95470896053cb5688e32fba6794bbe881d103e51f4b839782ab572844b4a953f0fd24fd4b7f9947235a56aacf2ca13151e160cbc8897925c26794b9995990e725bf2b99ceb9083a03244d888e30b0668844cc899f2ea65ccc471877b0ee643c4bbd95cd205a40fab99d7332a5e4c541dc862d346e4b1281fd0112ac650d2ad5cf412b321d14ad59498a8135024507542fb3363e82a04d409142226bc50286812156551c471895f25824d0cb5680c9285e5d24502895f3032284c9a1814f05225ab4aa388e323fa1b1481f86d10d96497c4af88e323fa50847e8923b1f46444292fd5990e8a51f492f91ad1fa255dcbf58eb935060b6cc41542fb03228444d78a050d0242ac4af954711c650bc9608f4105221ce4856920b1fa21dccc0191fd031213c48cc5803b00648eaa04ca0f1426551c2278451089628342119343029e0a44b5688e3140a160c9ea950d286a5784adf80312812467436286cb364e566439c8745235a55dc9f25b279e82551c5099343141a6c9c5d48c17140a238c2118451089e5ab422593d52b7e50243628c2d309e50d4018919d06b6459c2c18d7d3032516465490a72bee6a2c63394eb32ea3ba48ad8e1f22722a3cc77814f1c0236bcc7c966d1e82551c5099343141a6c9c5d48c17140a238c2118451089e5ab422593d52b7e50243628c2d309e459c6be981928b232a485395f73516319ca7599751dd2456c63898ef1c02602cabd8d8d29424e5c9e794ab1e82113c50693d52bc211448d3844b1c3e44e421198191b5e5f74b80859d0b2e40dc7f993a51bde45e2b36db6b279e4e64b368d8d29565c0481b93a526e2409c9b992231c2e61646f7846b08ce495cc9f839f25f94f96cf29a82a5fb55dc970566db4420e94b365b27aa726c9ca1a5343b032282c39c8d452d5a3804509954711c6305cafb8a051e8232a4a2c93431362644c97e96f5215a36bc4e489c335163634a9f884b10926454ba48a111bde48eccba8e1f227247f4774895b1a6260d49f28a051e826064505954711c64d0cba496ad136242b44258849247634c4d8f8c2d142654fc50891391c3e37bc6d794591a8a3804654885d22ce4d3a9f2cd7b22b64f928a4d3cf20f65b947559148a687283caa3934309e260645028a0b0e725ab447198c7141a6064502954714265ab4505934309e2602c8b38d8d1e82165c2ce80c91c3e63bc6be94590e7238044718c172bee32a489c8c672af64e8cc8a99751dd2456c9cb8ff31bde4d02c63ca110d0226bc4af9421215647f47e8923b11c6282c39c94211f4626bcc635341abee4e8cc8a997522ce36bc9b593a526e2409c9b992231c2e6164b8094ab279e5b9463890a735762ea461691a50d8a4a2a7f9ca8f089e1144506835b01921ce44d7846b08e23fcc9a092572bbe50d4adf942533965584a8f90eeb017108c39c88e326b26884c0589cf1422555ca1a97eb23fa40448a25343941e28347a098192a8e284cb568a0b2686459c6c68a051afa1ce470088e3182e57dc65480c906b647bcb2e8f4101922834c0c954714265ab4505934306b647bc6c68a0528b2238c60b8ca90896387cbbe964f18ce25e4c8a8c2d32ea3ba450691671afa456c9cb84232a1a284c89c835b1c02305cafb8daf2bde3ed2b2eca111bda1a044d7895f28424b04a1790ab2afa5d6c7e88c2d23320a5c5d490a7309e6a2cc8a997530325164774915b272e3d046548daf2e924dac70f8c672cb94d0e211873911c64d64c0589cf1422283ca1a979d01920c34a4f56ad941e0324c6c99411e82283c06498d91426551c50296ad1422113c9a1949d0e724fb45058a61030e64b2a4ed3432d5a28447a08a0f019263645098a05083a527497597dca93b6064a2c8f411952283cc6c8c67182e284caa396ad1422593c22880c9083a449c18699711752429ca7599751dd231c49a189b10896387c89c8def1a8a36bc7008a0514165b94b7a951d33363e8469895351a723534ca498bf0c5a51d29a1d8d9141a57bc501564fabee319c9d152dda732360496e555788a2555cb41964f28695ab67a08a0f01926364509954711c6281434089af12be5ab4acc873927da4d0c505818b030629840c39739029e52747599007141e28147a0954731b25ab406493ed0e72282c0c181871d664bac5095007a00e4b04bf096812d79)))) (q (q (ReplayFast.packedGroup 6 0x3f4450592192702212c39c8f6b11965d2488398251859441e8838d7b303251647a08ca92a763064afb95ef14163f44b7a921927025d4c9788ba9214e6a2cc8a99751dd2456c50797491c3e6d1c3168daf1c0235140b79509309e6484b72999b279e34c469c8f2d0a16586c23d99689e5b37b46c6939b26d634c44d88d4514161ce493e8c7d18ce50b4c8e9a4f30aa36049f48d9124c25c047968e0f1c22616491093a92c8e571cc645825b1d26092883d81914163f44af7921927025d4c50784193082280a90cd5ef31b2283c064841d224d4fbe0f193eea43705bc14b921b24313f466be8f41195254ec60c95f73032282c39c8fd1142257bc50689af2b064d64507841911965084ba998411752429cc7a9a8b322a65d4774915b0192449c2cb9107084e3d849a18e1f1bda36bc7008a13368e09dc0b7803b21023d046548c192bee6a2cc8a99751afa4f3cb728c6718e14206d7e8e0f1c2259dc91084d305120784aed96a7310a3b9ca2a908125ee627c09e8f2f275e68ac8104fd1941a57bcd369b46aa77283caf79819141654ec7e896ad14226d1c13b80c9083a00ec39c850b34ae05bc79487bf25524424c07900c9fa354ecc0c8a0b0e726d1c7e89b47141a57bcd364fd1942226bc46594210d0242ac7e8895f11961ce4ba491fd0dc648ec7d1921ca7df0a5c9f7553b819257bcc6c841d224d57be50798192bde54ec46a897114161ce44e6899f2f3a644c506920b14221064c9b830b2c165df403f9503b0fa56faa9dcf41195254ecc0c8a0b2bde540c50893812a7e563c27a99371196212c39c8f6b2d2e523c6168a131bda387c7009b4704ee05bc01d862d1a62351478d991532ea60d450593812a7e3064afb98f51dd236bc50796f513621ce446597cf1b1a49f463e950918ce50b46389a3d2dca42cc7d88d3926d63534ca493e92e0261649d49371204e4dcc9118e171c32383c7088e05244237ccb2391591b2236046c18d7b2872216cc2a9885323a078cc2795931751540e5078f41368e695cc0c94590076284c89c8a0b2a765bd46c689b12b1e13d470f8e012bde64dc6a2873904ee05bc65483f90b2e16741fe83fb0c5a36bca819b472a7618b4c0c89b12bde282c39c8f392ee662e279cd819141657bca9d96ad1bde563c6d78f41368e0fe4316859d0b2e695ca2c8a1322725bd46c689b109ea387c70099371a8a1ce4a848ca91e7209dc01d862d0a1605bc16787bf25525144884969133ee5bb279ccd7b1e72319ca8e96852ee64e8cc5f9915272265d48ad8ea7357630b4362913eaa073064a82961b30fa540cafb962118ce56fc8f293a320261e2c3c49915317e65d49c898db11c650042368469133237bc4249697291e31c4b72999b1f424e5c9b593a526e2409c9b992231c2e6164b8094ab279e35ec03f9294b1b76d1c13b803b02de511c0f2850b31b6586ca829a5714266064c81995f0ae229e4d2197812f9a46a4ce79673367211dc9765903b206570c04983c6a5db0d3c9764ea79362282c39c8c672d0a31c4b2396e5369d3ce65d59b24aa77283cac78daf07f616742cb8a0b303257bca9d8a113486657c79c88e30e725084ba993591bda283427a8e1f1c02284cda3816f1d4e28444d788e3326e1ce4cdb96950dc63f44a4c8fa324393a9e75397e91c1e38448f1848d091e122c91084d309aa4a4cbe8967327fe0a24d629252aa77284c79c958f368e09dc0b79a57141e2834167850b08a20ff4adf807f33de54ec23491089e73283c506981928b26d1c50587392bde3ce4508935922ce690ccaf88cb28425d4c6c68ded1afa563c27a8e1f1c02284c6a28f411952165c2ce83fb1b5e436450888cb135e64dcb4a99b71fa21b8c91d86212439436660c95f71a623a9cd4597e9322a383c708950f32ea488477498352b8e456c83d939729564dacb80985927524dc48139373244638647028df322b236446c099491a9a34e4b728c6718e13a9e60c816f291e429cd628ba9328a6084ab957e9983257dcc0c94591afa28347a08ca935166454cba8ee922b66bf49e796e518ce31c2d7ecd8d22ce6bf2a0bc9cf223a5faa79cca0d2b1e6d1c13b816f0076142c1678f39141e28341679b470a16695c211958f09ea284caf7993714161ce413b816f01920ff4a0b87bf25ee5fa475391092c4204c4adf90d9360d3ce6c3e944731b607945078a0d084616741fe95bf00fe3ce4b765b07a366280abf4ca0d08464bdcbf45417b68e142c50684230076606439c827702de232cd2199b732be1b8c8c69417243a06dc8168479360d62e6c9b88e309e62534c5c8998ab1f3d04da3958f14055ab6a9f9380abdf3d04c6c9b472b1e280a97bca0d01060f5497b5b47b68e57bcb56954711c66064bee9b4731b2283c064841d224d5f76507841d12e226c450297492efa207440f947d13325d4cc208a02b68f3d04b56954709e6281450780c9326e238c4b8977d31b26d1c20e830d2fba060c9a65b47aa8e606447196ad2bde282cc8998d91362632cba999171405644e39c89cd322557be50695ef368e280aac1d8d92b060d6c5075b3d941e0324d9e55efabde2834b56954711c628144b8977d09e64d0e507835b33f557be50698d92bde280ab56d54711c62814c0c96ad26862844960953f2dfe651c8d68f4126862844b5692c130322814a9f93811416) (q (ReplayFast.packedGroup 6 0x60c2b8dc8452e3564ee8d0993aac07211493c96031c024e2e6d7927f2716596c6c09ae11af54ffec299430ae8f4e8c9c25b5786966d5ac9acd3929563534b809949326a5d1ab78d61532314f9ec379afd27ce4982985c10b2089457e069843322bd62deb8f98b72019445e2259a73031e0c542169441222e4c2cb78571f9406041cb8f51b588660b8c9a35743aea62114b07588b934a622ac73cc2b31ce281aac4cc2b140e281460c905d2b116d5e01c9b56ae8f4e648ac936b2e8d59166c09644a2fb41ec8be56c79d565b1a76fca03086e0b8cb06829301420dc476f546193ca1d1ca3056cdad9a3aa28dfda1d2c8d4abe06b80d928253b7e2c182e3085a683476f906d255e46a4d309435029a12f2ac4d91d2b1246fad4ccd4532ea60d49e7907b302e5294ae358e7940a305c94b9b2eb3ff5ca4c934fa1a66e3602754cd8d27d24e6cd9153ab940e25e436297aca2330284a42877b0ef244628fbc8cb2a7559169f096452e0247dc93c939922b24eaa8fbcd8d1f624f7c9b599c92e8f37ccba353aba6d64eaac49ca0308625d9cbeb9929312647da827c6eb227953ce1da9990aecf280c14980d33419426e5d58a03172a52ac9c18d911b024cdc84d9368b5975984c93559f9a8a567aad4cdf32902533c9b890b72b524dcaa09d7292179567e99b994935d64da2da3d3c526d146fe5ca91bf32394ff61ad85a727f946fea66936f237e3ddc90a5747a90252a6a549746aa77257c36289529e8334c491354cfacce4ea48cd8e00a21f283c1ad97169ed348549b751b7941e10a48db56cba2725b2a8a3cdef1422284c70091392885518650386c512f21f2ca3086452bce491c8a38f690d32443ad2dc43126a960666d79b22abf3281c2fb95f8a887572c50652dba6ee4b6ad1ccd7d141a3ba4d1c551baa3640328e3c9cf238d420e507908328866064d2d8a11119626bca678f412a760a44da3827702de567caed94133442267ca6b995f0132428a841d53b368e3d0450790831c3e510cd65981934b6284446589af299e3d04a9d8291368e09dc0b78a0f1b5e0324bb3959f2bb63e244cf8f6b2ea6212ca9f995f183234c401d841d2a5e18b4c2093151752109c85394f3309e30b4b4b8979209246b4bea99610cf24b2c82790391da953ce6a28f41195254ecda3816f18ce696c508981935965d9cacf88cb1f1254fc60c95f7274653accba983528b23ba463882772886107401d94cf135e267ccaf9a210b3a165c14894f31d5237b4a8494a11a723e847d8936b33fe35146a68c6730ae4fa4aad98e6b3ff5c04c1999132336599c9b8902726e6488c70b98591bfe053ccff583394263804b3b9832a8876b2cd2d8a1111963d04a9d9b4702de283c06497672b3e3e24ba999ab2a766d1c7a0816f141e319cd2d8a1130326b2cbb3959f11963e24a9f8c192bee4e8ca6789af133e657cd108d8d10965d4c8418e1f1ed616742cb829104ee576c0648daf1bda54246548d451a6200eca2c841d2a5e18b4a219315308214442138ba923fa429c82494eb18e230b4cba984f1dd260d4a508fa11a726a640b78a112a7e510c288884b1196216cba191ad236a4ffad4ccd7b279e6a64c89919b2fbe56b463f8f8d349e47746c099b524c16a664258a111ed6232c0b7953f288614448fe9049135e267ccaf9a211b1a387c6338ded0522284c700814f353246b47c6974323ba4794a2a87731f8e0cbc63f9a4f1b024984cb681e335496a66509814f052205bc4aa957735324a3c79e900d099e5e3aae4cf1b2b916a66d4c8eb90a2255dad65ca0d1e8254ec1489b4704ee05bc50780c92bb654bc8d28a02a36b46d4d6597dea7ff284c0a7816f27fe05bc8ce975b31de55dca8695a0a7ff510c28891cd2aee56849ff8f23351154360d18328b4b7696c5075a39a79e456cd7e5a5bb4b623547a0953b05226d1c13b816f2bb6083c106959f2ece533c2859a392a1a26c4d4e94452cfa18b4a6b90112f0661ecb8381b92a95543650684192a1968e6da39a5b299e142c46a8f412a760a4413b816f2bb6420cacf976734723e24425803b2a5e1074a2197071e2968e6da39a5b299e142c4b888d51e8254ec148827702de576c1079083141a6654bbe9a392ce60b34a6e5a5baa76284c7a08291368e09dc0b795db041e0834d6f8a02a38f21144ce587bab2e5e0cc3d91c723c967fecff9a5aa9e70784a795a5bb4b65bb2a67cf412a760a44da398d9299e283aa9dd53b11aa282cce89913141a6cf4af759d1abde636450780c9328154eeaf78a0b2a76674450995ef2b065ddc0a59b47141e0324a0990653355674650888cb141e0324ce855839426282ca9d89b12bde1ce4a769753141e0324cd553a79c0a409c70c93a6b3eb280c14b99f4aa7757bc50780c935c22832af7ca0b2bde54ecc0c88d52b0626c4c8998cb31b25d4cc2d5583b68e00ec4b89819139a235439c8a0d0846560c4cf920b2f3a5a8cb29960b14220e042859a57332a6d5ccee954b33f65df2883c849209154ee7a09b4702de09dca9d91071422541450991391bde4864c0c8a0b1fa25bd46c68c192bee3804af78d4519525164d2b850b2c363f34b108c6727466454cba8ee91a6269b4c1a8d7b22b64e5c01d981913621ce413b816f141e36bcba4841d26d6387c3169443274a4cc480d93710f1262fcb975107b032) (ReplayFast.packedGroup 6 0x578480496e5041a50128c6ca13140e280cd96862d0f7e59a496b8a11267a35ec5ca9377185a4164d459385195234c485789b118ce53accba973d22b631c4a3a8f591b5e10c447191391bde5f1c70f8e012a3a1e3cc5f9517231a160c53c96e51a724fe49f399491a9a3514295830123a6549ca08518d99524ddc5038c2d20b26a2c63394eb32ea31c450991391c0246349ee8c1720ba6044da18d3927f24f9cca48d4d24523514da38f5ea2c3282c84598aca7bb281c9f793dcacd34cf46bd8a13365a4b5c50891391bde281c50197c71c3e1efc4d8862d172a4ddc616905935164e146548d31215e47447869669141e36bcba990110da2207c21880d32e5262b49009b6723fa2eacb43927d138627248c190bb22c261b4cba973d22b6319c7ac97732a3a1dcc60b951718fa5b949b492271a7253c491495792c894cf65078a0714066cb499e88e331de4b5c6f78a1114265f1c70f87bf136218b49bb8c2d20b26a2c9c28ca91a6242bc21896db06b65ca4c108d4528c6305c82e8c6718e253accba973d306a36bcc87830d315a5474a8b9815302242ccda19ab51a723f7ac56d8ad14154cf6c7792d714221efc4d8862d052e284c78697cf36aa59a4507991710b240442f6881f0862034c99e956b35ee194cbcc97912616564c8d49527286a4304954838725d14b5e465953f28415f1e507917b2f8d6cb65078a0d140e280c5098ca91a6210541ad843101a64ff4c109aff1c3e6cb45068a0327fa387c5098a0701a66bfc218835b3042105496b8d451afa0a5c9bb8c2d20b26a2c9c28ca91a6242bc70098ef2e0628446f7913918ce31c4a7599752e7a60d48ad8daf221e4694d1c95fb0b2e1674b7296b53036160c0a780a12a5e08bc1189986b65b281460c950902de4fbcbf289af119665b4be79593243614a428d95772f326cb46f69b15059e503cb9c827304f24ad481a9568b65b30b482e8a0726ee4164c908c6730226d0cd459385215e61b4cba8e011b5e68e2d3bca11141a1054503850b27de518c8ca9a76ae07283450382971196257cb81910f2aee55f42cb859d36594b5e5068a03141e5b6e21b8a0700a6284c29582e3052e10541ad80d30602474cb6d98210686165c2ce9411028a4b5c78281e925c215c4ad1566993622664b8395ccae0726bcdaa9702a617280c023930aa8c72844503850b27de6602bf2ca0714262844285816f06b65ca4501989708624fbcc1097e5013a43041e89a7928c609e413985290a36661ac80cd8132025b2a766ca0f2e9b5d345289ae09ebb2794d2a55cf8c4e573ada9d8552c2a4dbad97ca07185a6cba7a9cf53203e6d4aa5adb4d10ee52d2d58d849302d3cf66d795fab4c3280c94c843101426982ad4d701206e56a479e9ab0a9b3272c4d7923d223a530ab8aca0b2b32556aad0cbab2b1230ac60c8a05172a668cb0a95a0a0db41b45014fd5ab1205bc0298fd4a7cf36349f359df85c610b4503816f052e034ccef8053304656b4b8a98bd04d245bca6c8f5d03ca3b34c9793490afa59a2a67ca0b2dca273c69c950d1a9a533a938d6e524e1533ec5f91ca9fab30645ca936f2b125aec7ea59a398322eac5ca8c2b2b126d1ccd154819b1a459ca555a0fac6a683ac68ca0f01a6013cc685b2faa126cbad44da89132d5b2eb809ab1206e5b2c6f69480b5f7282c21882932ece63dcd7d54a98b06034cc7b97f0a90337cca4094a9299e466c9b88e01274d484e05085832425429e63f8b95183260ec6388c8714162814c0b9997214e42a47b99b5ca92b2eac63f8b9520ba319cc8e8a0b292a531ad44cacd133946768ce9438b5635c0481b96ab35626364a5458d1941e10b4c68575b8b4e6112da3cbab1406687cda355a5972a5692ca6d07b29e23aac7bc990b337143a65ca90e929415696ad2994d29416736501843314260b8c2c1976701425b84d6d55fb941a35f483d9ab4ab2f42d46435095a6ee60ecd458c6729d54c4e0c88a0f1406034c14997d72ece10c4a209b4d1e1e4c4cc258f5d2129451e7008def228e49e4b2d509580b6425491559ad940e014c14b982302de16742cb99ad2b2e284ccaf916f337e55cad5aca131c0244e4d7e523d8daa48f2860c3612181478e8f19677356a57ea8e5d07b239542c6858992119526d0cce6975b182d4b8650982e30a564b82badd5092eb54c667e29318ab436154d3296b2a053105c13c9028ab4b528494b9a6518325692a86ca0b0c661e2c996523198e2671c918575b98ce60429f7c16f27dd485e6c69167242d664e88a9992a33b3aacc854eb9972a4b6c9189921329b2ef45dd96bb0cc26532bc7cc87332d3f5614b852b278a3f52c0eca0301364bcc82a981c9e7b5b2c6f650dba2ce51ea99ad95f26693a7e2858e9f058a114c7d590daa2fb363469c8fb129e23534d9199492956541cc0d56b7a32e4e5c6f78a112d6e62fc8be528f89b24ba2d52d0c5082a103a7e3d59f1b015b3669d93372d993da65069a69074a643ab68d4ab30315a1e50180972d0e5b427a9cc17172a3d4c7b451dda18a5fb27c6cd3132696066c6c9818b26b4f3cc9a590f882a643acd7d439140666bcc0d5a358dc268d2ad6ca0f3046628ac7ecd911d4a3d0a75ecebd2861429e8538c71172a321cc0b98fd294a3da2befca0f1d3b10ccbf6506d819e41b2c18d8311d3a504ac18c42d2e52))) (q (ReplayFast.packedGroup 6 0x387c6a291671afa36347008c7d322a65d4774983522b64e5c938901d175642d485496e5229234e4a4096cb3002319cd275211a42210c45075211941e284c9088a0d14064ddcb349b2d2f3e1ce4962943f35164e145028d31215e1b143df8a111bde25e470f8d451afa0d6c069982135fe3d5c4a7979918ce53accba8ee9306a456c6d795fb1d4a6054a0f96a325054b167788431141d3bc65078583141a0284c0291151422142c1678979082a0d6c0699aff290a20b4c87830d2a5e504c77897f92a564962908d27d2422280c507843126ee28345098c672746645463e90b932ea4e1c508850b059e44e46f796692f3e25e470f8a031c020d6c069982135fe4b148c888e32efa68e2962d79f26ee319c9d1991518fa42e4cba9387303635f4d96937718ce4e8cc8a99751dd2456c5088def1c3e351469898351e7948469bb9669287e6a2cda899752f3e49f463e90b91422284c89c8def1c3e38046338c712dca36bc9085a39983236bcc1d9345347149c66be8a0d1b1a3804c0d907b2902319cb658c7124e15e7e5018a0d27fa283a783ca0b028e3c1cbcf92c4a94f62fca5387bd2b9d6cb67668a0ca29b28442859194b4bf535cd2f5211a70e68e2b34d669140e601c5045669acd2282282bca0720ae48440a5900d2b7e4532a17cd45285d59a65038a132cd26364d968a11141e5ca4c5e8a03368a645c1b895e0b17b281c5099b2d142259a4c6c8a0f22f6387cb948daf227237bc6549377185a4164d458e011406645c633837106b6608c63894eb26fe35ec6a299751dd2456cc5e96691426281cc6c9b2d1422283c501991706b635ecc119377185a4164d458ca918ce4dfca7599751dd2456c06982972e526984acc95511eb226c43168fbf1a8a5d4ca618c71086245ec70f8daf227237bc6c68e012f7e59a45098a0731b26cb45088a0f1406645c1ad8d7b30464ddc6169059351632a4633937f29d665d4774915b2e520dc4af09a611a8a31c44d8862d22f6387c6d79897282662b4b728d312a695efe60b91612a3a1dccb7293cf33364e6cb5b9b232f7e426ac5eca0518325424c4b905d3022504cc569b4318fa49f4ccd9b2f30aa5b32a9ad8351426284489c8def1c0254d469c8d4d3292142cacc98bd24f6571a8bed83522fa54d2c5ed5992c396986b3498d9141e283420a910f14056cb65038a13365a6984a2f8a02a0b71b44afe5a61940e6cb45058a0f1426083c1069a60a67f283cc4b9970b65b6cb4b348a0f31b2281cd958a0502de4cfcda28a02a67f32a49bb8a07185a4164d459385142659a4d96933f3656306482e8a052a126484c36997520b605bc39c927d1af618b46d78a0f135e63646c68e01317a37b48bd850b1c3e319caad961d3022591cc0b973f22b64e5c7628a0f14262814cef8a029d8b35149e794ab2b5245646c88d81266e280cc2a9917312e64741b8941318f962f66549377140e30b482c9a8b270a284cb349b2d267e6cac60c905d140a5424c90986d32ea416c0b7873924fa35ec6d78a0f13c62b4c4f089af31b238045018297322e10c406999df312e09a4aa88c672ea60db4c5e8d451dd2649cc1782791eb23b148ad8ef318fa5b943c394b3323a666cb6198552d9a387c1858501307152fea559949297e56a299fd669141e636420a910f14056cb6b348a0f31b2283420a910f140559a65038a132cd2566439c945f14053c36d2293e6acd3283cb348a051e1a232c508850b142644e46f79377140e30b482c9a8b270a32a469890af2a12306482e992130da65d4b9e8a0327de05bcd9689b10c5a3634700989722f65ca470f98ad18ce5874c088fcd368634e49fc97951f624cfcbf28a04a67f35eca7894ab2be64e949b8902726e6488c70b98591b5e5c02786d377140e30b482c9a8b270a32a469890af2cd22814a848c1920ba6484c3699752e7a280c50993ef02de6cb44d8862d1c023c34be78a0f1b5e5d4c2189897322e169c2cb859d1c3e319cc089b431a724fe4bca8fb1267e32a49bb8a07185a4164d459669140a542460c905d324261b4cba8a1314066cb44d897cf1e1a5d4c5079897322e319cc089b431a6234e49fc9385215e5cf4bca8fb10b4e387c6d793ef02de18b46c68e012ae637b42859729315a66b4c608d451a9a58747e695932b8e35ec83d9949320155ce6548b9526ee281c6169059351659a4502950918324174c90986d32ea284c5019b2d13625f3c7869753141e10c4c8b85970b3a319cc089b431a6234e49fc9385215e5cf4bca8fb10b4e387c6d791d127de05bc31682971c024dacab98a0f140e284c7869753322e169c70f989701a610c46d797cf27de05bc700921b2b265d34b1d990f35fe55dc0ef8d4532da0c1cbcc895d318635349f398ad1ffa1e1cca489c9294d55ce6bd94f11da665b4ab993e722de2eac02999a4a67f28446f791390a165ca49b593e7315a66b4b0e8d452b2635346bd994929e23b4cc0d5901a9566402b0ec1df2c3a4cfacd2d9a52b3d3b4e6c68a132a0e025c76998892c4e52ac9a4970107c660ccbc099eaacd3283cb3488e3267a35ec5099b2d25ae284489c8def140e280cbe38e1f0f7e26c4316829726ee30b482c9a8b270a32a469890af1b1a10c406997291b5e319c954947518e253accba973d22b64584a8e918d317e541ccfa96872c4635141b8804d326a) (q (ReplayFast.packedGroup 6 0x5214baf55b385c66274ad9590b972a4ddcc1d9a8b30da65d4c1a8c7d2dca34e49f38d4d266e65247bc9aeb321648cacd9c17733665a6aba3cb9526ee3064c1d9a8b30da4e14cba93871dd2456c6a28c7d2dca4f3c9cd926126d636049d2933726e2409c9b992231c2e6164b8094ab1b3a64ccc2392d1246600e4b784f37acd25e7c4bc8a0301a632a4a9d8a090e7228442858a132e526cb44d8862d227237bc70f8d8d172a4ddc36287bf1a6254fc4708f371a8a2eac63396852a3a5decbb9969327465d1cc5f894f0dce42bc9c8881f235a6bfc6d795cd202635ec4ce969b22b61dcc3b4876d322a419ccba961d24e6591cce3934532693cdebcf9669365a54ec504953f11c21efc362897914061ce45098a112e5226c4316989d2ee65a4c4a786e7103e20948d695cd20262674a7690091e6e6acaa9fc6c5136242b487b884b248d519e2f69466aa77283cbcf953b140a257cb3486c51406232cd9689ad01a628244bc91fd0c5a54fc3df8681342e6364bac95fd241264dc40e9aff30a26334a3e9072b6671c743909b32aa7759a4d96979f2a7626b446589e52b6e207c40e9131103e4274ae6553b9406034c6548431365a26b4bcf8e1f2cd2380450993771b5e54ecc6c924926ae4d541b68d7b243a608c504521d941631fccb9858301420a4cc17984518564b6c5048c67313a0c34aa995992b926a2c638937f0c5a3514c28921d21ca3d64a149975190e34c4bf78fe3183223cc8c492b92e7a41746f69a993686456c8be582394065e7c069953b31b24d5c21893551a623804d9698231a8a49241b683712d36590c93589ad298635ec4f189e119526cac60c91bf3076319c638955b294e4ddcd459385215e49f4d96862d2f3e59a46d789ad1c3e36347008a1318fa6454cba973d306a456c83d96e5273634e46a699491b024fa46c895a92eba4564a168d9d1b3e541cadd964730aa228444e990b2c966474d91905d1bda663461551bf85261dccc1795531eb1608e0699357135a10c4924836d06e25a6cb2193551af636bc6548e1f1b1a2e549bb8301313a608cc2899ed18564b6c63e8a0918ce6cacaad9a8b0c5a49f4c8a98f518e230647f18d3132ea5b9490a973d1a7253c48ad93f927362eacac39a631b024fa46c895a92eba45648df9226aa775e7cb348a0311966cb4509953b2f3e59a44658a03365a284c171989d268e4e04424884b2092491cc748a08aa7754ec9c0884b1092412492398e9141154ee4bc88cb2a76034c2188a0b358a160c1498a090c5a543cd0d911505b60b849af8a0b0526034c4d695992a5e092c12e94d727423dac80898a91096412480599610cf25f14d17933120723b54806535fa9fe40e4a5f88cb2e964d7c9235a1b941602842c180d3086226b49a3960d343640440bd830d31525d4caee959928fa3bd4c7b87e91dc240348c3930eaa1f51b4a879248a97f212cca3574b8daa41248d6974ab2e7282c14980a12fce160c218945f312e65caa87d5992bb94d1e2188a0b01420a4cbf39346b4bf697ca0959c7b38e4b6aa16c9ad0e7218b4a1694a71a6250e28becd8d273634e48be8d4d2a1e571cb2394beb31b142cb0e579f941e280cbcf9b2d2cd2284ccc6830b1406034c2188a13325e282cb0780a105265104bf391b5009e43f48bb832336516636cc68a0b0142160c218830b0b4e034c8358a09136261443169307230e0a4cbf3924932de510491a95532e3a3d64c718fbf319a4624cc998a6b31b282418585a701a6614483584310c5a26c4a998fe3260e4924a20998d0862034c2d3830b20d64924a2083712cc226c439c94c3139254443168979270224ec4f08fab08961174272970d3332232c39c97c6b333281499f803330c66664d598fbb0e5a1c9c9484fab91963eac39c830b287a40c4be38a04b31b28442259030af8f5f1ccc6592fb65a280cbcf9669142625e450482e30616169c069985120d626c4a99873929da64bc18585a701a641ac4d887392a22232c9c0893b33e2445cad68371331a2814280989d2e1a5632c97ca1108965ca48189441325e5762cc6c73913621efc34097ad331a5f4ca89579f94064ff45075b2d941a280cd9698d9141e10548875b2d94126cb45018a0d2cd2284cbcf897924221ed436c98050db2682cd6299a92faa448c7ae5805b50a6bfca9296a91eae282cbcc858301420a4c78397f1141d484650192110862283a908ca132cd228345019b2d2f3e4844d628a111bde282c05082932fce160c65489791a8a35f49bb98051de20b84502943f2da61b14d9893fb35fe34c4cba8f57129e3ba4c1a979922b63c1c5078a0d1426160c70f8a032b263a9479e5ac59416028414997e70b0625e44658a0f2a7610c420a80d3140a6014c879aff290a4454d62952f2b7e20b477c95632b265964a9552119952280c9088739195259a4d96979f12f2387c6a28a031afa28347008a1326ee26bc4659a43141e36bca9d97cf36aa34c44e489c308621054069990f35d2281460c991725164734c1d85970b3a1b744ae9a8b270a42bca2982932cd654bc84a955b294e0f4c1e795db32ea4e448f19739306a456c8dd907b362a6bf2a29d669365a5e7c4bc8d31172a4ddc465953b183260ecd459385215e690c4e189c9141a283c20a8a0301a61ce44d79b5508626ba4a2991cd12ba460c50998211b5e) (ReplayFast.packedGroup 6 0x31c46438ca918565724cba937727f62844b3491391bde5e7c70f8e01252e34c4b9e98351b5e2eac8748d39285e3c349f38d4d32a964967748c1920ba665ca178daf324a35ec9e7939b24c24dac6c093a5266e4dc481393732446385cc2c9701295636746cf95072b762274906592586b64694b3595bf2a5e0e24c925955b2aa561a8dad89d23695b8ed7d96e32b993c3669c8f0c9e6f284ca9d8a112e526cb450489b12cd21ce479b89e50db26a14bc498070f6a1f2c7aa8a030c8a191caf384313132573496a97cf26ae405487b869904c2097c12d825332f25a9c8049067013a64940fe988924ed3cdeb34979f1406034c218953b14121ce45098a112e526cb44d8862d12f23cdcc6c935726aa645ca6183712d3652c4bb7962102624794cb8933f2b7e1e243b4876d00666144c6695f92f4d5dbe65493772cd26cb4bcf953b14222824509972914063cdc39c89b101a663649ab94c329623064c1d9a8b322e0dc4b4d8c6729d665d4638937f08624d546bd94ed1b5e49f4285862d227237bc70f8d8d1c025dbc63e96e52e7e456cb668a112e52645c1b8969b01a610c49aa935714121ce428589b10c5a0b8c180989d30a24dd4a1a95331fc6654c92195ecad9b35149e7999b27365b34c0c98552956541cadd9611323a4174615961d27ee3f32a58c0d3086263649aa93570e7226c431687bf0d8a25e4bbd97732d261da43b6913d0dce64dc38c98510bee4efa79bd6692f3e25e45018ca92a76282439c8a1314225ca4d9689b10c5a37bc70f93771e6e3064c1d9a8b18ce4dfc63894eb32ea52c47ea899d29da564cb108131026e5a4c8f297390f121dcc3b4876d0ee2591cb72973f2b660d6c1b890652d366b7c808803330c6414cbd3928523d61cac32698ccab6736bc069843114265ca489c8d8d1c0256cca179397322e4dac9d29371204e4dcc9118e1730b25c04a5593cf1af64694adf90ef2181564ed96953b141226c439c8fd5133a32a49bb8f37183260ecd458c6729d665d4638937f24fa59a4bcf8a1114265ca489c8def1c3e36347009593185641746d7982106b60dc46bd8fb11a8a3ba48ad976f18fa5b949e792611b024cdcc2a991d343e6874a668fcd2b8e3e32c10cdaf2b2630ac50994b12a762844285979f2a466cb450489b10e723f54a7688e318ce3cdc60c8a03086232a493e862d227237bc70f8d8d1c02645c2cb859d304235eccdf9810aedf1dcc85e8f592e7265e27d8cd7b1b5e54ec5048a132f3e32a49bb8c1930766a2ca75997518e24dfc501927d142244e46f78e1f1b1a380493f989d282631f4b72973f22b634c469c8fb129e24fe49f3936b32924e94914937130aa409cc8e9373343e68749118fcd2edd66fe0698a090e722844285972905c66274b9899bf33665534a998fe32bdb464480695ed203251a2ac9db2d2a7628244d88a132f3e1ce47ea94ed296232a49bb8f37183260ecd458c6729d665d4638937f14062844285862d227237bc70f8d8d1c02625c0b7961d27ee675cac98fcd1af636bcb43837128263ba4b72915b369d5a1e06984312d0d3f56bcf94b111c2237c65493771e6e3064c1d9a8b18ce53accba8c7126fe59a44bc8a0301a610c4a9d8a090e72284c5089729365a26c431691391bde387c6c68e012ea6212c9ab95cd1b5e40442fc8fd51a8a3ba4c9a981f2c4204c409b969323ca4024b9c8789013a591c9a490ef1af6456c9cb936b274a4dc481393732446385cc2c970129564f3cb72876b0ede5d7ac0fca13365a5e7c70f953b142237bc5048a031e6e52c4ba988e12b9a034c9ab85970b3a3f546a28c1930764ddcd458ca918ce4dfca7599751dd264d46158daf11c610c493e87390a1626c431691391b1a3804a9198211af66042877c59d0b2e43bc1c480392c6a649412e9446b0236044b089847303d6046c1d937735164dfca7599751dd2456c82e8d4518e26044c0b93cf2736426cd1f5821886228442859729082a4654c1082cf208e40349818039070e4304c15969b2ce25e9ac9ad0111b5e32a49bb8c1930766a2c63394eb32ea31c406984310e72142cb9489b10c5a44e46c6816f2c3a64d4218850b234a6084ceb962102625a4cadf973934f24302c9acd7b22b65a1cc0d99d72c4204c4b4991e520125ce43c490ff2c8e083cb728d313269675ea9199d69fab5e7c5019b2d296236bc65493771e6e3064c1d9a8b18ce53accba8c7126fe54ec50487390c5a284c50891391bde387c6c68e012e863b34b728d7b2e7e456c7ea9621026e47943c49647272e4dac9d29371204e4dcc9118e1730b25c04a558d3129e13f56a9d8a1114125e7c7668d7b26ee3064c1d9a8b18ce53accba937f18e25b94b9f915b18fa284c93f8daf24fa142c89c8def1c3e3804a918bab1faa615469d93f927ce65246989228a96332a49bb8f37183260ecd458c6729d665d4638937f2cd25e7c50180d3086254ec504873914262844b949b2d136218b489c8def1c3e363470090ad25aa5f3c4cf8daf109621249ab96972092165c2ce881f235a6bfc69894b1202a1a6487c8d7b2e7a58848ad95b31a8a60d4ba384310e72142c6c68a1302de58749fb9adf1f9a571c04e939720f647249b58ed320195d1e6158bab2e8e5ce47ac92870ee662fcb72990b2b7664d2ba3cc2b12f2142c6c69979201202748e497470ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce44e78a11059e034c20a8301086614acaa780532d7e3a74cfa96a506d2509caf096dd333a614cbd25a7192f21ce44e797eb3442213c4289049248e69c487c9b2fac42492ac86cca926ee281c616905935166d44cba9669141263d45088a1322f6387c79b8a03052e282c93e8c7d141a44e46f780d31afa38046338c712dca5cfc8ad990d11c66cbc50180d32cd228445098a07052e28347a9852b2a9e014c8e999f51d3a0da482b4f539b5e32a450180d32cd228446f78a091426281c8bd990d17561efc4718d7d172a4ddc616905935166d44cba98f518ce31c4b72973f22b6387c505927d0e7231f489c8a0d1c0235149e795cb1b024cdcc2a8f53185a281c5068a11059e2e54a84991d21765aecd3b4f53af563d4ad97ca051832142c9f7816f312e4654d97904b30aa34ec9ce8daf2cb63604d848433352e4772b5fc4c501a60c0421999f521865afc75e91a8b21b35f49bb8a07185a4164d459b5132ea63d46338c712dca5cfc8ad8e1f141649f439c8f37139e31f450682cf142644e420a8e012fd66884bce9a6f1b5e213c42890e72fe640b474e8d45279e572c6c0933730aa6434d53c7390f7e48ec8fe9799249634c4b108d39265e35343c59aa6a0af578482b5669941259a44658a0301a62834a4c8f372cd24d6439c8c7f14161d0c3a288cb1c3e35f46548e0126ee54ec698979f18564b6cae493fb32ea5cf48ad911f1406034c50683012349447e6a2911f12f246b4b4b9835183248949f5905d18ce4e3c47788e9332e6534ad08ded1c2234e47c78d811b5e510aa4cca0529321b1494591a4a9332814c77895f1e6e4d6439c8a0b05261d0c3a29599135e232c06984151426281c0a791ad23fa5264abe95772e4a619c42796312c5e4bbc2cb985d319e424c0268f11259248ac7a68f27050a3c8cd8c93b1276641e47a28326af3f3cdc9ac8a030e725664a2f8a12aa773cdc9ac873914065664509945f140d6a264e78739351159a650193fd141956beba995aea23f25e49ac895f0e8646b488f5a5fae52282c1489a5e9e6f283c79b8a052cd254ec504979f2a7e280c2188a1314225ca43da98070e821b644f29b2d136218b4a308a0b01426a14b719485327a5c4c9e495e723d61ebc3e7930920a14d56149906d268d54fe5078ca926ee59a479b943f35164e14a9d8a09140a1efcbcf8a1314225ca4d9689b10c5a44e46f78e1f1c0234c48578a030862034ca9f98d926ae645c9aa8daf06e235ec8c398d926aa35ec9ab8a05365a28244d8862d0e72530c5d596850ee65deab42d53b141249f439c979f1b5e63646548b9526ee59a4a1f9a8b270a281469890af182e6cb44d8862d1426284489c8def1c3e36347008c7d322a65d4b9e915b18ce5a14a8e8c712dca34e4a7893f91d525adcda98f8ea30f282c63f9b310b060284149997518ce5f9cb9e8c7132e256fc8ad8c8730a24dd47f19187240a605c69c94f127f23aa4d3198e7247e5784ad89561289954fe50180d3086232a49bb96691e6e50fcd459385140a5e7c69890af2a76282494b8c1714262844b9491391bde387c700953f141631fcd9899752e7a319c8b08edf1856639c6a29495306a50bc6d78f0cadc7282c050858308625d4c8e497072dc554fe50180d3086259a4bcf953b14123cdc5028a1314225ca4d9689b10c5a1ce4a9f88e124d6028414997672fae4f9c2c197532b9a4724b269011201a535c0a3822f0f1e5dea9f3d4c30ee65dea935d79f365a3cdc50296692a762824a9f8bab11c649f439c8a0319522e549bb943f35164e1469890af182e26c43168a13142244e46f78e1f1c0231f4c8a99752e7a49ac6548b9526ee59a479b943f35164e14502979f1a6242bca9d8a09322a65d4b9e8c7d365a54fc5d588e111c649f439c8a030d8a305c4d88a13142244e46f78e1f1c0257346d785ed264e319ca8e8c71317e5b9469c93f92f2a4f9c7c7994930aa3534c73936f1a8a49cc2959526a4d753b493594c31b5e48cc63396852a3a31c4c5f96e51a724fe4bca93e71f1e6524c2a8d4d26de3514b5d93c532c948ce4e48b9526ee59a4a1f9a8b270a2814bcf8d31215e54ec504991532ea5cf463e9b2d2a7e2eac47189790d8a4a5c60b8a13142244e46f78e1f1c0230ac82e99212dca34e49fc979527ce3e3c9198bbd17765aecd7593c50cce19a4ca491a92256353495b894f1a8a44ec412986926553cde5018a132a76284479b8a0b2f3e46d44f292af195263642c18c7f2e526cb450489b10c5a44e46f78e1f1b1a38049bb843132e602849ab982f308a0a4c9aa8c2b25b6319c0bd830d31525664aa98d7b2b924fec63893751f7e3d64cba8c87230e46247748f7f2c8e456cc0b9397279e5b428dad6692a7628248da87b5365a28443a086d914263cdc505858313624abcb378a132a76284479b8a0b255e59a450491b51406028421894850f6a6cb43a086d90b066494c9e97132792579c8f587af0f9e4c247ac566fb24a64f4b7f97132bce1ebc3e7966f3696689c7ac59259416280c05084312ea64d5c8e4825f35f546d6509953b14223cdc50592af1952160c63f9139141237bcbcf8e1f365a59a46c68e0126ee280ccb980a1052630ac96d8c672fce57249fd8c7132ea321c8da8d45324a284c79b8a0b14060a4c05097e7236a351463f8b9532e64b6ca9d8a0918ce) (ReplayFast.packedGroup 6 0x417475c978ea9fb282cd88989d05260c04050972928260dc4a7e97e72ec663cad44d4071e6e6a2442293f520b63f4ca3e505b940a1efc82d5a899e6e501c4229a8914265bfc9fa88cb2b321d148d68a03356e5e4ca2f8a06af275e4cb4b5665940e053cb325407a80e283aac5c44b0602169c27d958b032269caa03d407141a59a45088a131412280c0698f3731ea25e48bd8a05232a238c2278451362244a4c9b830d251656fcc1786db0daa404c04d83fb223a402ca4297eb0ffa22044135129941a034c8d25195acd228448bd8a050a16283450998f512f2280ca038293059e034c20a8f37232a44a4dab98ff326e0c1c186952f305e42f4cac83fb01365b64d7994852352534c88591d730e206940cb95dab1ff469450655e99422142c06984150b4e0c2caf491b131fe05f4d1d902929aa45acd5281a5085267cad88c0d32a9e6274d888e9ca253284cb348a0d142245ec502850b232a32a49bb8c1930766a2c63394eb32ea4dfc63898f5280e44e45048def1406034c6be8f371c0269c463f8c871a625cf48ad9b571a8a6a648948e1f1b5e572c6c091a5060e0c3485e96d930362eacca490a72a3144a65088a0d06166adcd379ae4b6af142c20a83012a9e5814dab9129281545eec7a897914062834b348a111426034c362917b08966bfc7ab517ba6ee45ec96d9a8b270a30acc7a9297280e284cb348a11227237bc5018d7d19523804d098bab1a6242bcce68daf3412387cbd58a032cd2501cc7a9a1314263cdc50699cd12f2284416780d3082a142c8ca94a1326e0c1c186952f305e42f4cac83fb01365b64d7994852352534c88591d7035261c2a50d1a514195eae60b97ab324261b4cba973d22b6319c6a28d7d172a5284a788d39288635347e35829b05242ead04c8df0d8a28243df8a0d14220b3c06984151e6e284c2d3830b2b5e13ec49a95e9236268248db99092dde40440c89a3b23864aec829947d09ee1c8cb1086210a2e492c981904722165bcca7d98c30ace28748d48495012a6282ce6ca0d2cd2501cce68a10a0675acc819540ba81642f2d09d8f50d8a280c50680d325164692b5fca13029e14acb5f9102a2f7280cb348a11280e63d48bd88e33426284c0a78a0d059e034c20a835b234a3bbca9781cf35b2484aaa4d2732f324182d09ca03280e034cd095af38a160b3c20a952b2eea60fcd7995bea2f763d4b348a11142645ec4bc8a0d1406034cd7f977cb1eb281cc7a96691422284ca038a03284f034c218908b315b5ca4c5658f5a80e59a45048a111406283479b8a13139e1ce4c7a97eb284e238cbc88a05141a0d6cb348a091e6e273cc7a97eb141a284439c942711c65bcc167841521ce5fcc8168a071426280cb34940714121efc39c8a11141a0b3c79b954923524b94b10932f0f1e484ca978f68aa93034cd095791940e283450882cf082a142c9f798971fd64314bb658f59e6e2144c7a88e1235a238c5068a0301a65d4c74e9669140e28445099407029e0a4c1678415234a683443d952f296a484cbc89ad9b5b25522c7aca0d140659a45048739140e284450982cf1e6e69bcc7a8a0d082a59a4504975314220b3c39c8f373442439c8169a6f2fe6269c4d58a0301a63a746a28851109e36bc5ca9377140e30b482c9a8b142645ec70f9407227237bc6be8ca91c021efc91d927b18ce47f4a75937f2f32256ccba924b1a625cf4c1a962122b64cbc3c5876b317e545c815907b2306572c6c08bab354e42ec85858f5940a142c9f797f924b169ce18085a734e6063cd52540799524ddca0392db35166d44cba9669141263d46158f371416273c39c990d24fa31f45098a11227237bc50180d31afa28347008daf34e22384a6f94272dca3b3450656e59a8a3ba48ad93fd1c3e5b9470f8d4511c6282c4e787392a1a283450882cf227237bc6be92971a6260d49dd97ab3242495ab72cc6718e25b949e795cb1b024cdcc2a8bab2b114eee5058739141a284416791391bde35f428591952776319c2638c7125ea45fca6754df81a62834ba98e9d29bd69c64e797eb2b5e69c2a03cf371416273cb348a090e726434a868a0d14220b3c50991391bde280c06984151afa32a4700937722f6387c6d79a7111c62384a038a131e6e59a45088a09141664348bd9a7111c636bc70f89cf0e72543463e937724fa42e450682cf227237bc5018d7d195238043df86c51a6242bcb6e8d45333a5bcca1390ff287e6a2cda899752e7a60d48ad8c6718e2495aa03ca051832142cc4b983b18ce6a2cc7a9b5118e265d4b72973f22b6501c6a293cf2b963604a6f94272fee4314bf99815329235346988d38a9bf25e4428911d235a17e4a6f54079422142c167830108665a94a0391dca4af5b9469c8d4d22ce495c1ea9815239543fe5068a11059e034c285989735ca5fdc92595bf24c6069c76590feb33b351463e93771412282c93e90b91a6242bc5098f37142269c45d586c511c2237c4718daf1c3e25e439c91391bde283420a8d7d1c0221444c7911d235a3d942f6983f244a555463393a3322a65d4b9e983522b666746be8c7d172a4ddc5048a0b24fa42e469890af18ce4e8cc8a99752e7a456cc1a87bf0e72283450882cf142644e46f78f371c024654378952b2ee647e482586490f12533c5de9230b33b50fc9938c7122ce533ab6ec2971412)) (q (ReplayFast.packedGroup 6 0x6154ad698e6a53b6a24c6c8a131efa284450783011406457c5068f37141226c48de98a32ea618b4bb1929d2a9a3f8c93c8d7b2dbe282c6338daf227237bc63f8ca91c024ddc5038c2d2cca6bc48e990592b92387c60b920527f665d482e9b6b323a5cfcc2a8d3122b634eca7892dca9fb53f450250df941a18b4830900521bd4b767c792dc9efb6a24c6c8f37141e0c0450191bd3146457caa69753141a26b4ba896631efa2814a9b958b14053df6d4498d9141e280cb6f8a0b308a6274106996eaa6f1b14a9b8f7d0d022822ac5da8931b2283c18095ad140d425e502895f135a18b482d87bf0d02425ca3e8758adbf3cdcb6f96f514115b7e7668a0ca80f2844ba98369218a5bcca1a96a32fed3f9e39c8fe6b513283cd448a08a38f26c439c91c6b513284cd448a11227237bca0389b11e6e211493c8ca91c022e549bb96f518fe5b7c5028c1730766cc49fd99752b16351477493d9140e30ac94b905d324266e4643942f33364c9cca387451756530c6d789c7138234c469c8d4d228e3cdca0396f51416562c50193d9140e4c9c42289b10e8a530c4bc80d308620284d7f888511024c4a8a3cd7b25be451c50286c50f7e18b418584fb126a4adc802906121ba437a8a3ce1f2396451cd759032a1bb43744519a312276614c8e15313a90a209a993d58b27b2281c4bc96df140a1b14a038f372dea282c501829301a62114b7f8a13351228449938f37280e5b7cac593d92dea6a245058a030526034c4d885a72626284c5088f372dea282c06991b10b4e4044cff5313a0a66884acc971d26263d6a993d24720a640442f6983f264e160c0509a0d2e526d34beb97e729ae4024c2598f71dea558c02d920f1dba4264a8d9722a7b3280ca038f372dea282c5099a89284e2842ac5cca9280e3cdcb7a8b9526ee5b7c60b983b366265d49fd8a0518fe282c4228a133512284489c8def136249e47008a0301a634c4b9e958b1af6456c5d593d9252e6c74615905d337234e49fc927f328e1d1447194c329f6271c4e096a12f2a5acc7c7938b1db6387a93fcdaf1952501c79b96f5172a4ddcb6f8c1730766cc4cba8a0535122114b7f8a131a62562c6bd93d9252e6c74615905d337234e49fc86c517564fecb9e915b24fe31fc50891391bde26c431692791c0246b488b8e1f248e472c82992290bda4234b599327177a585432590deaf2b281436287bf177a2eec93986690cce526c8305117942628442d391169db7282c76d8a10b63b3cdca0396f53512282cd8e8a10a7b3282c5089b1d140d562e79b9407351237bc5098a1122725b7c5028a0301a65bd450584332b164f645039297172a305cc1d8ca918564174cdc9377366265d46988d3927f24fecb9e979517561b1470f954f082a0a4c18087bf18fe2114b7f89b12c0a404cca3874511c6530ca7d97ed2c064d44b50837f1f1e0254b5995492c7158164bc86c514220b3c20a8301235a48947ab97992fda5814198837f06763c04d8653d994266a24508954f059e105479b94072dea282c501829301a60c044d88845029e14ac8e993d933ea5784d208ebf201a3c0c84988e32d7d5b7ea038f372dea31fc5058845351228444d8862d24f232a450993770a165b7c50198cf11c636bc80b89791a625d6c70f981d1af642ec80987451756530c76b8f37280e6a24b7a8a03312e40c276bcc2b25b657249fd99751dae6a24508850b280e26c43168f37108a0c34019887534613b5e85e8ed7060e0b148c88eb8b46368c498750bbb03a35eca03862d13626a2479b96f514165b7c50198cf202e25e4bad8e1f1a6221146d788e31422142c63f92791952284c9bb905320222eac85d8f37280e633c829901135125bd45018a13315a284285dcc2b25b657249fd997521763b5e774915b1a8a60d4505829301a6284c50891391bde380469c8d4d0b066834b9494132fae558c8e594d71dae3aacc7b900ca063284cc568a10b03b501c79b96f51406633c4719a8914226074af4c30d33096076d448a131416501c8a6829301a6284428591a52a5e10c4a09956306c20e2cc0e575b91c6034c508850b1e6e211450985a706166adcbad95e902fa40c48d889411d3e530ca2a94d723424a040198e9710de21c4bfd832aa02f3cdca038a032dea284cd448a11140e625cc5658cf94065b7c6a294071e6e5bd463f8a0b108a5bfc5099a89142244e44d88ca926ee5facd109947319e5664d5b91ad1c3e4b244bc96972efa405c60c8d3118ce60ec5d593a329d64dfc85399752e7e50bcccd8d3921ae5624d2294071e6e5bd463f8a0b14066a2442297eb1362284cc679a212b324b24ca396ff2dbe6adc63391ad2d2e1ff45d589792efa284480b90d7185634c465490a71a722e549bb93a3183260eca7599751a8a666c9bf973f285e0a4caeb95db2e724c8ca968e1f227237bc31692791c02217c6d798a72cea668cd84986f2cb6360c8ce9b48b48b69146bd986f1b0236bc8a350d79416053cc4b90d721794b2650582931422142c5098a0727de053cc4b90d725926c6485e91a9058a462c8c882d520195b7e5098f3714066a24a0396f5108a26c4508862d29f93b6676c96de9d733ae45088b950f7e4a5ca2899b9098660a285dceb9141628445ca87bf1eca4a5ccdc90bb177a5aecb0a93c50c9646a4cd0953328a24e3cc0b4eb99832) (q (ReplayFast.packedGroup 6 0xff4adf987125e6659cab29462a0ab282c507840107fa0c1c186825f217a4bccca7902d28c53b265039a5b1422142c50990970e82505cc6c8f373442492c09889b1059e69bcbfc95bd1406283c20083fb061a56fc93182971d92415492c55bd940e696c508850b282e636484b8f37142656f488493f7140e505c84b87b50e82442450582912b7a696c5088a130a163cdc501908f11c64534b4488450c5a26c413094faad13281cd2d8a111426423c47090972bce238c79b91091416280c507941731b21ed43a082912b7a142cb4482630f5e098412f82530b2e5e4488296a30aca4b2442896a5223a46b47c3975525a54fde506884535c65e24c9e95230f6a1d04505829102de4fdc12f944d29915a26471914d11c2237c5038a0b141e625c20a8a11059e053c28587b50e821b840ba909f223a404c310968928a253ecb5197f7218a4024bf994150926635aa7dca0b029e53ec95a93332c4262bcceb508f940e280cd2d8a111426425c79b8a0f312e1054167941731b21d042859a2134de26c492597f902624314bf9968f25f5442679b96f5141a425c501941704c64692adeca0734b62844509850b282e636484b87b50e823cdcade8a0b052244245039a5b1422284cade8a0b212e1b3c285941731b21ed43a08f37059e280c5078415312e423c47195e72856441412f8feb355e4314428862128e2518c8ae92c91db2439a847c7413442492c0d48328a2132834422993d35c65e24a91826104be094ca649109211e3d62964ca0b14262674a7d92c8ab7b425ca0b8741140e696c5088a130a16636479b96f5140628345078297312e0b3c20a9775065256f40d4819903422144925916f344246ac9e45a5ba12e6b0c79b54179406425c3da87411e6e284cd6189e51422505c36c932134b6283442291c70c5a26c4b7f9ae31f526254c9e8a0b29f6271caf382930f5e1f2450791910f6a1d0436c89e52bce1ebc3e489c7141a21144d8862d20c21ed43a086d913ca579c3d787c9138e284c506884513622844c4a862d0a1625e47b2905328e254a44399ad52502228c45294552936287c89d9451098e40948b9883d1e6a403a830c9791eca414ca38952910e64a0498388a3114a526c50f913b20c2401480791731fca40928c8ca050a165e24a919191141e0a4c8de84332d425534c5b8658a32325e4992947122ba21cc441887f35aa4a04bb188a3114a515450f91911d8264dc1858ff522693b061988ec1313620fc8068829020e458a992c979138e28344229053235a17e4916983f25966b54d1888a506163fc2965c86f10e2209acc0d02d3301696e9909a5b1405505e5098f37212e6b0c50889e51406281ca0b932134b6280aa0bca0d238e282ca138a0eb4b7696c5075727882a3cdc84b9ac314220b3c36789e50f6a1d044e796f52e4e191caf3941734de65f433b92cb264a1dbcd4a572793ca1d04a15969f220a1ddc9e497272e2246b4b3c5711ad3e414ca0b55bdb58628444f296f5280e56f4b88976ca12f282484b8a0eaa2b1ce43c49514a12f425c50995511406034cd4498d91e6e5bd450582932f925c740509729369a5f9c7589926b3c32e5460b983b26ee6cc4cba8d31306a281483d99e125bd416e82d8fd323e95f2684b8f372dea280c505829335122b4c4d8862d108a284caa880d331b25f240509729286e5f9c9335097941a10545019a8931b2443aaa8d5511422280cd4498d9212e283420a910eaaa3280cd4498d91e6e2b4c50780d32aa25b7cc22820d2a5e5664cc28a0d108a18b44d894372f916616cc29908adbf280c79b8a0f3512636450596f5141a10548875551aaa2280c79b96df141e034cd448ad31efa636450889af2de66114a9795992efe211431697c9286f10c443a9374aeff554479b96df141e6a24c6c8a031efa034c50896f3308a54bc8d28a0cade726bc4bc98d91416273c39c96f531d25bcca868a0d2ea6213c428911d082a5c64bbf90490bf250dc4138aab0ff621e49ae986aaaa3280c79b96df141e034cd448ad31efa6364509829702de625c134946d2aa25354b8e82792e2a142cae7982f2a5e3a84162844f218e2834c6e88450c5a4394be494fb1f7e52cc506862d108a25e450788f32ea246849409a2d0662403c438886f2f6d52cea2894b32915573e79b8a0f351263645018a0b2dea283420a910eae2b3cdcb6f8a0f3512636450180d3052e51b4c4b8ad313c627847be8a112e2a2834b7a8a0b305e54bcd6b54b3886a52cab8ac9af141e034c0b7971d052e5544a36989712f21054750982f14165c544e798e92b9e5bcc88e97532b5e1b6c40f85f9307e5c644138951240621e44ac9b3a9efb281c0b78a033512636479b8a0f01a66d14c4b8f7d2dea282cc17952f35ad3df65019a8931b2283c5068415221d475e8eb8828adbf6a24c6c8a132dbe3df45088a09141e0c0450198a322be5d4c506862d136253f4d4498d914263df45088a0f0602280c8af8a0d1e6e28244d891bd31465d4c3169763111255347f192792a6635ec6338daf13c6278489c8def2dbe31fc5058ca91c024ddc3df929d0d8a6cccd6096630866034c1498a11308a6274c17850b2b323c7ca3a93bf28a23f8480c85ef318a46a4b8f9304b58350fcd9893fb18e234c4cba8c872e7a456c86f893b12b6387c8ea98171a7253c4d608d811f1e) (ReplayFast.packedGroup 6 0x283479b88d5136253dccb895d120ee283c8de830101a610cc2d4982d2e36644cba98a0b1f122684bb380a105265664caf97a331ee430c8068f2b313d57465078a03313a28344d88f3711aa25cc316830101a610ccae885a92e36644c50580a12fae650ca2e91ab2a662124ba9884b2e865a6482490a31e6e264c3a1947d30c2448c7c0865b0cca198480786952631428ed4e90a3320d65c6a7b8a0d13623cdc5028a03141e034ccb88a03141a283c06994f713623cdc46a85a92e36644c50584312ece0284beb8293258e2124ba9884b2d32412440f91ad28fa4354b739a9d2c424604b269afb201a092c12e8ef72d4d4b1e9bb8c1930766a2c9c28f37141a235450785a932266cc46549975270e282c50189b129ee5c6c21880a128ba0a4c6d780d32fae5d9c63f8d8d1a8a2eac6bd985d1f12651cb7f995f2b32637ca7f98f7258e34c45088def03963f3476e983518ce56849dc981b20f6429cc888ee3336965c6cb88ea114164d5cc6559719406034c9ab8a0301a628344d88f3712e618b4c6597cb260e282c14998452b320834bde94c313c226fc7df843132e20284a7a933f290a554c7ac98cd1f323e7c8698945127251e4bfa8fed1202241c81298132509428e85194d6b20f282c2d488d514065b9cd4e918135f554ce5018f37141a16a4c898a0b05260284bb3843301a626c43169533260e61747c4995f2b325e8cc7b900d05ae0f84c839930aba3034c4d895d13196282c97f982ea1a73e7c7cc8f3712e64cac8698903120e3f24c538829126e3fb4a7154f7a9de280a98bd37127364c5acdad36b1b224e0cb8091591eda63549b8902726e64e6c8f48e11336a53da7dfca0f0526645cc2280d306da5664a6b95531f7d4ef6a5597011af628349de98591e8663546c8937122b242dca7b91e926e54ef675293bd22c94e5e8ac8f6d31aa4dc485b939726e545968cb91652f7752ac9d2970126e26164bdd4ea1b08a034ca979850af774e6cbdd57cb91aa278c4e289a0a72f4e6c8f491391bfe53dac6fc8c1248e46b4c6f9048b51b02641f39a32a03340647e6522d92f2207c9169a8d22796996db69a652da93cde79b8a02aaf334c4abc50eda2ce4e62a54ca0b2952280a82cd37720b24b6ad92dad1364a43b28f4ce1923d14e6e70b91e8a6e3387c9b858b1b1624e6a8add15b273542ce8599396b0db62c49cb5399b1624e6285ad0b530d96486c90986caaf355e4be55299aaf2360a838d071142552d643d94b4ab4356845035afbb5f6280acb7d96f141d643ec878a0e9d333a6494c4e9b9d363a82d29d8d934a54e1e9c38ee8a6ff65d49bf8ee8a7df4fbc503597b84e665ea784cf0935b5579e3da95e734a956966338c19307631c450295a514113e667cc8f9c9e6f53bc79b53058cc64c1284bc7e9366d3cde5048a0f14263cdc84b94172b7a3d74d618a1131b22834d7189c732be471c422970b1f521d04b7f95e704c6097c12d8f650f6a1d04af386d90f5e1f244718a0b141a26c4316884514260c04b5097a321864adc86183012bce142cbc498a52a465154c9d900ca56f281495b896112b6526c9229ac8a56f283486f92b72a9a228c9ff95009ecb3d944bc87b50e82579c36c87af0f92280ccaf8a0b141a26c431688450a166564bc493252a46404ca3895bf22ba21cc43f88831df26b54940976311462294a2a8ec122193d965028f6520a6221ca384f5d941e3cdc84b9ac314220b3ca0b87410f6a56f41318a031eba282cc6c8a1336222814d019a6f11c6579c46f88e10526528c7b2911d2016097c2cb859d34fa1884a38915d219657c4bcc949b28a2408ca458f1304665a748b491a907f6609aaf8d4172be256f484b98d91406098cd7f96a8b4df56f4a0b95f1212e098c5019aff2b6d6c4679b909735862844a0b87410f6a56f45018f5d14166364509850b362225e4d3788e304be6564af49af3218a492c50882cf060e56fcb6c9981329d492e84b941704c646945015a6fb58628442858415059e1b643a0928b344269bc4d8924b2ff26b94af48131286a4314931807d2d1e4bead88ca131e6e425cd618a031eba282cd888a10abe3169ca0b4f5d9e6e56f4a0b98d9212e1ed45099ac31eba284413195e734e156f6ade8a05140e505cc6c90970e823cdc50986cf2be2425cade8a051426281cd2d8a11282e63643a08f371d9264dc5018a0f21ce579c470942b220a59e4b8894271415439e5038a131406283c7649a5b1422439c18698acabe3283442296f535c664f4505995f2bce053ca1591052be245748679aaea1cf505c76484f5326e636484b95bd140a34c45ca9377140e30b482c9a8b270a284c79b8a0f082a0ff4d2d8a11059e1d04d1090e736b2492c63394eb271231c43da9621205a4cbc367830136ce48044d3977d12ee460cd3789b12fe635f46a28daf1c3e305c89c8def1c025c9ca5687870f162eacaf2999f33aa545c77498352166472ca6395189d93425ca0b8a0304c64692adeca0734b62844a0b98d9212e3cdc50995bd1d922834b7a9ae3141e657c1838a0304be435a764ca0334b6284416795bd282e425c3da874114263b2447190551426281cd2d8ec911c6238446f90972bce280cade99371422505cc6c87b50e823cdcb4f9711213e4c84130825f04a61ebc88297552cf2511c5078a11140e4d4c8a682cf082a)))) (q (q (ReplayFast.packedGroup 6 0x3bbc5088def2bd2697c6ff90b326d6280c5d59893086202848d290a72cce54bc94595192e021b6c36a94810b5262d492d8d7d1d4a52fcbc195cd33b2438a859d86d21665464b5896b5230a605a777ca0f14a216a450292db1e6e6d144b88a0b11aa484c4d78a031dde65cc8d281cb2a5e4a2c9449aa10db61c0cd4e97eb1fae51f2a3bca0b1d32484a96dca0f368a0d6c505857b1e49484eda29213141e16a420a910f1405484e9098a072e77283cda28f3711aa1b14945990f0862280a909ca05140e282c909973b25b6280c79b8a0f28ee23544b99b45308a16a4d23884f10a2412492399612c65611650794771e6e3a6cc22982f2b320834a97901129b266145085633ac661d0cd109b2f21a94b6e909973b1b5e283c6158c1920ba2814654937725b66cc4cba937b140e31fc5059b451e6e36348b388d52e9a0d6c6a2938735f65a642d48a0317565d9c0508431234a54bc94599d929521b6c36a97eb1bfe319cad295cd2b42666c6be99112af24ee47d09216ad33283c1ad84152e2e280ad7dd4771405484eda28a0f082a281479b8a0712e6484cd7d85a30b522354d23884f10a24124b4c928b32c26b141678f37139623544b991ad245a58cc34d923d0e864354aac91332c42131c9745ac5941e6bec2d48f37140e168c90988d5348e21444279049142248f49235afbb68a283c20a835b2e2e280a909ca0f1e6e281c5059b4511aa484c6be9afb0b4616742cb8a510b526b1450191a52a5e4a2ca5486dd1bfe34c4da282cf18564dec9bb92db366232a4cba8a0f2e9a4e1c8b38d8d1afa4ee46a2835b082a36bc60c905d140a281c63f8a0b1e6e60d4ca694812e0240dcb5591591b22280c8d2952f18ce65eca3f99972a323d0cb5a95452d91485ea408d91242e456481b96abad564ea49b8902726e64e6cb5791e8b58b283c2d185a918564dec9bb92db366232a4cba9b452e9a4e1c8b38d8d277235146d78c1920ba28145038f37142237b49b58d31306a6534a409701233637fcd628a02b5f7283cda2835b082a5c5c5015213941e6d1479b88d5140e484c2d18a510b5252fcd7d88492d326bfc5015afb9e6e23544d89b4506b65facbde995f2b32280cd7d84312301484eda28a0f082a0d6cb8b8a02a7df281c14b816f27de053c90984ab33d15ba65ca8fa12dd23d0a9ccd3992f8662c2da2ca0d368a283ccb88a071e6e23544d888451396617484d96f51d32282a84dd4ef14056d16da28a0d1e6e426c46a89b13226632cc6c9753322e280a84dd4ef14056d16cb88a07141e282cda2909b14a2650a84dca0d141e3cdc46a9b450b5225c484d977d103e2074a3e97072f05426e79b8b9526ee65c4616905935164e14d988ca932ea4e1c6a28a0f14166d142d18a510b2e16742d48c7f1b1a36bc5038d7b141a281460c950920ba66e463393cf22b6280c5d59767213665ccb8090371bfe466cc4993a526e2409c9b9939b2d5634c4a8c99d31b226724b789158a33728446f6919b2ccf6164b339316b68b65c45038a0b1d33283c5018e99368a0834cb75b45941e280c74c9b45030665bace4cd8d22b267246ce8d9f2b764f7c44e92051e81625e0b78a0f01a6645cc4b836d33d965c6506997124f253dc36292971756280c6bd8f37141e034c98296f511aa26c48a788451396282cc2f97cb32d6617414995990e8a5c74a369af92cc6228c83b91bd20b646b45088def269647546a28ca926ee4fec6989b3132ea5cf450780d314160a4cacc946d18fe36bc633938f302e6784d63936b31ce060c0c3996eb1cf305c5ca8c2b31ce6d24c2a8fa128f64f84b809396b3a72e547d099d31e85598e506884513621efc362862d260e598c7f190df11122234d99949b1f3e403c7d6879523b14c16a778a029f3f17bcc628f9f260965c6506997113623cdc46a8a03141e034cda698cb322663649ab5b4d9406283c21880d31e6e53dc8a788d512e62834da6975326ae5734ab58f8b2a9a4c42da6d97129ee3cdc5078a0301a6282c1499b4d2356028450689b111aa1b144b997cb328e228c4528ea10b523e24c2e988b2b32657cd50913b3322072c9954ea1a0ee34c450580a1052631fc507843101a636bc6c686c5252e3cdc4b98d7b19524ddcc8b98511d4246f41b68371326e54bc18695bf182e50fc6a291f1359a5ec4d3a8eeb36624fec5088def1856481c6ff94ff32ea41741ce973d306a66e46ce968b2a324ee49de5947a9ee65c4ca38a0f1e6e453c36297ef0b526a1abf7ca0d0c5a65c44d88fe3260e5fbc79b97cb29ee651c5078a0301a6282c1499b4d23565f5c05087bf0d8a25ccc8b836d06e24a944f09b331eb25664c2291c3141a18b44d88fe3260e1efc79b9acd240e45d47b78faf1f5a5a028e1d13d23864af47e794d09eb33cdcbe58f5929854a96be588d50d8a25cc95289a113322584caf95993666487aaa6d54d28cd4ef69b593bcb28f283c50180d314160a4cda691ab014228344d88f3711aa1efc36289730c5a212cca387452f9663644f094c332be26fc7ac88a330a244eca97921e9eb3283c50198d9322e0db479b89bf32be27840698a0b05266d348d580a108621b144b98a0d260e3f8cd99921f041a54bca6b8f59277e422cc6890d2a43f282c149921f34325ec2cb8d4ef14053eb63df867b0dda3eb48074fa19a8a3e82a7bca051406) (q (ReplayFast.packedGroup 6 0x5984b6a938d27726bbcc9b8daf26d66164b809abd302e54946545aef941e032420e9126a35f283c064922ea3834704893568b9426283c505968b061a0c1ca978a0301420a4c8d79926ad17283c20e80c9224d61667008a13142237bc89c9858b4ff35ec5028d311a8a305cafb9ad318565724cba983518fe282cc279a7f2d166af48ad97012be66166c2c9aee9d63282c5019767014210c414990e12fce3ac4c2593b53451424684891f29dcb2844b41841d0192280c14995391f6640247728ebb2ba559866158c17309e57dc5038a05252e6aec6339250a93f266cba9949ea883280c0c885a701925104beb96610142525caec94d701ba5c22c7eca131c0244e4b3350eda0f643b29aed4d732ad3e5650389791f2a2aac9ae5a7f98fe282c6158a05182e63ecc279a7ea70736346bd8a0d29564e0cc7e9918b57b35eca7895191af62834a559383357a465a7a1d07b2a3243b68768f4321b63db2c7ddad11856281c5028c17252e613cc7d51a3939e3f9ab9dd73b2346169c50751a39406468cb9d8a0f06165d127bcc74510a2266a7d0cd4534fe54647d04eaba7225cf47558f7931da6db28d1ca091406468c506986d2e76283c0699a990322063cd655a99b5323cdc46a971d30bd61b6b9d85a7141d468e507973b0616280c2d091a2b4670264d19599b9a8a666cc365a99ae766a6450193fd141d3e867d08f431d563de48aa5a99941a6a645078a09321e26c439c8f37139a5cec18588d513363d1c5015a9994165cecd4c8a071412601c50785a71d316a66504990f141a26c43169a99140a1efcb9d8f37141e0c2c2d38a03322e4e4c7a380d3288241dc7f1971d11aa542c9df899b1ee25f5ca0c599798ce31fca3f8d4514162824ccb95192d616a66b9d9a990b4e283ad58d97535615ac67a196b12d6a3de48c28fa11e865b1cc2a5a99b5322834b9d992b14056a66501990f3532636450489b10c5a5cec79b88d513ca25244f089e3141e64ac1858431356e034c0be8f4730a26b5c9ba98cb1336282c4df80a1312e3efc8b5982f140e5ce4c4e94852666434cc665a9994062824c8789b1141e5cec79b830b356e3d1cbde5ab1a79e6ac4d4c5b25b64a3c6ac87d4ef14055cee504973b321e279479b9a430e8268d446a89cb141e5924506841535862844bcd997d059e4bec9909769074a4c5284bd09714193dc67b898c522e9643ea778a02b4875cecd218a0f300e281c50184311e6e235436c89e52ed21d04069990f141a3d248e88f3332be6492d21d4ef140541b6149906cb0db3514c368d312a315ceeb9d8f37141e690cba688d5224a2814ab89b450b52691c4288f14b68b6d145078a03082a443a892da432e765d34b7a87391e6e23545078a0301a6274cda28415224a0b3c28597570b52694cd2393592f3a4becbf997df34e2281c14b816f2eea693443b8f37100225c446a9a4710a2524441391ab1f0a5654a959a4921f55d5eda28a0f082a443c5015775b26e5dd2d38da712ead449679b88d5141e034c4e98a1124163f9c2d49356ae9b53bc50157bba6d65eead21cd31141e6d1420a8a03221e034c8d28f372e7653bc4e685a934862354c89873934a65d34d7f8971224a5e64ab58a0514220b3cd2691db34d20f4c1e797d918fa2eac5ca9377183260ecd4593850b2e699c2ce984707aa35f46f78d4522ce36346d7927d195242bc7ba8f77242a42a485a9975270e60d49dc936b2292565ca4098172e025464b5591591b223d0cb7496c92b8e56e461557d9942210c406982932fb254bcbb3826f22823c3c09b928f24dd42be79b8a1107aa283cba6981526ee1054887897101a66bfca7788d52ad63064c1d9a8b270a35f46f785a91a8a459c6c68daf195242bc9c893b926d66d446d78def1afa459c6c68a0f2e9a0f54c0a8d4526ee10548878f3712e2034cd7f94ef11aa55ac60c983b35164e1465490af27224ee49b58a112c7a28148d285a908620d6ca978c6729d665d4c1a907b29025c04b338dff1de258342c193eeb6a331f4da89975306a41eca4097012d5645646c88c67272a3d0ac9cd93925854e569ca9518ae776d14766973b26fe3cdc46a8a0f31aa16a4d238a5112e2282c90982912d1e64dca5a568f941e6354da28a51234a280abbad7752d1e62acd4058d594163a649094e9b941e034c74d982ea6ff283c2d1937e9edb4dacb809666ad575aac7b68dff31aa44e498b573b941e5cec5289b451e6e23544b892db2ad66bfc50152db941e5cec52885970b3a16a42d19b452e9a35146548b9526ee4b6c6169059366265d4698983526f64e1c79b8a0b1b5e459c6c69213052231fc5028c192a1205bc82e98fb18ce42ccc8e98572e0240dc8cd95e934be37fcb5591591b22280c8d2952f32f666e4c2a94a5309249cc5d596b2a33736bc5079b452e9a32a46989213140a54246a2937725b630b482c9b3132ea60d460c905d1416319cc2b97011b1a459c9bd93872e76165c2ce8c7f31f642cc81b85a90b463cdc8cd8dff32e6280acdcd05920ba66e4a8c8a0b253250e4b6485751e9666bab9dd2131d32282a9bfca0b1d32484a96dca0f25b64dfc2d4973aa6ff282c74c9212a5b734c496d8a0f368a5d346a2835b1e6e282c46a8daf22ce36349098c7f19524ddc5028c193076319cd459b3126fe51fccba983528ee16a42ce859714a2) (ReplayFast.packedGroup 6 0x283cadb85a328b234c450985a731b203245028c17252e1b14c7791f7309e28446f799212ed6284c8418a072b6e636450785a70b4625e450291f7142244e46158bab364a6b4494b8c17309e64846f78a0d31de1b146a28a031afa516420e8d311c020324ca0927d0e72273cd3888e306b66bfc97b913d18ce5e649288daf234a5b549c69835323a2844b419729140610c4a9c85832ece0284a6b8ee52b7e6244784591d98fa5434c8e9815306e3d0abb5cd8d22ce6bfcb94913d1eae319cbcc92512d065dacb9e93b9295249f4bf88c7d323a60dc9e794812be663f46d79700afe32844b419729140610c406497f12a72535c77294b4a953282ca6b94a8b283420c50395b731b2283c2d38979140a47dc50698ef0d8a280c20e8a130192282c149835b08626bfc97b85832ece0284783d13d1eae3c24bcc8f06a09f281c362904f2675677650682cf30e211e4cee5413abd2504aadbd5b7141e0324ca05877883a00ec1809876ab6f283cadb836f322e280aadbca0f019256dc93491c12106281cba49524ac13420c503803b141e107406496f5358658245068a11332a5492934d5b70e72420c503897924d209dc50780c90076443c50689b10c5a63a489386c50dba1b6c36a97a72c365d3cae6962129864794b4987890eda57e432898cca24f420c50389792b6e443c50198e92e92283c934841d0192283431689b123821ce489e91272e2e0c34832977330f963a6c748a0f140610c48878a0d136235ec06491c11b1a5164934803b083a34c465495b70e72420c50389791a8a09dc6158a111bda232c6d7922f224e5c5c9ab9a17061a0c1c1b8953d29864194c1792372d3640bc5098e0132be3bb4773826929aa319cb5392a70536410c2878321063a64ccc8a91511ab265d48819339272260d4820839b20f64be4b3b97baa21f283c20e910f140563a6934803b141e1074adb87392106281c4bc827701925bd44e78a0d31d22844a22850b332a57a41678327214a280cc179b1b2a1a5cac8418a072b6e49a4507827701925d3c0bb9926ae575cac8a986c50dba519480794dd2c0e407c76591b2ae5756dc4e79083140e1ce4a8696f5141a49a413b8a0f019200ec20e8a110a160b3c5019b1b2e5625e4cca90a529d244bc80794070ff6520ac74d5b72dea28344e78a0f083a1ce48418a0712f249a406498e9119626bc9ac91a31ef2527c4f089e32ea6213c88e9049235a0c34b8c983f0bf23e54a60882710f24cb474d8a02ac135bd450689cf06165824ad78a1111963f9aadbd5b71416283c064841d2a5e449aadbd5b72b4e5d944f28a0f019247048418a0728ca282c9348277288a280c955843126fa05f41b89a4d33c6160c5095765a4d2283c50580c904ee5d9413555a7941e03248418a0728ca56dc9348a0b04ee280cad392ab29de283c0be9083140e680c4f28a0b052625e48099539141a26c442296490c5a3ea4d71989914265c3cc1f881f0bf24324d0c92cb23263f2c98388a51fe153bea22937cab6f282c50780c9083a56dca979126ab6f283c06491c11422232c505926904ee420c5038a032b4e4aac0be95b6af774ee4bdd5269a4d253bc39c8a0f140a5a2c8418a0725ea1b1406489792a823f148d59335139a40f4c8d8efaa66b5a2ca778a05266a284cb4594ef210628149348a070d8a4bd44bc8fc52356550439c86930f12407450780c9208a5a2ca779083140a49a450386c525ea25e47e291ab2a82280c39c8a0f0f1203244e7932d08623bea99ad5151419411691c8a03086241141ad8efb01fa4cd4bff5269a9de2814b459083140e4bd43628a0f12f25d947e291ab24d153be5059083140e2814b4586c5141e53bc4b99063240e48e48d59268a9df53bc507841d3246280aa77ca0f01926504a778a0f083a284c505858333622814b45867b2106281c36280c92eca449ca979aed1f863ac44d897af140e25e4c929a929d63284ca778a0b141e107406491272a5e420cbb28eb12cfd3f0e4228a0f0192420c5038a050d8a5a2c50589792eca6bb44d8867b2f5e3f0c8418eb1141d3f0e1329a93b5263f0cc4c54ef941e032491759b1941e2834cd88a02ad175a2c50780c932814d5650582e326aa280aa5ad891201142ae508868121555a2eb458a0f01924704a5a8a0329de280c507991b01924934506935721e54706c9b91c0a96b283c50580c9296a1074af554b5941e282ca5a9ad306de15ec7925ad3a96a3634b458a0f141623548418a05182e57dcd698c2b2b92281c4bc86c50192617cba491f12b6e28446f78daf19521074a2c9975224e3ba4186971d26b649241b88a0317565f5cbb380a1052603ecc949a7534fd5c768418a07140a1b14b458a0f14162354ba494b501921074893830d28b2305cafb9ad318565724adb8ca932ea3ba46d7897923e237bc508985f1b1a5c7488a8a0317565f5cbb3934701f664a4d3fcdff34fd5c764138a03235610c4870585f941e66c450154b5ad16283c5059083140e25e40648a03052652d4a778a0f0192420c5038a0314160284cd88a0d05265f5c46a985f327a5c74ad3944101be3ac4b8b94f320e15a2eb4594ef14055a2e8418a0712f235146158a05182e57dcd698f1b0d8a283c064968b24fa5eb48d78d31083a51648488a0f083a443c5015091941a35ecb7a91971b1a42446f78bab359e))) (q (ReplayFast.packedGroup 6 0x25e431689b10d8a5deab4dd69b20264124508987d11be280c50389790192414c8d690110bf244f48049ab31ff60274baf8a03086248e43b4961324ee4074999575f9f725d7c3b69332ad37283ca22862d1362540cb4d94dd34da586c83a96210ca258facb0d297007609dc507841d142656dc0648a0b32c2160c50197d708620284d68974b0a1643448e483fd1e51434607d90d11f6e0974c7b574bb5a2283c5018431364a1074adb85a30b4e63640649083140e28446f688cb2e9652fcba98849361d413e89e8a07209e1bac555932aaef75dec3b4876d26521ba43739692a6674ccc998900121124f4c9b25ad1a10630ac5d59ad12b92283c0648a071416280c21880a1290a5f5c07d99611832613c509858318fe25e46a2929704ee6c94adb85a328b234c42ce85970b4e636493c8845358628446f794131af636bc633947f34ca5cf4c1a907b358e4dacc7e970128f6665c65486d935c664f4d5893daa48f52fc923574ba106281c50795b70b46169c6d78d8d364a636446594bf1426282c2c19961183225e46a2929704ee1074064803b0c5a26c4a2c8d311c0216742cb8c2b2dfe5084d0595d7248e46b4acc8ca92e964124912826f222a1fa4bcc828705266214b038ba932666b44c2795c932ea5cf4c1a9b3706b64a341fd9a0f26394a3601d841d32d24a341c197e2b66f35ecd9b93b9329a41f49b594ab2e02599cb3b8427263a0f0c1fe8099251965865059083140e25e494b803b364a283c20e8a132b6e169cc6c80c90d8a47dccb08a1114065d9cbeb843123120284a4290d1059661c4c9f835129a5504e9ea9412a52f283cadb85a3364a26c4a2c8d310b4e636406490831856281c5028c17252e57dcd5d8f1b238e3634c90935524fa1ce496b8a111bde6cfca248c7d322a2eacc7d96d52e7a36bcd7099ab1af64b54c0b94f122b64dacc7e970129564eacc8c5817a4fa56dcc6c9083140e605caf38ca8a8936c94c908a0f26aa1ce4a248a05085a420c50386c50ef61de450190e112f26cd2a24ca0f2b6e168c4d880c92892530a9aad1c7142664849aa8a0eb243471c8418a07140a1b14d928a0f2b6e284cc6c97671416648465487b31eaa549440f8645362d5496502908314266c948e39767141664846548a07141e56dc2d39524b243420c6158c172bee281c502929735763c6c5d5984f3242284cd9291c72ece282c93e8c7d31f65b546988a0f2b6e168ca2c938d275663642d3897923ee37bc5088d8d302e36bc9e78daf1a62284cd928a05238e5d9c505927d21062eac63e98fb302e30ac60b95f7140e4a5cd5d8f1b309e6484b6a8a0f2b6e168ca2c938d31b2169c4bc91f71b1a459ca8a9518a79f4f3c80e91972a315d9e5078a030862420c50395b731b2169c2d1897923ee28444d8841d0b3a165c06485832fae5d9c14980a11f664384b4881012fce1ce49d5911923a2530c47188df11c25d4c42595cd35d259acb0f92f123924044aaa955d028e54bcc25822f00b63bfc11b913722160fbabf3ca0f0192280c21882931f660284beb8583083a4624bf3927721a20c34ae282db31d554666a298350e7237bc50889b12a32666c9b598fd2e0252ac92d951d317d462605082930b0626c4c7b91892b324a8a9e7cd45306a35ec6c69519279e4e649b598fd2e0252ac80c9382a38f6c94507841d142656dc2d198d90192471c5058f070602160cdb6972914065f5cbd0906d05260284a6b97e731ee4024861956301b650c2db6d5b731b2283c8418a07140a169c508897923ed3c1e8418c2b182e57dc5038a05252e6aecd9295b731b2283c2d191c72b9231fc505884524f21b14a2c8d311426169c0648d4512f247dc5088def1e0e35ec2c18a0317565f5c21880a1309e63ec07d948536da3aacc1a8daf27b641ecd63936b31fa5c04a3d8fa119525c4cd58993c9f4331fc5058c671f416ac644088851266209a83dca0b1a6241ecd58981b1952097cc7b53db941e03248418a07364a56dcc6c85a3238e282c21880a1290a0a4c50997e70b0625e442289b1083a169c9ed91fd129e238cc9b881f308251f41d89065133a5b84ae28881110a475a783d083140e56dcc6c8a0f0b4e168c502897923ee6c948e38a0b0d8a284c0648a03052610c42c180a12ece6bfc7d98f06b64b6c947668a0cb64b420c6158bab364a6b445018d7d141a283cadb85a328b234c450985a731b2032450398ef227236348b39aff2bd2283c0648a0d140644e4d7f843106b61074c77803b04ee6c6c8418a0712f235146158bab364a6b446be95b70b4651646988e01142616742cb85a731b226bc46591f73352658c8e68daf234a32a436e9799061a0c1cb0399452c824d74a54981b33ba31f4c8a8c6724fa1ce49c88ded28fe65d4be79817306a5ffca8c8ec72c6a07fc876995b2ced57a65088def288a57a463394a92a7253ac6d7927d18fa51fc9c696d527724dacc7e970129024f3cc0b9525195144e6507841d1406032450698ef007609dcd8d8d45210630ac5d59b2535a235f4adb85a328b234c47008a130b4e63645039ac3142237bc89c94452bd2319ca758daf2a72282c63e927d2c121ce44e7947f2daa32a4a869817271a60d4c0a8f42aa7354e485e5ac3b586232c9ac95990e721d0c3a28a0b2bae655ac77d083140e25e46158bab364a6b445018d7d141a) (q (ReplayFast.packedGroup 5 0x23544e6920b1422644c50684190e72694cbce9083140e25cc06482cf33de540cab5991b35d14f569ea8a0f2b6e168cba998d9364a23541ad8a0d2dfe52fc4d883710b4e420c503923d2f7a453caeb94dd14214f56507841d2b6e168cd9288d50b4e63640649083140e4f54a5f923d1422453c5028277288a280cc2099372ed20c34d3d53d5a106281c50795b7364a23544b980c9141a4f548fb9503278655aa8a7d14f1e2948f646a94bf247a491c88398deaa072814a819a6ca3ef283450795b72106281cd9285a711aa25ccc6c8a1123ee281413b9aff14055ef6bde8745350e5cd48245aff883a0324c209aff2ed20c341839a7bb4f61b749ae5b259426283cadb85a331b2032420e9b2513624a5c13b803b0c5a658418096f721565bd439c938114220b8c21694ed34d6142cd188ed1141e4a5ccb08301019256dc2d1841d364a5bdcc6c90ab2702284401d9431367e26c439c8a1329da0b8c85688e330ee46a4bd494f9066e0504ab690652e613b461f383c31da23b3c07356f7aea65cc2855ca0b141e65841809297364a26c48418a0721561b1436e86d90db65bdcd35850b2c3665a4b1090750ca25ebc8298f88adef420c50390ab0db6282ccb0929704ee283c20e9b25007618b4adb85a31362284cc6c8a1111965bdca1094bf0b0651f43f4842d212e21d47669280a12f3b3484b9a8d0d8a1b6ca3e9599156a0c04509859d0b2e169cc6c96072f32207491250ab9416658494b8a132b6e283c8558a032f4255bcca5944529ae430aca5d083141e6c94adb98d90b465bfc2d38a071422232c92350c38076107418094310a16282c13b859d0b2e61dc86181370ae6652c96856078656430e50590c3028e581c12b9938a157282c507996106024a5c01d9b25083a284cadb859d0b2e280cbd0956f052642aca22850b28624994c3b94d7217a0d240a3809b2dae679c8e750ab84ee283cadb85a3136263640648a1121564b5cd0594552b3265a40cd826e9f13284c2c18a0f32c210b417192970076107418094310692142cadb9b25136209dc3169a6b346216742cb8f8930ba566443a983102f655b4aed8337050e4f44cc49a3330ed658694b8277141e1074d9280c9007618b4adb85a31362284c2cb85a731b2420c503897932c25bd439c8a0308625a6cba9884b10926ba49789049227a5a5c1868f5732c623848298a110bf2413ca81809d2692584c91c825704aa3ee499d944723c23fec93a878b2665584e50184312c263abccbb984b339e016c1c38f4f275a5cb2b4dca0f2b6e168cb7a87390c5a26c42d398d92106281c85696ff29da4e044ce88df14225114b4d9083140e) (ReplayFast.packedGroup 0 0x14125cecadb98d927aa282c50785a3364a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080004009000000000006000000000000000008020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080004009000000000006000000000000000008020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080004009000000000006000000000000000008020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 87, 157, 158, 204, 207, 218, 235, 243] 0x8080004009000000000006000000000000000008020000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
