import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1762dc598a3)) (.fork (leaf 0xf21642b849) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x19e3346584b)) (.fork (leaf 0xf61bc3582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4e891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xd619c31823) (leaf 0xced96242))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1941a825)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742d81d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x116a2b)) (.fork (leaf 0x16a2644a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7506a)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1a433847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x17a2844e895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c69857)) (.fork (leaf 0x20220430841) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xde1ac33863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2e45b837)) (.fork (leaf 0xf617c2d853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3746689d)) (.fork (leaf 0x16224447889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3446788f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e478881)) (.fork (leaf 0x15629451883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1b432845) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3345686d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61cc3585b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x10aa13) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da394718a5)) (.fork (leaf 0x115195) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c234466891)) (.fork (leaf 0xea1cc32835) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x19e31c61847)) (.fork (leaf 0x1d21a433865) (leaf 0x12789e))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a899)) (.fork (leaf 0x15623c45883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x17a2ec4e89b)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0xf21642a849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3446684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f891) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda1a432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e2744d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021e43a869) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2c45682d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec5989b)) (.fork (leaf 0xc217c2d84f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x11620c05803)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2844e81d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc56831) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de33c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5602c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021f43d86d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c32863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee15c1b817)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2344580d) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x17a2ec5a8b3)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x11318d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43584d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822844f899) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xea19431845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0xee19c2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023846e8a1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c436851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xde19c23827) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ba2844e88d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee35c4b857)) (.fork (leaf 0x14624c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc568a9) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b617c2d81b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224446889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be33c658c7)) (.fork (leaf 0xe21bc3582f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ca1d432845) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215422815) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842c821) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ca38c52865)) (.fork (leaf 0x16e27c4c897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233448851)) (.fork (leaf 0xf21d432855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a232463889)) (.fork (leaf 0xf21a433849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be2844f89b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2dc578a7)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2d44a835)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1422744c821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2b44682d) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61dc39833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12222408809)) (.fork (leaf 0x1d22a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e324638c3)) (.fork (leaf 0xe21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235c64859)) (.fork (leaf 0x1922a444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c457891) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822e45b8b5)) (.fork (leaf 0xba16c2a84d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de33c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x6604c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c632c61883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2744d895) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c63857)) (.fork (leaf 0x2022043f841) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1b235c2c857)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619431843) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc33857) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc5588b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61b435863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1f63cc5d8b3)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf21642b819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10f18d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b63346588b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x129822))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1141bd)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a472869)) (.fork (leaf 0x1422644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc33857) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xde19c17827)) (.fork (leaf 0x15a2ac4682d) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc54839)) (.fork (leaf 0xc21742a81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c437851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2102202402803004)) (.fork (leaf 0x1161a5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ca334628c3)) (.fork (leaf 0xee19c31847) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1422744a81d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee37c6b857)) (.fork (leaf 0x14622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023e440879)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2dc53837)) (.fork (leaf 0xf617c2d81b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x14224446889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3446784f)) (.fork (leaf 0xe21bc35867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023045e8b9)) (.fork (leaf 0xda19422825) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b627c4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea35462855)) (.fork (leaf 0x1f61ec3985b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1021842f821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16e2644b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e234466891)) (.fork (leaf 0xea1cc2a835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1151c7)) (.fork (leaf 0xe21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b235464859)) (.fork (leaf 0x19626c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1f636c5d89b)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2e45a835)) (.fork (leaf 0xf21642a819) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c23746689d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1822844f821) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1b434865) (leaf 0x123816))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ba35469855)) (.fork (leaf 0x1021e434859) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2b45288d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1762cc5589b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234467851)) (.fork (leaf 0x1e61d439863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2744681d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c6a859)) (.fork (leaf 0x15226444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13625449883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de37c6784f)) (.fork (leaf 0x1de1bc35867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x5b036)) (.fork (leaf 0x1ca29451825) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c631c61883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12589a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1422744d895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbe16c2b853)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xce19431823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45582b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d234464889)) (.fork (leaf 0x1d21c434865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be36c6985b)) (.fork (leaf 0x19a2744888d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642a819) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4888f) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da3346584d)) (.fork (leaf 0xfa1b435865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4c821) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca19431825) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239454869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x10d1d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2c45688d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846c8a1)) (.fork (leaf 0x16a2744c895) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c434851) (leaf 0x12e82c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2bc538a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc56891) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a228448889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x4e01c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x114a27)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427849) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a232462889)) (.fork (leaf 0x1d21e434867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1101d9)) (.fork (leaf 0x19a2744688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17a2ec568ab)) (leaf 0x1161b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(bitC h 23 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf61742d81b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1942682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x340380600a113826048020) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1a432845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62744d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3583b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239471865)) (.fork (leaf 0x10f195) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c32849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c4c859)) (.fork (leaf 0x13623445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c457891) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc5a899)) (.fork (leaf 0xba16c2681d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c31847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x13a26c4681d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3646b857)) (.fork (leaf 0x2022043c841) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd219c32863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe61ac33863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13225c4a889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc2b837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda19416825)) (.fork (leaf 0x1622b45588d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b633c668cb)) (.fork (leaf 0xf61bc35863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744680d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da394668c5)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c23746d89d)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61ac3182b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844f89d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x10e1bd)) (.fork (leaf 0x1c61ac33863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2f4568ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45b899)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023846f8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x79072)) (.fork (leaf 0x1111a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219c23827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ba2844e895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x12622c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b617c2d853) (leaf 0x11b806))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a224447889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be3446784f)) (.fork (leaf 0x10216d) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x20238460881)) (.fork (leaf 0x15629c51883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc678af)) (.fork (leaf 0x17627c4d893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbe15c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842f859) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da39471865)) (.fork (leaf 0x13e2644b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c234466851)) (.fork (leaf 0x1ea1d439865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xe21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a859)) (.fork (leaf 0x15626c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec4f89b)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1161b3)) (.fork (leaf 0x1b21642a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1da1b435865) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c48821) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1a432825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235469855)) (.fork (leaf 0x1021e43a859) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2c45682d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc217c2b84f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12620c09803)) (.fork (leaf 0x10d1a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa33462845)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2744a81d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b235c6a899)) (.fork (leaf 0x19224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 24 1 4 (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be36c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x19e31c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5702e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a631c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12581a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x17626c4581b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a83d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2ac5382f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xce19431843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1942a835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b234464889)) (.fork (leaf 0xe21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744888d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642a849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x11518d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21b43582d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1c22844f899) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca19431845) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239464869)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x1ee1dc33857) (leaf 0x131832))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b45282d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a81d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa25449815) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c436831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422744681d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c4578ad) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf616c2981b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16228448889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x87)) (.fork (leaf 0x15a2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x18e31461883)) (.fork (leaf 0x1ca19422825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1121ef)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622bc558a7) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x10218428821) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d432835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc568ab) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433829) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f897) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x15a2744688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1622bc568ab)) (leaf 0x3603c0600b11582a048030))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea2d452835)) (.fork (leaf 0xf61742d853) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x15e27c4780f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1da1b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227448821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd219422825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1da2f45682d) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1be17c2d84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d2394718c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1622a452889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646b859)) (.fork (leaf 0x11e23445883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c457831) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a626c49883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c634c61883)) (.fork (leaf 0xee1a433863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3646b897)) (.fork (leaf 0x2022043e841) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619431823) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x110197) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc33837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e334658c3)) (.fork (leaf 0xf61b43582b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15a2744680d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1ba354668c5)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762dc59833)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11218d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b435865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4e821) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1161bd)) (.fork (leaf 0x10a163) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214426811) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2b45582d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f22e45b899)) (.fork (leaf 0xba1542681d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c436869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19a31461845)) (.fork (leaf 0xce18c23827) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17a2844e88d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c63897)) (.fork (leaf 0x18622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x10e1dd)) (.fork (leaf 0x16224446889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x85)) (.fork (leaf 0x1c62ac51883) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ca1b432845) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xee19c2b847)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842c851) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2644b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e234466851)) (.fork (leaf 0x1ea1d439835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xde13c1780f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19231c62889)) (.fork (leaf 0x1d21c434867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23646a859)) (.fork (leaf 0x1962ac45883) (leaf 0x114621440))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da394568a5)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2d452835)) (.fork (leaf 0xf617c2e85b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f821) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xea1a432845) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021e434839) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2b45282d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1111e3)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e234467851)) (.fork (leaf 0x1e61dc39863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x18620c21803)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ca35462845)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23646b859)) (.fork (leaf 0x19226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc54831) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742d81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16625c49883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a632c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x17a2744d895) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be3646b857)) (.fork (leaf 0x1021fc3d83f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf61cc2d853)) (.fork (leaf 0x1de2bc5582f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac32863) (leaf 0x121812))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16e27c4b817) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d432835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf616c1d81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d236464889)) (.fork (leaf 0xf61bc3686b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2b44888d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21842c855) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19e27c4888f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x110a1f)) (.fork (leaf 0x1822844f891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b434865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x105603262))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xc217c2d857) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c66851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc53827) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2844e81d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13224444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a22c448889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc35867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x4f01e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021f43d875) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da39452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d432835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea1541a815)) (.fork (leaf 0x15e2b45582b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a433849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec578ab)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14224447889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de344678c7)) (.fork (leaf 0x1da1b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f478881)) (.fork (leaf 0x1121a1) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca1a432825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da394718c5)) (.fork (leaf 0x111195) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1a233464851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x19222424809)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0x12781e))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15623445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14227c4e89b)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ba1742d84d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13a2644a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x72064)) (.fork (leaf 0x1ca2b452825) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19a324628c3)) (.fork (leaf 0xee1bc34867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c4b857)) (.fork (leaf 0x20220438861) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xda1ac32863)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c31843) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33857) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x15a29416825)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19e3346588b)) (.fork (leaf 0xf61bc3584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1161f7)) (.fork (leaf 0x14227c4e899) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x216a1aec98703b90d4e2d38b4086a30d7459d434f900a2d0a08ec11d0e7e2cfa1a6c46f0a090d2e59f84af096e01f426e81de86932ccc097853303590c2618f830886832cd457a882c866f2b8c565433587ee0fcc0ef4331929a251c0f0430f967217dc4a689188617273c185430d940e27fc5a7430b93a60782184c31703b50c1e59a8249170e0912182c399072e076a181c36306d2077a180cfcd1fb9095e12b8e2885ff095c71342fd84ae389217dc2571c450ba612b8e20845708ac69e42e7845634ea16fc22b1a710b761158d3685b708ac69a4133826634ba16ac1331a590afe0998d2a857704cc69442b98266349a11ac2351a210ade11a8d0e856b08d468642b3846a342a158c2351a110ab60058d008557098465742a984c232b2153c26119550a961308ca88547052c646425b84b631f2150c25b18f5097612e8c6e84d70974636423798be09ac11b8c50852b09ac626428f96561d42146cb270cb50a2e59282dc814f2ca4053405b9652016a02ccb2900b10a2616a88d7167d0a1659987c517a61f0a141c3a103b5099e59d853104bf0bdc1aa42598e1e1c445a742579c3a000470f41ad835a2cca11dcb39067a00e41a240a58cee029459a42359a0a07cc68341339a463494098c1310e9e04cc59a413182622cca118cd3f1a8205a60b48b310ede2cca115cd3103f234ca10accf319e22de4665400b8016337c677400b850608c41308cb1047a328c12f8c9304b6320c12c822b046a08ec12b821500163f6c7ec8c128017002c6104215842a30ba12bc257187108ee11d8c46846b08d462b422b8456319a12cc25918e908c6130823d0296096c12e8cc5198e32d46578c9f1942325c6478c7d18de099c11b8231189e31446258c3f029a30f2133cc5f04ce316a141c261047a052c66d8cdd199609fc6608caf194232346428b6d190d09fe6658cb316ea32d2135c26b1876078c61e426b846230fa133c6ed165d098665281f7194d08f60a5825f1921052e1308267047a08dc1188c6118c6316c6278c51189630fc0a58c3c84cf0974638426184b631fa12fc25f04ba0964639425f84b6320212ecc69000631aa12dcc7703de31e212cc22b047a3192115c2350456315211ac23b046a311211dc257047630da12bc25704b23f647eb8c1084b3002c60f4257842a30b211ec22b046e314a115c2350456310a11ac23b046a30d211dc23b047a3f5c7ea8c0e847b002c60e423b842a30aa11bc22b04623102115c235045630ca11ac235046e3f547e98c0c846f002c60d4235842a30a2118c22b186208c411a8fd11f9e302211ac00b182d08c610a8c24845708ac1188fd31fa2302a118c00b183108ae61382159652308a005cb25182900260048bc90015084e0048bc7001508160048bc50015080e0048bc3001508060048bbb0015001e0048b9b001500160028b5f000d07e60028b5d000d07de0028b5b000d000e0028b59000d00060008b57000507ce0008b55000507be0008b530005078e0008b51000507865958b271695077e5948b25169107765938b2b168d076e5928b29168907660058b210011075e58d800a83ab2c6400541c39622002a0e0cb03001506fe559800a837b2abc00541bb949a002a0d8ca4b001506a6524800a834b291c005419f91e6001a0cec8f1000d066e4768006833323ac003419791d2001a0c9c8bb0005064645c8002831f22dc001418d9166000a0c5c8af000506264568002830f22a400541858eca001a0c1c75f000d06063ac800682ff1d5c003417d8eaa001a0bdc725000505e6344800682ef1a1c00341758cfe001a0b9c63b000505c631b800282bf18d4001415d8c5e001a0adc62d000d0566315800682af18a400341558c46001a0a9c621000d054630f8006829f1794001414d8bba000a0a5c5db0005051e00385d90009051600385d70009050e00385d50009050600385d3000904fe00385d1000904f600385cf000904ee00185cd000104e600185cb000104de00185c9000104d600185c70001047e00185c50001046e00185c30001046600485c10015045600485bf0015044e00485bd0015043e2db8008821b16cc00441098b620022082c5950011040e2c8800881c7153400440e18a96002206fc54700110376235800881b7119c00440d788c6002206ac30d000903361858004817b0c2400240bb860e001205cc305000902de1818004816b0c0400240b385fe0012058c2fd000902be17d8004815b0ad400040ab8566000204fc2b100010276156800881370aac004408d854e0022044c2a30011021615080088107051c0024081828a001203fc143000901f60a0800480f704fc0024079827a001203bc13b000901d609c800480e704d40024071820a0002037c0bd000901b605d800480d702e40024069816e0012033c0b300090196058800480c702bc0024057815a0012025c0ab0009011e0408000808b01fc000404380f2000201fc073000900f60388004807301bc002403780d60012018c069000900be0338004805b0194002402b80c60012014c0310001009e0168000804b00ac0004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2cea1aac3551675196e5668b428cb32b445a1465780122c7232acac91685194e42f8b368c9f29cc59f464d95a62d0a325cacf1685190e5658b428c7f1bdc597463d83de18f231dc6fb165d18e63788b2e8c6f1be459746358de62cba319c6f5165d17fe42d8b36856b215c59b42a7967e2a642b385268093012459c85ff1661097615a82a719f633f410a8cdf19ca333c12e80c79966031c65a42a799be0a9a317cb3710b22fbc42e462d86460cac0ed462b8b1204bc11a46298fce0c2a313cd750fa235da312c38d066a0f021cfc39f167d188e23d81da8c4300fc0ef461f96822ebc28245d58baa3172153c2a719d1103e2078fa28c3b103c7d045cd8b9a32222e3c5c71931157e128824f1672077c166855f0689182e48b8b388c1308745c082208c0f2cf421e8443167223444d9436b9d220dac74946059b8a21046e346039dc22754771460196720cf405b833e8bfb0c1421d84348bf72ccc44b860d0f8917d6701829b1c0117c66e98dd51b8a371c6dc8b991b6117a6748894f1d25179e4f18b4e8bcb20b459a45e3912e215a2f0c6ab10ad177e43588588bbb0bdc26a45db8c3a2cba2ecc4d3174e13420dac1b51665175e59f82d10ae612ba2c2c9d1139a2d3a1bdcb3f059a1374259435b81de2d8c0754341959e25b459e42ad966a093412342a9966a19d41a0429b8536226c597429b966e0a6c59a889f165d0a8e33a86f084ff1cc459842618c32186c11ec35b167508d629e85848457078c2f4411d823a2cc20a5c97512e20772099c3f507e22d32065ce9106f63a4a005c5d70bb208ac099825b1a4208d415482a30016052c11e82611a02340c13f82ad196633c464280ca855b323465082ad196a33cc64b86e7165d0ab66578c9d195a330c66b8cdf19d50a8e1518cbd055a085466942a9855a08541548cd719da002c68145d98462352a2ebcd5d1a990ade1188d4884b70adc2eb82a719da096c1548cd88baf33fc1538cdf19d10a9e12d8cd519a609fc12ec2371971096e11b82a3197d08de15385d70bb2096c12e85d5046d17662e68c8a8baf171c64d45d58baa2cbc62c861d18b5175659d85d5165e316c30d8c588bab2ccc62d805518b1174e70780071c210ca672480051c950c7672b83291cae0c7472c43299672174c72b83291cb1174e59d89011cb117465978f1508a23c5a2b1cb310ac62cfc7ba8a9d1eed158e7ba85111eed103e2078f9f0ace3e72207cb3f081e3e7c2b18f9c881f103c5a145cf9f7a084c7df42ab9f8a00247e342a98546330c15585c7047a327a151c2a90b9e173415145cf8b8e32722e6cc850132321a118cb311a7e08c459b87751a81172e71e82f91c7508fe11f8b348b932cfc237834a84df37141378dc68b8f32540528c968b8b3a2c74f8ea11d223a4c7428bb11cf5170e0f081f703bd17062f987a68b7f03cc0ef45bd942e284c5a745bb80020c5416382bc89eb3d6427a8f5a8b7325ec323863c87130e242dbc94f167116d67ac84e71eb516ce59987bf02fa05740f045b1967a16bc60189b08b5f26a459e417d9666142c0be87be8b4b0e2c1c081de8b472ccc44e874d0a15166659a85890a3e147659a851d0b2f02840ef451f966a049c28f45959dc23b8c1fc89e71679164e5a18ac918062b42141c39d050509261248b348ac7158c2c8c567167d161e44b86f08b0b0bdc26545838f422cc22bec43d167105a60b48775166d159e5708567168515ee59786f502ea15a638081e08abf2ce4126824f04a6077c1be8555169915760f381e903b5142628485151699156e07588731661155e2b682530439155659c850906fe0d12043c1e9010d153612781e7021608822a5c4dd09be077a2a4cb3b06be1144597454792be25a40f04545967a2344502897315ba14aa0bacb2f0dea05d4378454180ea020c268453f86060cfa295c9ab1679149e53a8b3e8a3f093c123451d847e091403a851984a2077a28bc87310ee111c04b80e68a2727944f481e08437086c5b4821e8a23144c5a0450b8f762cca27ec2ef09ba13ce26a8b85099d13a63f287e9169d0d764c4835c89c7240c0ee44c5966e21cc262440f9f3a3e7c2078ae5167912b629884ac87272cdc4398b0b0725132659b8893100a2172263c87310b1131659b876b0d2a225c20044c3918a231c59f84c18ae60eda1acc359167512fe6bd8d908977371412a8dc6897328cc4fe44ad85ee0d82244cbd10df5022659b876b10c102160428089042d11de4d98b3c87672bbc1d944718ee211ae398872888d33e241018f8a87f33b841fc8ee288cf2bbc57983ac88cb2b345fc8ad2814b029459744639d6a3b2222fcf2104023c8a22dcfa908b508161028fb288b708147d84415882a2cf2228ca3f08be2cea217c6f7179e1be216bc2d711aa2cfa20ec6910c7910561dd8ba10779104e3e587cf169d10467ac84e11eb5103e7ce85751f3d10364a28bd31285102e59c89151802244a102cfad040a3eba1fdc3fb165d101e407880d03b90ec64c283b08803216c5fc886087f71bc45ef86f287672bcc5a7417382e607721c9c76b07250ec64c181dc836f06dc59943af966a20dc5fb882e875b25244a58b4e87572bb45788b4e875312cc5d084b4874f2cec49e8c0112750e961c68434873f234456e8a74873713445d384d2872b1e0c3c782848727201442f4391912e) (ReplayFast.packedGroup 6 0x2d323b2c2c50d1d1d8e17a868e8ec30b243474575812e0eda043c0a30116021a2b3c5670aea2cfa3afc03b02d600ca3aec8e10a66120437a475b8d4618f2226c44d14362cf2196c32d065e076a3accbcb0092112450280e7012e2cf23abca5114a607723aaca5111be1ae2224c7551416112459e4755941e2ce2144c28911a62ce23a8ceef1de20fe476a8eb71d811d3e59b876b10d6194a3a2c4db0af2135237cc50f0626141237ac589025a132a379c0f7012603aa378cf3d1e990bf67988f0d05f91ba67738ef8863b0c7476b46e39d7a3b5a370cebd1da11b7e74b8eac8dbb0a9474046db9cd63a022e9ce6b1d0d0ca62e983288db3372c6f046d79b96379a32fc2db1b6919166cf8db48beb367c6dd42b9857236422efcd531ad908c61188d668b9f354c6b345cb8b861bcc77445c3863a1bc4769431d863a1ba475f431d85d21b8c75742e9857e17d474c42bf854a172c74142a5863a0a9415f82e91c650c7618e8e6c854b170c15286e11bf1170e2d686df1bc516b62b186dd1b99158e16d86db1b6d0b6e16d86d91b410b6e15c86d71b250ae615882db1af90ac611882b91ad108c615882311aa905b60b38b3702da177c59845438716254c4ac83810b85107659b8779112e1a9c42b41ef930a19140f787ff0ce21072238c1f314a62034238452395fa295a230cafd0cbd0a7e5868a2680c30a7c03042e188c20b8202fc54300bd0ade2d68522846f08dc15b4295846e339414a85cf19f10ac611b82b10ac6339a207c6f5081d11a623486f88e871bd437c47419eae3d9a39fcf551ecd1cee7ab8f648e6f3d547b247359e6e3d22399cf371e8d1cbe78285c68e533b7c77a47279dba3bd2392cedf1de51c8e76e8ef28e433ad4765471b9d1a3a8a38cce8f1d451c467468ea48e1f3a3c752470585f639da12bcded04ad1c0e6f782568e03370c6eb46fd9b82375a173cdc31bb10b566cc8daa8017002c6c442b799ca0ac211bc2b7046e32ea15bccb719a10aae7da82aa85433ed47dc425b84b635c2005c25b001635ca12ec2a11aad096e37e82b705ce0b5412e825b1a3d1bf61508d5a8df70a846ac42ab9f6e0aaa102cfab0409103e7cd840e8df33e64207461d9f2e187237bcf950c3911a67b984688deb3dc423445d59ede17522e8cf6d0ba917367b585cc8b8f3c4c2e342ff9e220bfa22fcf0f08be174478d445f88be3c9a379cecf0de33aec374ceab0dc73a542face7f0b970c7473442fb9c720bea16fce3705bd0b7671a82dc865338c415f431d85d20c741948e2f0b9638fa194c3291c990c7618e8e5a84af37fc12b42bb9bfa0aea159cdfb0565174e6fb82a485d31b8417485d31bea17d470245d38ba6384a370cddf0dbf372436ecdb30db7367436ccd8f0daf35e416dcd65057308c46a842b199ee0a52118c5cf04620b6c15c8d1719ea0ac2118c2311a85173e6718563996e3332135cc4b04d50c06624826a85570c0415585cf1f850aae1558fca86030c042b185cf1f81158e1558fc888d311a47c385631ef911a62348f908bab17547c285631ef517562348f8e8b9b17347c185631ef117362348f8c8b8f171c2e88f1e8b8f117c79542ff85fe174478e42ff88be3ca217ec2fd0ba23c6217ec45f1e490bee17d82fd0b96391a17ec3291ca90bee18e8e6285bf0b7c17d85cb1c890bee1948e5285bf0c7473042dd85ba0b7c2e58e4285bf0ca472842dd863a397a15fc2bf05ba172c72042dd8652393a15fc31d1cb9095e12b82bf0bea383215fc5d31c350aee17f82bb0bea382a15dc5d31c310ace17e82b30bea3822159c5d31c2d0a9617d82a50bea381a152c5d31c290a8615082df04ba346c15f42a18462351a14ac29505ba0aec1598d18852b08c46a2426b854a171c2e682a104d60a542ea46d59efe14d47c046d39e1610fc784445188a22cba1a0c5610aee15cc1a0410783e6058c09481068bcf3b8477185950bcd181e21d8b3d15ba181a2f0cb37112e17822e0cb310f9a1702367cb37161217822dcc1ef0b711a460f786910b7111ae0f9846a810f07bc04342bd80020b1c23982bc840308044f08a4e8d972d0c56f8a5115951b2602b806d07cd00264508009154a28f458e43a987522cfa206c40d167510062008b36817f07dc05f46c78f7e2cca362c7c516651b0e41a8b348d8320cc59a46bf8f822cca35ec7c316651aee3d38b30876f0edc59e46b9800222f2101c20315711ade53b8b3e8d6b001447c46b392762cea357c85d166d1a7642c8b368d3326c459e4693935a2cf2147c131051d029e05280a68d1f000415e468d935e2cf2318c0030c611a2e1008a4e8d13247459c468792362ce2342c94316751a0e49e8b3a8d0324fc59d44af895e2cfa33fc1f3020d0ed61da8b3c87730ee459e43bb87762cf21dfc3bf167911b6100846c877b0ef459e433d867a2ce2019c1e3006506ce0d98b3286770cec59c44b7896e2cfa259c4b3167d12c62588b3e896b12d459f414983f205222a7c2030a9d06be0d78b328a0b14145a042af83e61ca2121c243166909161228b348483090459a4007800e0aba123c24716690d5e1ab8b3a868b0d1459c434386862ce219fc33f167119f653c8b3e8cf729ec59f46798f462cc233bc79d166119ce3d28b308ccf1e7c598466594fa2cfa330c9151671084e1098b168cbb246459c435f86be))) (q (q (ReplayFast.packedGroup 6 0x3540ef45db912e1ec202ac0550bb62cea2ebcb3f0a1e175a475ccdf04291e6635387730c2a1e62437cb3f118a0a9a19dcb3906762ea41a143b5967a21bc1da4889967a025c463857310df2ecc1db43918d560e42409c1f903c11cbe5d783a48dab1d5c3c242b9967a21bc3494231902235841358ccb04622ccc25f88890571103e36a840e8da71b4c39742fd90261b4c17e45cd8daa173222fc6d308bd1bee40886fa86531fac19442a590221fac13582a51d0d0b763f582dc8b5b204413585ad1bcd0b7e3f582de8e0b1fac382425d9022097212dc81104b50afe40887eb04d60afa36ec26b10221fac36e465f902209ac32f4563902209ac2b145c384d61fac40885c285d309ac40887eb05d23ab2474c26b102208c2473c26b102216b46f048e5902209ac15c42b1902209ac1584215902209ac10a42db902209ac16d8dba85ab002c16a431d90221fac135831c8e871b543a144698daa11a22eac6d50ba9174636a85d08e6b204c39a473390261cca17fc6d305fd171e3698f070b8d238e4098f3285af204c79a428985120b5c59e4165825a19fa0b0c16102ca076a2f1c5e3166d238621e883691b32e3c28245c18976374a2c1cb310b8217cc3e685828d1b1a4c5fd868c91af25e44bd81dc91ab14cc09581ac91a702e40ef46bb96621aec2c1cbe70b0506de0d78b8d036d233e59e838d066a10522a1ce910a863a4a466c43d0076039a438ca0910e110166e2826d1b8d0c6e1fe840516990c5618a831b03b5231e59e80970ae60ed245fcb43100a2bd432a47b38f66162445ec805166922ee59e843b08290a5659e8eb907f20a5245cc11d0e7a088242bcb37100a2cdc264889317da215a45bcb33112e1b1245ac75703ba232453f48b38eae20540ee48b19ec63d2c7a748af9eb222047ad436784d6204415884bf0572189c6b14365867e0d941b38b4c915b0c0c176835e9157025c04c852a915303a45b480ec914f04bc0da48a5966e17fc32986a7080d228e73e8b3b1d3e3a84450c36b1d0a399473743a588760e923f2cd750fca2cc2426c6d51ea621343a084690ba2227e10286f708b6226a447c8fb11fe077240acb3f15ba2324293400b90223534447800a90272d0479684831e5d2046689811d1a291b5636a8b408fd7204459e87eb102a2ce2369c6d310262ce244dcfbb0555223e12e825a9117015c02580ea8d531aa430987989113189c6a7488785ee221629884ca9107013c01a803291032a3454581e0889711142258b4c90ff014c5978a33167521f6462852682bf057c0a681dc90f71a9435481dc82a7054c0ac863490f32bd42c583ec8f832cd433487c090e31944295486f97ae11da2bdcb2f03c2183c2bd4869965e1bfc334863e90cb00d402680328cc32a6c288c511167d066e305819b0cc12186179868e87f72cbc33a83fa8e17152c1cd47098e161c245a747df96720cc43ef81e090bf132c26982ef0102077a42ecb330f921d2c14247fd8ffa1a2242dc5350d0121661b881de90ab141c5a648538f920782426c4111ec107466ba81d11aed212e09284df073521266e288451b8d210e3138d630b9d0a5676082379daa3baa10ac237042a0a52420c49f09a517e602485f901cd20fe0e5883d81f2001a180c60f0d0909ae180804904d520ee74d87e39cde3a12364cd750fc635da01bc0eb01ce1b2401b81de90733d645468f5a906f03ac01b80e6906b2cf404983f7082920ce77084091dc520c62c482f707c62ee41f7482f899e2e94269482d9e7e3d3a415c09104c61822412cd9b1b4505e60bc8843075a08045a748239b8a21246e345139dc2144c771481b81f2077a0bfc6c102fe17920bbc47702ee14aa40cc2f50995205e46186b88af315e426d84ce902b38ac16b8e2c90273c242268f0a902338ac1448e2c8faf136c3eb480b91a229fa395c72b055d1ffe57a8675055205fc36047fd979a1a1a3fac619165d1fce6798cf101ef03dc07e81de8fe30abc0ee454f839e153a3f6c1e1061623744e5415d9db23bba0aac15d02aa1b123f5ce2b05a638b23efc8cd0cb90c3e54c830e8faf13645a6415b82aa056c31a47cf8262132a3e5cda31b711f163f386768f87182c5fd865c8f8320f436047bf8bde0772296c4d90a5a134a3decb2f14722cbc33a86190c71060e29381830cc906160c281810d851ebe31d8bdd0c65055e33081570d1118f6338863c8b2321cc3d745778aee16423ddc95712aa2d3a044c86b01111ee606080c303b50b4e14482d316791ede1218b8304891ed60ee87a104551ece2bf858b0ca90ebe26583e3026202941d747b190d61ebe3b588628f5b2cf416783f3077d1eae05286388d6714d429886b281ff040407f8b4c8f530ad45f686ae8f4b17b411547a3966a093c09182488f431de43bb81dc8987130c59e479f814a18e23cec8c111b21ae22d9cb3315461f3c36341978d661a040cb85b28f371dcc3b881dc8f3317bc115479788ea11cc0ed47938536029431c4791825619fa043c3a10182021a3c5c33f173e0d0a3c3cb3504a20284121419d8cf606742934785918a1ae20e2c1c503960cd23c1c1db0aba041a3c0c167166205a4263447d890611bc23e8b3f15be190a3bacb330ece0d223b7c29b05321aba124cb35048e2dc412445678aca159c32146238632030c3af447988f2188a3b3c297053a) (ReplayFast.packedGroup 6 0x26747778751147f180c76648259ba6066c3028824947b2d0c4028b0715e6192a51dc573043128d62bb8adf043128be27784f103bd120e2418b408d7f2ccc30886be8fcf35d43f38d7694572ccc30c889702f9256674889591d25216625d8dce800713c400147bd8f7a2274597451b8a36198459c40cb9d223a4c06588588d7b1b1435e80550a6a0d52514c86710ea2d3a513c6110f9a1b1a511c00503c102a658487fb0bb5000e277800280bf017c0544885910a14c403bc07709a9288603e84b6943f19c431c49db966e20144ed4769823e04dc3b487310e9a27e250eca5308d52856097892884a7094c1268b4c94230a4c3294a0f9d22151c7494a0b855e04c43a68b330a7a132a39acdf3052637c212dc73504b6280c6b5425b84b6360a501cd751aee358c5c98d6094033aa41d18ea68f4b1a7c3d249f98eae1fc24fac57715ba0eea4f8c70d0e2607821b8c94f06e22cea4f6c5770aa219624f5c1e7090205924f3c21913bb2e5410b4759967219743ac868893b72cdc448877b0569276605780b30779275e06a80bb077927463fd85a11685273e59c850f058e0cf233dcb3f0d6e2ff433d49cd8d461a9c0ee404b90a625d402580be938708d429e82f7177a13320d7cb3908720b4411d403d805a00f40d7443f887e2ce2431c69510c526de7758eed0c063b34370467396621f2439c867280ab015459743fb965e28e41fd49b3843e2dbc110492d92e624b24d8c1c7039e0cd24c0cdc504d2371a1dfcb3d077a2dbc1df4941967e24b656e86d2923f224c15a47018b4e2d02173c70105ce37146e38dbd1b622e646d74847967e2b7c2934733940a25cc4fe46d39686190c5fb864c86cb2ce4284836482f3211c0bc42d78da60b5a2e3c5c705ad0b762e3873285670acc16e473584b6361216bc2d70e69238e16b8f4485f7117c7738efe85bf0b7c3f582fb1cf1235616f8e748fbb0b7c739445f88be238a17fcf0305fd1e9e02487a68fb30fe459e85130fba1f642f346ad8d5a2cba45acadd11691b5609c86d48c5b18b40ed8479128122ce4598b3e90c324b45a04575967a15cc2ba476d8aee247a354c76d0d5117be2f78b308fff115418884348ecb058c46a47618ffe2cd2261c8c3098502260448b368eab260c3aa475b8ff219243ad46f98df22d023afc31f0ebd11ce23982f50ec10c8e1918860862f0c5c23f87648c7b260431e493d92a616944ac8812921f261c48748d99eb23d6c2da893c8f2312043c8468d8d1a2cf20dbc1b716651f0e46c8b408f531f0c59c45bb88e60e7417a85ba8cc71ea459b40b18162033426646418ff2198c320875a8f171e2c59c428d81320a3216cc289164a0b623f2c7e51aed177e37d85de935f2b8c32549ad95ea192a4d5c47f135312040ed49a78ff6190a4d1cadd1685196e3ab865a90c311fc430499d9e020bfa2c6c58d0c99266630c850a81db00ec076499392da2d0a35fc7cd0d7d263e0ac81510d89186e369873280ab015430d8b328097012c031821c931b02441ad428b85120a2a4c5ceeb12fb238c77e845e92ef2a147ad44e99aea13a46bb41d39aea074c6bb47b78f6e2cd24bac06900de0872429c06700d60872401c7cd10a518a66ba8d770d9218a2400c803100207724b8c01d00361fca458cf391e7e3d4c3a08743040a226c22d86f7116217424b5c893165d0de674883791d250e1646486b886eb3a4c7488375070a25a659d85e916711ba674885e906662ce21c4ce9117623a4a1bcc38906f22cea17ec6e905f9259659b876b1122194a4b0cb370bfe1a7414d8bf50489138e48284e292bf2cec51986190d0125765978a330c71256e5198a0913f9252e59b82b517c2194a4a4c7d701ea03ec2a54945817a077a4a1cb351b5e1814451cdb91b9d21c629984d1174e249a111c573012e088a2e2c5c51145215657188708a33093c28c40b5899602d4269460b92fa26040ee45f180760cf22e4cb3f0ae60b3c2e4450d8a1a21520cdcdd50be236bc6dc41558c16066c0aa81e086b32cec11e8ba306b110be2178b2e92830bc41c78760927f11fc3b145eb8bd608aa424c8491046078249ec4ed169924ee149828107230e4459b453f9672143c29f491b9236143c59c4939807200fc07249339e023d4417f893185ae3d0a2a2c0970a89247e56e891e925f2e741dd492d8a721be2494c5330995249e29984d28f23058c3c846b1966e1ac448c4923823a193a169c3e917460f9a144c2d305122ce2490cb3d077e2dac1dc491f967a111c04b83ba898f2cdc3cd84c6923304d408d8919166d247644985e48ccb199459f491b92362ce2001c8810006077a48dc78b0082157a48cc86b0f361a72332c6b717ce199248bc0030806077a29fcb39062614fa48ac10b049e086a489c76b1661244609584ca921f29444818784921b010422380ec91e32ce4020844711e1242e0b4850492030ddc5a6462f966e1fec435862e91f30a4c10c487790ee21cc072804091ef1dac1c848f58082077a43ecb3f03ba1d5c43e417382e62cda0c7c6ab165d05ce448874e829f053c0c7817291e739ec59d8e9b1d3a1a962f48e670db5067e3448157033e078231ec6a50c791bfe073806701d115a637f856891e32ce4168850f067901ee10c807b043923be59c82cb068923b630c86328243042c090867e8ecb0e3c17a87648f63)) (q (ReplayFast.packedGroup 6 0x1d9647f879888e71d94599438f871e11ca02cc05500b116b62d68a868def1bdc14a46d990b22a1a194c6d906510cc60ba8330968b33cc6788b450fe52d7676c8ace923b2cd433a891c85cb0b9434748e791ce0ca258aceef1daa2c525adc095017d2b3e30d8eef159d091e11f8063048d2d4e6e786d68b5b2d4c42c437d86fa1462159c5ad05652d6625f85f496af3cfc39a46d98cbe12ec36c4237846e0bfa553ce9d154d21b634a889310d92d567378b2696a72d1c6e74b518056077a573c38d087210d241dc83b15cd2c3e6798cf1161e1fca5a5c44f1699247e4e6891e969319bc3ad46879196251c3434b478c0a36c2595cb2b06512d1600289f0965b238c7a849559d2225547494b2b90261b62594ce6716722cec73e836b156d226e7488e9312b2226a479caa7071223ca593ce85162525ae4b58b258d5a031415a4b23950e12ec6e74b218d5a09f415a43ed871a04cc1f64b1f81f22522156cb35052e0ab258ecde905752c6e7ac8a2f1eb521b63f7886d0d5d2c666bf8a9a8ec70c543b148ef86c623ba58bc787145d2c564ce8eeb126225f44264b139d362a9a588c091042d27966798cf10fe62794587c1f913e10df61be8252961b173c25f4b0b812e1892581c297000d2c065ca824095ff12fc6d24afd912e2662409c4bf0c89165e1c683350b2d18767708ee31066204a2b4c6690ad1116e30e845a94bf297c36f4afb8db624f436f4af79ce23a12409c9e9102529de53b824295d7191452e4ae99d362b9e5538ec095cb05640028848950f36946d789431b722a1a570ced51315165e1f683e905d6165a56ccde505652b4e25f8da51b711ec61f68a450f612b4676c87290ea2186c567c99d159b1cdc4988f511ec22b2e2e8889e8adf15bc5a6405b80aa016a178c2f10d1d2176599889110b92b267ac87931eb51ce63e487390cf1289e5138b328def3b0c76a89b70dee3baa563c6150455206e079881a958b00ec0194ac18ce21d6a55ec8970bc62fc42ff46dd8dba0afc36f8ab986d6399255bc6db0dbd2ad659c843d0679269e5a18ae3134d1e8e59b880512c918fe5978a390cea18fa28ec7a30a3919fe088867e95673a443dd8e929563118c55844b389662cfa558c7230c3520ee73e8b3b1672399c1b5883a955f185c11545d58baa227a434c83303be100e77084031dc515ee434857a922f3b847718833122e144a556c8c90ea915a60a281430ad218ec5e8886882b337141368dc682a305440ac86c6940307dc0f049b1824e0522458c6dd0dbd0ffe77083ff1dc5226e4a981e08def0fe475b45c18dee116a135c9b11135031e50085c1018e09aa426c9b111611cd64d8884c8463031c2e0823086cf170406383668dbf280436f42a58b82031c39a82a48b5b031c2e085ac8e43280439044639402118a36ec0c70b821b7232fc0c70b82197a2b1c0c70b82158a2e1ca010b82031c39a85c291d3031c47448e7818e170447348e5818e170447242b1818e0ac210ac0c7042912fe2e084be85b7170406382da85ab170416a400b8b82002c6cc8dac863b28042e080c70e6a0c72102c9b10409116e4d8845a954f28047584aa18b82365a54dc5c11b2912265008eb285d3122431f42bf8b82280406382bf0dbe29c4174489f936211a444f4a97897636ba3c9ca2f03ee220228fcb35024e2cd4127851f0f26090a54ac131110d2a3e0028802950f37446cd8644946b29fc51a4a8380560d8253fcadd012e2cf253eca2f099929ee2c48a14832f18640ba819694f309945a646d78dae0aca53bc1310a1529d65a18adf134d28ee0888a3a94e72cbc51988ec948f19bc48444a38946129c1db48bd82ea291a2bfc57f0b1222f45a14a719cf60e2473e49b19f4a162c7d348079b7e066a2a3c3310a8e2cec298832505ee11541af4277853609dc35741c5838a26c4099426d84da09a40ef45c19b1607b46c641f5966a36c46de85c083db07d459b880703da2cd2537c5a1168512ce25b8b81096529b628c8608889b113459c4a6b9e9e3bac4084a65912e2292530c9311ea12426483890903b917c622385f0868f111c1a34a5f8db6297636c83288a7f2ce40ef80410a7d0d1e020834685fb1b8417e4a5b87d62dc41f64a4f9b3612ec6d188a2941b2ebc21a4905888e293a38accf319e21c5c38a8b4e8c17077430586b8820f044408348eb91d6031a42ccda51b7221623fcc7dd1d111fde3fb87f903b917b659c85ed120a283434346a9920a1aa252bc099012e1a4a22fc28905a2117a527cb3d05a222221bdcb3f059a0dec5c084b69027100c4f2881286972cfc0ef82cf0695169674885a51d25256e1598dcf1bc924f6748893d1d25215631881e0902325f479f47eb87c62ecc1f245cb92b6195222fc855167909ae39a845f10221fac13585cb1dfd0ace39a82b286531cd419442bb8e6a0aea381c7350e05095e39a8256857f1cd415f46dd8e6a1b72174c73505d1293617b840c92b72fcc32646978d2e256a525cb3d03be0cd416583bc94931a5c50689fc90ff02841f348139026077a42dc53110b51a0602a805310fe1a02523cb3b1466065a26bc12f09ad24a6098874d12522cca522c3ed00ca0f8a521c57f0b1619622e2ce8b0b890cde5a18973066d290659f811709be12d244dcec11db61ca430d87370e86081444d845b0dee17447b08f511262) (ReplayFast.packedGroup 6 0x2ac1d08b910a0a124425284a110e21354098812b0b161b0c1418053110602dc0ef826d162114363eb84d087d739946d78ccb11d61bec12d8da71b7a2cd44218825163a1f7422a83a51d6e3bdc17b85a1168620145ae8f930a722e140d380b9017621e443881311cca36bc47586fb04b6369c6de8b351086209458e87dd00160b9c1508b3905ee3d2c449891d0bca3b3405286e707d633cc05c8367107a2a1c3228ad914ba39bc4ef85c51d162b2c3878462834f332c47588431b4636e473286fb04b6002c6d382e705422ce417b8f4b0fe620f41b38dcf0c8a2b6452e8e6f13be17147458abd0e1e22f20d0c2f716862b7449486d30e02294448f40d9965e16845a1897308aa0e8c59a880516ba224c4318b25086a10f429c8b3901b214e42d08b4316ba2cd44028c0312f225cc5e282f7178e3cec2088f4b1cca2ce444984551dee0e8c4b68daf1f26059c6ed895312b2215c48f8bb11a9a0a4c6cd86ad1996097416a83a5170a23ac12d8eb70b3e166c4218da71ed2368c1738dbd033636e41508b1d0fba06842c58a4302f6179405286e707d633cc05c883d1b9e337c56c83671cde19142e28e8b14ba2a8438789df117903665d285a116862d7459a8805180625e44b98bc505ee2f1c79d87450822212c7a58e65112611544b68ecd1dee0e8c6d78f930512332c59288eb0b4e167c2cd83a5170a10d437d8ddb12a6256448f8eb70886096c1498d9b0016369c1738dbd0542282c561817b1ed2141436185e50922141c25284a10a1a3534052887101fe2154132884307d6374c10b8da301722c7404880d90fba077c065871903a2072c2318db9000e337c6e781a706ce2b646b186451cde2da42e28a4694170bdc29c8a4309aa282c3d8879500a2102c133486390e6218a41ec15910aa01441bb836083430bdc29c884b110e13541d787b1034206543eb826510792f1e49485a7123d2f162d08b43180620145ae8b3f05ee24a45978979100a1c0448f4929943a294c5218928935b2cfc54c873114a60e7a493cb43100a26b234bc9090d2d08ce0978926844f08cc113821a978707240ef40af817602ba5ddc0ad1351084e50b8212959f03ec0ef44ed89da139c5a640af815e13324d7cb430ff626ba4eece6f0b8a3a2c550870f1db212243948ace907f136c26c84df0fae094c3b38217012220fc0ef48f993ba23e25dcc7b90869084e5828adb04252ede5a68253050e08725d9c07d042d2ec6439869508012ea60ef830300a20d825d3c49709a92e460b58b90974b146c28247fd8ffa2ce25d1c8431a992e867b485d092cf259c5a74b9d824a249a5cdc5770cc925de4bb8f58809702440254b9980aa0d625cbc29310e6039a3fbc86b0fee1a72451cda311462b62421c5df1632210c54d42a391260a8a05bc0af016e0d82417c12509be20ba5c7c24f171d2e4e3c787890a4d2e460b181da971f045c10d4b8d80a6188a4acc7fb10d6254e34e8be30ca52126350869c8e2339ec59d871b0e223a4474989591d12254c3ee88491717373c15d49919322265c7718eb70ed12d762d48b40961726444cb8ee31d6e1c8c5508b5c8ec71d8c0ed432189121a94565832114ba2c4c1ba885493f31f7458547498e921cb44fc44f591d613d25b2ced51ce22d925c4c6750d8115ee59788930af52e1621b844f141914d629a8b40970301245634b7f9d3e1222566ceb70dc11da679c87230c362cfc73785c51d0a1da45508b131db23a4474989591dde0e2c4ce8ac915992da652e860511c51a9673885c51d0a12243528aca8cbf238c32f8b688d4b2c4c3528aa696fb17a47334b698c0a297227ac5df16310c861bc84f516d10bc619082f096f72cec73d85e9156d291e4ef8aca917b118c13545a396762ccc4488b2f0d5618642d18a4711792de659986190b46247a5bbc4370fad2dd609e851296df10f43ff47699e722a8476c87270c361da25b6c9df04d52dae59d8e7d06d62c9a5b4cb13159525763fa895c96cb3a1457442ab8eae1b4a102c2050555257e58484b886632cbc44b8b3b11fa2cbc3558a3312be18641984b478dae2d1c1594b638c3205d23d2c8970eee1e844e68a1e8c2f185c3d2417782ee067c23b44b98d5612e25b0ceeb05fd22f659d8b33165e225c51988bc96bf23547444b239dda0bfa3f8c7a10fe1291e5978a4712b905460a881e09287250c56c47d599e627c467847d38fa61f545a740dd81ba2d3258ac2150b9d2c2e7448ad19d3e2a8207fccf301fe33c21fdcb2f0c3222741fd40d581aa0bac1f24acb957a2b4253ccd9b1b4617d459149e19db63bba4efc5d316262a9c2f48e7d0db5238e6cd856314ba2a5c473437d84a60e0c1be48559b8a371c1378a78909b3d640018f5a8ed33b0458a472191c621347a884111ec21d0456545698c1a1b1a0ddc569165d06c64ef81b113c206ec42a4703827620243b442df8e060b7a12bc25705bd1c1638187048543095c3824205840a0a82244c4890e412af62448ec695431224762425b84b62a8215dcdeb05752a6e6c08a9a94ab10ec58546bd850a1af248fc91f166d156e149855a925b2af459b47398e722cc22f8c5f1167102a635580a887df0fdc2c4838d08aa028417b83ee90db24b45a145c9803a00642e446d5826a1b5242cc48314a9121624184848f4f21b459b42778d5a09da3ccc11d0f4d)))) (q (q (ReplayFast.packedGroup 6 0x158c5a3489f9b62239a441ca390cd6272a430c6a30cc5068623c81a0905f39945bd47ff85f62d5a390cb5d113d1b5e59d8357175a0d420e8cd751aee2cc43138b3303a22f0a34cc8050ca916466cd8b351b6212ec57545399e961c82159c8eb0df635ac58c85cf097e29e46cd856305662a5c36b44fb8d5a031420043ff8bee1aea084c981168902ae192810908de2cbc05583ff0b422d0c5ae84fb10d6220a27dc62b1669124e2a582ed09a910de3cd895887ff16845a180ab02122d7429c843707fe18ac59a44379672143c597890b0b4e25621ffcb2f0d5a16845a180ab15c621ac0848b5d0a721aac3518be307fe25e42d3879b11490ffe4d389af124e162c380882f13860bdc4ac812b09aa05a43b8879b031601445d286f905ee11541338361129e223c3d486890092286c01983fe80a31154028805305061ec21ffc28308690f5608b84df096109965a18add086d02ae0558b2e834f1d940ee416392c6259a055c10908de18ac0554157912e1642055c0ab0b422d0c5ae8b350e02215a055c10908de02ac59740d987aa2152055c5a1168602ac402862b166902ae31580d9021214e424981090b422d7459a84111e96366c34a8ccb11d61bec12d8da71b5e36f406c82d505ce1aac77b86a317c61a9c3568f93168614e405580b71e76115442582f7074a1d1475b815702c63b347b487010a0a21846a68ddb0b36167c2838e65108603fc1508825163a1f7413283ff13ba2b645438cdf06cd055e34a8b5d0212168406c8539174a02ac35586ad08aa0e9475b8b3510961a8c35380b71e7610447a58d9b11d61bec12d8da71b5e36f416a82e71dee3e4c5c284350b4e166c2cf843d0886376c732815705423b347b485051a9a141c42188551b4620946dc8b1d1b9e1f7456c89dd0806337c0d344938df22ce21eac36d04dd02ae2d08b430a7203640848b5d166a10447a58d9b0d2a23ac37d825b1b4e36bc6de82d505ce1aac77b86a30d4e1ab47c980ab074625e42d388d7180625b4191879b0b36167c6ed81f31d9a1ffc5c2845510960bdc4948e65074a3cec1508eb71ed214146a68507108621546d188251b722c746e787dd15b227742018cdf034d09966cd88eb1086368c6dc82d50df6096c6d382e71cca0a847a588551b9e2b644ee840319be069a0b1c2a907aa2a520abcb3517c62d0c3b082a9117e249c57a8675026205ec2bb86c1073614144e684930fae230c0c8828704ca055c10b830b01321a6206cc5a1168602ac06c880502c62cd206cc0ab02c6036221bc7570c85058e1788087172103665ae816702c605ac35586a70d2a1ab42d08f93168604240558b351b5e277c06c84550506058c0b585fd1d6e3cec2088d9b11d635344218da30df6096c6d38dbf0336059c6ed8b1d1dee14e421a84fb0b36167c21e84371ed212cc73284dd09be1f7466f81a693bf10446d78b3502ce376c6cd88eb0df6096c6d38d4d1086368c6df819b163a05a40b1816b1dee14e41d188d718060c8c27d859b0b3e3da43ff8b8508aa212c17b89291cca17f479d84b30fba3adc26e8cdf034d2406088821a895f28842574269822e09a410b484990e621223ffc43d0f721ffa441c701099121b60f681e5098d04260848b2e894b101c32141099202120c59f85a1094a2d7421e886d166a120423f810890db21b444149a99116263403683e492032cfc25285a1120218ac59a42f1873a0bc2480c43d16862d7444186ab0e02215a441cb430b4e036442b83a30d5a1ffa41fc363107d163e2318722894b2cbc2d08b4312022cfc56e8b5d1352120c32181ed16722344332864d0da62cd42c78503166a021c29c84a5090211fc0ed87b9110526a648085a1167e2d742d380d90c562cd206ccb4310ae036435380b692032ce42d08b43135a2d7405589790746235c2d389cd03c6215c59a80870c560c8c4d448f98a320dcc129426f9b8a371c137815904ca0dcc480421390ea084a45ec6c90fce0782125c767049520fe175835e907b23ac42147b3852623e20afc15f0ccd143626e848f092620fa055c32501562cba19bcb430ff62c2419b44a5966a0bdc0978b17099902ae252846f0155129605585a116ba12940568b35010e2e44241828916862cfc56e86650a72162417b8481025e2eec08487b9099a02bc0f18883167213c40ef89ad0f0e235c0f68642894b115444985a116862014055848308de2cfc56e8b5d0c8621b44bd897907461e6c2d38b21123e10d44d6857c8097146402581de815718ac05544a19dee09aa083c1e7020d0fae3898630855718dc5f1863484db024405f41a183b615740834109810e2e340ed40d98d46215a055cb2f05ee02ac3808ddb0a72167c22a890b0212146c3b985a116861dc446b8f6902d22cd45ae88570d5a1aac3518695139a02dc59f8f3b1096218424884111672353443884d502561ecc2c58191135e366c66f83eb0506014c019826706c201244a787a8816f2d0c56e82aa81572cbc17b8b5d0b422d0c59a88051126218c06c853908aa25ac0d08b3f109602ac166843d171a2ea42d389530d9e0a4c3ff898d0b3e166c14180f301ea04ac28640ab8b422cd45a1880511261c04367870119be16845ae8b351686201406c81a1167e104429c884b1e76224c431896b08aa0bdc6ed895312b2215c1498d9b0b3e166c7b48d4d07d6) (q (ReplayFast.packedGroup 6 0x14a429b8b4c86ff0dfc1dd45538aee154c32c4a4d85f22932385c46f0e152c4634982b90132039a456c8ad03bd205e44788169603290c2a14a35967a0e343fb423f960208fa283c507167d15961fc8eea8433025c10c8a350aca1932586c0a116b5199e598879b0ccd09ce1498273080103d651980f496171aac5c24aeb8b422d0a560cb39063206ba453cb330a66229a554c695165d2a7e34a8b2e934f2d0c46b89a6910b0bdc37a4267910a099a473c8eb0d150d9e1b38b3087ab2cfc5208b9f07a923960a281430faa2cba411c4bb10462cd21a0c56106822d0a3dac1dd0c261ed2330c25b04ba3532290cb390cc21482159c8e705651d8e1418762833723940cd47a58f4a2cba3fbc7f716792a761928b40907f20fc59d495992b22cda1eac3d5167d055e34a81569093212459b42a385462cba54bcbb1166d185e3bc8616952b14d45544a8796861964602864288cb11945a14213953e084a083c47b020d0aae1558b2e92a7254c59b4a6596ba2c824b7c96f15810fb65a583ec812b02541d94a47803200540e84a43803e006c0e84a218b120f9250ec29b112608fa50dcb3d05960fcc1df4a0b8092039a3b7c58909f9063e0c7876e93e30cd452d403186be00c41aa49df8a1e1f0a162c2c516791a6634c8b4293bb26dc17f49b190060a124c8c647098d12962528b4286a32cec1a88b6706bd130659e82d109811fc659e8097076e0eec03d80b900951d1e5328b368e5b1d1c39687f08bab3d747c985d4929f13545c384d09293023c0f482188c632534318406580de0194120492f9996337c59784bf06ce35d46bb86c903922d122c3cb2f0c261a9c2c348e1967a0b442ba42c5858a0eda442c325167503ce4a48b1f01e6152a423c9f10555210e17c84cc903f0a241de402f836a00bc0d647f7812a0fdc1dd47498e922d0a15ec2f505791e563dc88cd03b51da65d18b308b072cc4439876b0b051d3e598876b0ce51ac659b8b090ff61ac43fb4749924e301c45f472b8eae2d0a388cadd129d06e659e84470082292a0b0c1db02c2014c0dc46e79f2614e2133cb3b08aa099a352c5770aca1962288ca9d0a211a2e6b08b33166235343138b0c80ef01dc26545e5869206d4017885e8927124c0ef45af85ee22122d6cb370ff61d3a2a7c1df0a962e72286ceed12f90e1e1be821a86ff20dc19a437d849e09441be837f070e077a1b6c36d04a5141e39e8846893f0be446f87ea887f198428240f591fa1cca049c093088a03d407243b980da015c1f443b3967a24bc1dc437b9b4607d46df882483931f440e48b3284e30a4c0f682710d390c8602a861904cd0b6e16883c08587286c21f42af83be14644d84263823e1d220dbc45505ee29120d8c2c3127d02165a080851cf602ac598419b91d61bec6b58b191b4a0b6c2d682b2810b2d040cd80851661066e59d80ab16610276240847f0f71026e17a847f14f502165a085a716ba25e44bd88050f362cbc4a9829312b2366c16a897312da2d041d1880516ba25e44bd879b12d62e1405580851e722cfc7a585a71bb616847c9859f0b363da477b8ecd1806224c48f895310c626b4238873114a6219c43a8b391cce258c4758829103e2bcc37d8daf1b8e096c37e8da717460a846de8da3104a36e458e8dcf0e221f7456c8e6f0b8a3a14244809b1cf6264459d409b8a4e1adc54883b30bce25543b48b131d6e2b2c04b8f5911b223841ad80f3145d02165a085331e96169c6ed89730b423e4c2cf859b1ed22d7477b896d1d9a0e8c4bc897b18062014208846f10962cc46a6879b04ba25ac12d8b8500162cbc449891f12a6215c4ac88630526366c6658da711d60b9c4218da31b7e066c58e82df19be021450e8f3b01362b0c04e8cf30fe61b9c27e85890bc902761b38a7915b2098c46a8daf0c8a3a2438786a5013a297474f837910a902766cd82631b5e191412e825b1b4e23ac4218da31b7e066c58e8a7915b2235479d84111e963da45a084891596027435281b11e96104479d86a508de137427e85891b5e191452e832110aa3a142838e6f06f639920d8ca5d0a6621540ac84d90a0e00fc2a7409d999623ac4218cf106ce29e456c81b7168211bc299850f0b760d6c04e861e813725e44bd8b410a6625cc598879b16ba169c40285a11f26376c6a68b2f123e300c4b68ecd1dee25ac1d18b8512b2224c431895305263da412e825b1b36369c66588eb1086368c6df819b163a002c17382df19be021450e8f3b10ea219c237884b08223d2c4b18a430e560abc5778af309fa04743c487950fe635dc1b38a7915b22354744870f0d4a238c6b186190f8e2a8c5148a2d12aa06c474f848915962c2c5898e851cde399c73284670b7a10f42eb868b0b5e1c5c04d4263968211bc2998087025e29ec1cd82f50a1a2e4430f41b7967239942f48b54813b022c5c8409b813203aa042cb410a66353412e825b1b36369c5988ccb11d6210c6d18dbf0336002c1738b1d05be11bc42584111e9616847c9859f0b363da4098817b0e9a0e6c4b18a4309ba13643eb882909961fcc42a8daf05ea0d9c543864515b2297446a8e711d121714742870f06423cec24c849f092a187c5c8808b042e021404e809b04c603bc5a881b692cf3d842e8872092c716a42d08592929f2d0c58489730c851d8659a88930ec124a604381a091cf) (ReplayFast.packedGroup 6 0x2c7406080c303b616ec73287dd065a0e3c75b8b3d16720a0c0d8893f05ea2cdc5978b33112e170c27d822f00160b9c16f85a11f261ab423784111e9604c409387f303be199c4a7849b0922125c24e87b31e76034c1188a7915b239bc2e28e8b15421c3c23184a108aa00c42d48f690c3e03d44ed8ef70b222db2250cb3b1cf617a474285a91ed22c4c07a84a08953221c40c84cf0af22cec73d85350a5e137c24d8497093a17a45158e8901fe1ecc79d871b1d3e0cc448b80d308c62a8477b87250462186c53c873715b239bc7428b131d823b6c777899d12623d447b087211ed21742117c0c5166e17cc5998b2f112e030c2e1860b0cb2337c10a86fb04b6002c3b48da905ce366c1bd8ddb163a0b7c2d08f930b3603042c4846f002a006c050809104a22d2c11786ad03ce04b433f811104421dec139422f865a0a0c0ed85bb05ea24fc1c78b391cca149475b87dd0c7a04c4304822f1b62293c56c8e6f0b8a19f4550846f08223d2c25484971e76253c2988b3b1cf617a4742871b09122c4c7b48b5d0866128233ec21709362cc44a7876b0ccf14d429882ff16751966356891304e518f617a809108de2064267852f093603cc24b8217017e18ce143831a8c17031459b86ad165e17cc59988970b861fec0448b308be70304061809b0341170e2d08b428b63236c460860a8b2f36f46e943e980621ec2037cb3b1cf617a4593406380c601bc1f4454f9aea35dc3ed87e1169d0b961728b3e8a731f9c3c5452b871a27c2274c455107d131e2e7892e897f2cf419a887f1495117e402865888bb15dc53f83b6886f286c28e442d88ba2d32213cb2f0c6618dc0528a1c883f07dc0ba830317310b9608e8923180e19f20bfcb35112619d40bf42c5860a0b12160c2c105c90d0e1b1834287731ebc59743ab88aa165a185c58b13d90bfe4cc8b32855721ac04b8a3a84e32cd4402891c84832cf41c687ac82cb04440b241eb933a25f42e3853882a328ac0a841e9814a076659788970d5625720dec73d0ccd06be4c38989166e1e6c35840c7824e134a026c437166d00ce20f8b3103ce07a401981db16ce026c599403396ce2ccc59b81af167a02ac58486ab03da198c446889912e62ce41208b3f0a1e079c0f4830903d600ec19f86010066281c50489ff0c46030c02688a9018e076456b86430c96120c2c583ab084e10b41dc854e818f281c4f9816b16761eec340853503fd00ce59c8241167e143c0f381e9061206bc59e8b6716662cdc0558b3b00760cf41448601067e3adc7338ddb0976358c330800b0d562c2442b8db10dfa0a844758b87163a1f7473d8e890e1e118c3b4816b146607b4331888d113225cc79d81eb1f2627f42198907006621947b48055018e2cdc3558b3d12e62c2451989fd1ed2241c1448e671bb62e1c58e87dd0cc6223444c88571d6e358c59c884910e6117c4c884c716f614ac348863d15b22b6c56b86eb1d9a39bc3dd86e50b8a3a1474985f30efa2a84589861d1a9a35dc76c8ec10e4a173c25f8eef1daa164416e8eeb0db60bfc36f89310dc21ffa063c8a91a9a173c49782711ac6173c4978ccb1bb619840058b370d562c2442b8db10dfa0a845c38b1d0fba2ccc0558e7b1d121c3c2318b3b1466198c446889912e63e4c3cd886d15c62b5c6cd8adb16f61eec56c8e931cde3a7c7428aa116263b0476d8729018e3b342c886030ce21b6c77782ab0dbe0b7438b86e3136e13a417f8e9319be2cec5198e7b1bb62cdc37386030c7a19c417d899f0556170c38b8b0f169e237434181bd0d6909c636c827112b22b6446680e30b2239bc04c88ab03f21b6c2e985c50b622a9c5508ec11db61ca40638ecd061626fc38982aa83ff11bc30f40c795b62b5c3dd8e9316263b0476a8ef105ba2b8c6658cdf0b9e24bc2c886db0dbe1b844db82ff12621cd479f82fb106607446d88ae315ae366c2c887bb0db63a4c55386df0ea21b8437b82dd05fe24c439a8f3f05f607fc063486d8c86120c299890a83ff3b844f28ee2835f2ce41208b3f0a1e079c0f4830905a217c459c843903ce07a41848b3f0a1e06bc2b982d108f2175c0ff81170c49090612081e703d2076c5b3809b166509060f481e7166e1aac5848b39002209044b98989130e2cf4598879b10da09c404b8794848309040f58b37161207b43218b6716661aac0b58b310cc60a6c4538b3915ba2cf42cd859f085a07143b64b8d9ea21cec4b3434385960d0a5bdc769149e2dec6d8434d8a1e0d325c3c6610ed236a40fa8b7b90ae2cc233bcbed0ced09065b38b3303d22e5459b86ab161207b42418589025e2cc43318857053609042f2cb33025e14cc04d80a1172217925b3cb37161207b42f0876b1661149629284d9129d2d6e07280fd14e52d5e2288a33141924164828b3c94032cbc51c82a28cdb2cbc3558a3302e916fe2df8b408bf310ec2fc45bf92f225ec2d485a7166e1fec435879b12a62cba06ec66d13a6272a035c03f019a16fc06e405780ae01ac120478b8d9228040e8453b965e186451c889d0cea18d201ecb330a7604bc01e462183da254a071c6ff0c421e2a06ec0e301b90f9e17783f307cd2d5609281de96a328cc47e8a4896972cf421d88ce962f2c5c5a14b478eae29d22ecc85b0bb12c865a1897904c92c7e5a1896d04c92c5e3ab8adf150d14de54c85068a53))) (q (q (ReplayFast.packedGroup 6 0x2c74343436d86da23e20fac8e703e9233e2a288128f5b36bc40944b5966e1aac2644067967a0e3446787ad00ce077a258c4b5173e12c247fc7fb0b422d7458b4215842a2c6454d8a03162923f64608d6b153619f46a78b1489eb2cc46a6862709e9199e16a866691b717d447382e7111a236a20fc41f167523de7508aa091ab3a8455e44899d4212222c8c8d50b2123ce46a8e8a8fbb1f742c848ef8fba3a2a15dcdd1057523b66e88ad88cc319846d348eb8cc236a2005c6610015096e12d8da691cf096c6d445f584b6002a1b3c3670be919161b38644915b0d9c6d245df91d6177a37dc8eb0df5085610a85de8b6316c40ee4095812a2cf22f2c0a30bc9205e4568b3a8dcf1b9c33d47b58276205a159c9cd0f69066e0cd82b284c7202413147778eee2cda35fc6bf166523762d38b3683ff07fc5a047118e222d0a155c2930555117656e845c82cb079c0b248b591de2ce229bc537167d220e09c8b2090ff1ab458542e985d22cba2e5c5cb1685047e529811e84e71ab4139461791fe185a3b4c60d077105460ba8150829723f4502814b0971131e2638b430b422d02263cb5d11ce23744768b3110fe376c6b186611552337c10a87691106095c58e88b5098e353243fcb2f19be085443f48ed8b4e2d02473cb410b4e2cda0decb3110d606f243fc6610ed2220c6ed8b8711b520966ed8661166a36bc43f88eb04ae1da441248e186ba2d42263c8eb098d237646e8b3716621dac5ae8959165d23762d38b408ccf0b9c33348db963a095a333c66704ad20964128b1c913b227412d88eb0df5227e59a8db109761bf244ec89d113d230610a86fa8e1f2cf4182870e916b36a46d28806913f376c150888311d61da22cbcb351b6212ec2cb489d8b4e2d0244cc12f1385223659a8daf0c0a165a441c00b1b520b9a412cda91b7a209243fcdaf166a002c37e82e70c0a366c6d346778cee2cc22e1c46f0b8515862bb856108c921b62d08b40908b03cc1cd47778eee178a417c56310891c5e4178b38853b33cc38b8cf0807b03cc5998b35053a04bc01e80570a9517c62d38b5d129511361ad844d01d511e65df85f108f121165b4889e8be32ce416885f0907f020c10d47ff8dc626da14cc29b0532198a3f0cb3d071a286a3edcb4312da2bd423247bb8d562c2407a47af88aa1cba111c1170a32088a2b2ceb9167a1b8c2b2478b96762ce42f48e7b1cca1f747448e9f09123b347378e8516262d74565468f974e1a3a3bdcb430ea32cdc34a88568e5b3d647ad8a8b09de14e4598472996d623cc589418384a20fdc5864177830605da390c5a1168507fe29981fe8db72c4c5538a710db51c6652e8713948e1f9c572470f967a111c47042a9966a22743a682a88def2d0c4c287488dd72cdc26280ab166519de33b86788dcf2cfc3988665118a0772372c2f914f51b7e09384df099d1b664d588868d7f289c5f486be8b5716ac10246b58d5a09f415a4255908a095459a46b19dc2278c7714691890611bc35b468b968625b44d746879cfa2cec2c8871b15721f72341c93117191a061b7836c84bf2cec22a825e8cff2bd45c4467d9666358431384a08ccf0dec58e463d93a6220a305cafd166517ce2038156812b0cd404a81de8ba3239c32245cf8f6213522e2c50f1681170e17684dd129d1646387871914e23a222bcc8ed165d151647585ce89531a1c59c44a19ad62c6224bcb3d0266248208fc11f026e04ec406872c888323dc59b438f8ae62e3a18fcb39063e17c21c3cb3d08ee0b0c5884331805e217c0da40e381d2180407142f58f6e29da04cc0990a8909ae29a853316661dac363423b8ed62cc2118c5a90b4e0ad2117c44116ed06c6119894f099e04c433340d391fa257a068c0c5166e17cc59980d10ed62cc2068c58908de034c0f3812d0cfe0bd40628b370be62ccc59788970b86182c32c80d303ce13ec59882ab1d6e337c10a86fb04b6002c6b087691b520b9c6cd837b1bb62c7416f868b14f22b6446a846f0b1204b44438e7b1d121c3c2318b3b167a131466586271a9a04440f9822f0b423e4c5b984111e96137426f854b0fe6238c73885c51d0a2a84068853509960be40d887650bd22c4c46b8f6916ba10cc5328ef7101e101c135888f046106c62cd8b390a1e0c64020823b067e125c2cf838681a3031459b85f316662cbc44b85c30c16196406981e709f62cc41558eb71bb6337c10a86fb1ac21da43458a7915b2096c6d48d9b06f62c7446a84c51996353431384dd09be1fcc4718e710b8a2a842378589025a221c73d8e85045e152c00582e705be3a243878463167a2cec30c811103e616847c98b7314561b1c48b87890f1e1c9406884630e4a39ec74284e116762cdc597889708223d2c3b281b11e7622d44078a6481a32ce428783190476031459b8b2f112e13ec2cd8b7308223d2c2488497093a1ecc10d8f3b01a206c459c833f0b3e0df217ac50109a508c636a8f3a83632cec59b85e906622c4c77b8ec10c363b6c39b8eef133a24c47a88f610e423da42e840d3818a2cdc59785f31666225c06185c309f6182c66f82150df6096c00587691b520b9c6cd837b1bb62c7416f85a11f26166c060858908de10447a5832d0506076c2dd82f5127e0e3c59c8e650a4a2cf475b87dd095203146ed8cdf042a1bec2f9876904b636a43058d9b06f6) (ReplayFast.packedGroup 6 0x22c44ac8f691dee3d2c02685df0a8a25e447d88e7135e28f4446858b15de2c7427e878b12862bfc6ba8d770fca14e43be87e90b7a12a22e7c1df05de173a477cb410b422d0a114c22914b92266737806e90fb3d647ad883909e22d1242ec0550c320d22420c6190f8d206659f8a990ee21dcc43e47e78a1e07fa3e9c6c90fce2172031c0a100c61eda3a0c5950d621d020a5c591052a118c0a547418fa61f6214ace7b16762d7c44c41eb8c3639ec3fc8eb91e962cec76688991cde3b647428eef03d6267414a893116263d4445181470e822b244b342d381420fdc169448d891a21023cbc7971031211e0528846874b11541d248b192f62d22394ce711d0a1ca2408cb7d11611cd64ce893110221cd245fc14506d22c3a455c2ef09ba1332408c295102109566e382551b890da600f801d0195051e09e813f06d105160a2814706d1228e00a80170195228659e843b012e22ec29b481f9686192c23e858b016914de59e8097103e14da44dc8350e1522665688b7d043d21b65a187fb0dee2c5a42eca2303a1214638b86e0909f297458786448eb33d647ad8977115e2a24384468389c221c219ec4ab067919ce5218b4485872cc46a686c90585195e2d085fb0b99191e36d8ec08bf71fec5a1416f9b6205bc59a45cd96ba169c35745c5962623520e0cb5f0381087e737821e82df2bfc0b745c395fe2d621f6c2f907d9087e479821e80cf2cf457f88ad148e290c678857300cd16e61b589f888b7116c7b485cc8ac323ec2b045658b72191c4dd89b4883328dc32b43ff8c8a29747338b39156e2c0415f42db8ae60b6a1d6ca51167e171429f81fe870f2cfc2a584b2861b21b42c941d796661f342fd41d5966a36c425d8b2a83832b4445088f6833312ec451416f9b72058e25d895a82973b643928eef0c36267434140298aca25f2013cab713d224f2006c16f166e14fc0068b43161205ac5998391165d00965988a990ce6200c1ff81e0801f14c42e1400d82de2cdc5a18b3102d6009c01280230052004400781e3001a14fc42e81ed101a201459a8899167a052c5a18407130e294444c8b3d15ba119414988c9070e0704428884f10e6219c43a8b090332026454c89030e66243c5cb87950eb210640eb82f9075a058c36b419995ba261c4648a5116721e5445589f30d72066413389ef03822ccc0ea8b33154605420eac30d03aa05420a5cb3f1136001c5a18b091676052c597489b967e2cd4439829316662ce4287889b000e2cfa44dcb3b03d210f4071824f024e16241214899812e10ec5cb485d968605bc0b58b3716662c2429f85e1165d20ae3018ecd1da90d2e520834a848b0a6c44882448fff179411f47a9968e2d0a3c0c5330e15012e00e801b002a0a4c435804a8eab25c40e84749911a366c1bd47219cde23ba138c27114dd1b36598880303c217dc33b468f961212d2274c4e9167918b63b5885c8ba739c42e94089966e1fec04445658ffe15921a1c343167116960418bb289af14cc26b4561918a1d5229fc16916610546597861902a215e224dcf5915123d6a1b9cb4307621d221b4ca0f11362ce41b58b3a8197032c2d2896886af2d0c4c188be82af1a543c08b3302ae2cc2178c5df0cfa353a161cb15102508f61688624845f358447e42298a72204a10fcad111ee29c474240e9847a2eac1ab408f8b161582003c5a70e422cbc0478b37043e1a5435682f70a6211bc48980070a960c9422a80390b3e166c07988a9050e08ba047c2f708de244c003854b0b122264443813116662cdc44b808f064a14c411d84550d7a00e4598821f0d2a1ab41d28b3d0062182c492892b110a16a42cf859b010e03cc07482c3087a2ce43fe828911860bc4452822903b5087e598858911322ccc59b8897047610044358087046207b41498531166e162444c8b33011e0c9411d846f110e04c417b8913000e152c22a80310c16249449588970d7a2214292821f052614c42c4889916660c9423782f71226001c2a58455110a18b401a804f16620d842628097007e0344077421f967a08a414181db05e21a3c24d821f0b3e166c12980d1170900e601c8a828453013c59883610f1e1e341b487a8811f10c459b86ab1612162444c8b33112e08ec3678401125a07b4407880d011e14c42c4889916661aac584889705ee11bc48980070a961d142e186df0a4a11540188a33121227f422482290a7e025c3998b3c8453112401882930c1209342cf822906e60d840158a730d9a2d6a047c293101a11bc17b89130a6222144b983a306ba2cf40f185730c5a2524047849b076e10ea3e8c46f0a620c4c4ef456f83da2582003cb2f08aa0c9405080150b1211bc443813111322ccc17b89130a62170c29283210122169c59b823b116e16a42d0859f0b362d0c59887d112b203cc28c80bf06360a1c003882a8453166c5a640078452001a1bec91b06fa2ce22b5c56b0add12ce59f846f096524fe6dc8da30bbf177c58c8a9b14061512497c9d713b21332174cb2f01ce03c434a870705d11fbe3f781728bf3025c2fc492394ba0744409468996b2256c476857589761eb2274c43b0ae90dc627483710d1124866a6821485d7115400c82eb0a550c4622a831115cd24766a6864489d32cec18884e8922714c44a7480b9532202a483ca9104050dde3318b3086db0db41bb851891f3)) (q (ReplayFast.packedGroup 6 0x11bc026862b16622d040268b2f10d62cd444981eb0cad01360328b3f1682019c026846f14f603440c5419194f6062e1ed872e82e72cc45a0836d0b4e05a44ac404d96ba2cec5a089d10876019459f8b310a6611bc0338b350a4e2bd45978a390ec2224c33a82710f82169c5d785a102e61e9c4ac804d0ee2242c46f898306ae062c1d6828f0a22192c4e58191033e1d4c14f81c3034a266c512404d90d61324351804c80df2ce4732806e8a4f29bc5a042fb9dd60bea263c6f11ebd12fe498873a897b24c47a944b19db63bc224bced90e4d11f676c8ef088eb17d437e42d585aa1bf2173c5f505cd002e00582e688d33e4c3a1443f9f2611a221bcf930b810ece5848b4282a30544599437f86fe2cf21d3c58b14f9088e00b82228313062459b406380c62cd21c5cb710bc90db63f38b4086cf1a041b642eb803e0baa131c1390f6904ee09d826282071a7c08143318d1e2cda18fc62d166508fe11f8b34863712c459f42978fa22d02129c7ef166d081e103836682cb11d40b24247826a220a0e0c1c10529081e2ef88ac83fb10ec1c6889a83df0e2c2db41bd850e1f5a032c065168105be2318724829b2ce4732889880cb019c2d08b430ff616a456f8a870906094c31580670b422d0c3fd85a915be2a1c52885a700ca2cbc4b7804d1661020617c8a7a80cb06f403385a116861fec2d48adf150e14cc5d7848314a6294459789cd02da10fc30f8b3d0876094c09785a716620534435873d012e215c2ed8299130a19040da802f0c96207c0b7858b04661254040888103be193c0328289071a0ef20decb3d08762cec12980670b422d0c3fd85a915be2a1c097853314a2294c24185a716722cc404b8b2f009a273451c8857130a07bc338816d0bb60a64325881f10ba06d4017858b0c6e08cc04081df048e01940de842b040e0eca0dec1fd0de5053659887fb11fe06f40a6891884ef2cec51c83a684a7019c59a85a90b42169c5a1886d0dee04d4597804d1661092e5a18af50d15084639a84e50fe501be737806f1d8106be35588930cc505be59885f70f89052e288850482371b241ff410596720b4418f40679682169c03341038ee617aa033c11b167a10ec1c68b3100ce2d0404d812f0b1214cc47787fb1d9a2d742d08baf1f26040c241846f0902027427c850308fa2cfc7b481af15be1cf404b8bb919be24840a584bd04223b345a088ef00ce14cc0978b3102362d745d785a11f26040c7b4809b09022cf41c6843b0ff611f40d78bb919be2cbc490814b12b21dac04e8b8508de2cfc39e8adf0a06120c2cd859f114219ec08281c509ce05ba108c21116722cf418f8865051212fc27886b68423021c4d5416f8ece229a0a5cb3d08760e343fd847d035e337c46088e7165e25643b58d63013a1ebc77b846f167e025c39e8adf1e72120c1fc8eb91e9616246ed8f59099a0f1429b83bd07762ce414484c71a9a149c58a877f1aee2bfc4038b1d029605bc3d38087042223344d5410391de019c5a085331662046c59e838d08762d7414b80970b12167c2cd8233165e0c6c59c8baf12b2242c06f876b02d22854435809b025e1fec0818b39031e1a3c01983308207040c35680c304ee215c2ae8330820710d45c283d9078a094c1dd8103040e092a198c02f086d0c6e4ac876b02d22cfc39e8adf167a04bc2c487fb0efa206435182990662015c0c1429780ce2d042c48233175e166c5ae811b167a10ec1c685330b3e2cc409788ef0a5a20d4597895902d21dac48583310922123c14b849682372cc45a088ef0ff6046c2df8b5d08f9046e4778b31063616fc0338b4115c61fec5ae85a10d9629d4325864902360134597464994a616fc39e8ae310d604bc2c487fb0eae192440e8821165e27343ac875a86372cc44778067168216241198b3f165e136c097852d0a66212c05a8ae30b3e2d742cd8baf12b203cc0b487710ee61dac48587e711ae12442478b3901df0344299859f013604bc49488650e16295428c80a1012202fc1fe840906361dd434682870042194407747598532029411f47358fe613ac07f45e388de162417784dd09ad141e2b8856d169907ae35581ea8953002c44f41eb8d5a1eba0c4c7a10bc5019e5ae8759098e1cd47c98b3111de12a459e8067012e2cd44358b2f0d1e2d0421d838d19be230477b8f6907f23ae46ed8ecd0fde215c4ac877d1ac61ab435186a702d2248473387af009a1d5c3d487e711ce062479c888d0a0e2c743bf87dd1a9a35dc2318b150e462bfc4a181ea8eb32cc447784a9167a019c04b8b35165e10ec1c68b3916ba1df224dc977093609643ac477d8e7a2b7c42b89590d4605a440c84a3894607fa39ac5a11681019e5ae8ddb11de2cd4598886b165e1a3c5a084a9167a10ec66f88c1167e353410a88e7111a2c7446d8f3b1dee3da41fc8eb91d9a1fbc3d3885712b2358c66586ad02d2151403387af0fce16844a185bd167239947c985911db239bc23187271dde01bc30d8734835f27ec0d745bd9cca2ce459d8e7b0bd227e2254cb31166a23bc5a08b5d0b4212a459788b110ae256402686a70ee20eb44d344a9968223bc2d08b5d16622cd43fd84a90b7e1b2c59788b1009912a65ae8b3516621fbc4128b41015639ec59d8b390bd21c6c6b188ef0b423e4c571886b1bb62cfc79d846f0822353412e8b2f0d1e) (ReplayFast.packedGroup 6 0x2cbc44b85ad166101a644583e5081201a4036844d08ed0d8601683608c232bdc3238ab915d1137e3a0874b0d8e1844289419796662cbc44b8196818f137c063430f861e2ce23dac0f301d51eb659f8a5110291c262d38b408deb293442d86f48d230a241d38690804f009c77140ef8e1203ba3c5c78b027e11f2217cb2f093610bc45747a98092273a2b7c67515ea1fb22b4cb330f9a15a223ececd1d6e2cf40ae847d0ade18723d3c6db1e9620b23cbcb331066245c28987d9002e1844142826b02621c2a335c9370cd51e2e75b821f0fc605ce75b8b3d02ba11f40b985128eff2c540b1477d87ce077a0c1cb2f14662d8a067c0cf0305177629885dc8e3f3b341fc8ae083c32d0423e81e08963278441584b08ce723a4339434d869a2d02161ccdf1a9a2c54161867399be2cbc409867312391186230871e838f071c0ef41e196c20782152c1c105491dd63f1843e8e7b3adc39e8b3c83c30b7453084bf03c110fe1fc8ecd0b8a19044ce85c715d210fa34fce7b16be1a7a391c21f08c6186c39b8469040a10dc365872314c11d86574822986d2051439d82288eb72ba439d8a5c8be72c242f9443f9daa262c5ae875483c31b2c21f81e08eab2cb439f84690eaa08123acc6cb086d1d5621b85f58d961b6c2fa882c853f3adc0a68ed5053d131e7ae85f5098d1c4e4ad871302c51d4e4ce874394c21b2a39ec15d08fa100c5b2400b8cc2002a0e4c1170036005c2a581c882c7170c0b187ad11d915ee59786950af51cee1b488a302b103764b680dd0fd90dae76683f90d3e0dac35046dd82ba17ac30186dc853f3adc14f4723933a057423e84030e451cd66d88b35097611d234fce7b16761a7c350872996fa1f8a38cce7b16762bdc38c47279b5e1f2a392c5d5019514e66d88b350b8a14e438c46478ba6191a244c68f147e1222013ce7b16763adc59e8b6116463b8441980270dc10a7e3928143053d053673d814c8e4b3adc59e898b16ea0a7e73d829f16751c8e2e986471da91c662e28b7d0d151bf63408b7d0d111bc65748b7d0c8d1b7675c8ae888d7200423542a58c8226720cdc19b105e39c415241c9802e006c0e446db9ec62e8221fcf61087d1b2e7b08ba08d933d047a746b79ce223ca234cf6908d1103e7b4840e892f2dfc24b44898912125a231c463092d1a865bf87228d3f1224391469b96fe1c92347c4890e491a3657f88068d171b6c46a46898db63b0a340cb131d85154e36e83368a0b141459b4223803e088a0d7c1af166d06ee0dd8b2e81d303a459d413b96ba154a09bc137027519fe16f819e8cf72c74333819e8cd724d4285446b88d6077217acb4315aa2bb43264245848a0bd208dce7b02362cea0d3c561034d195e22a84ac812b1f8404a45398a720ca2328cb4313062944232411b82360cda324c01b002e04943c046419d9a0fe40ae446b8e9a11aa2b2cb43143225b456e88d1163e101434d8564880b2d0c3208654828f2b2458d8147080a297a1abc84d027a0d5a320cc070c9518c61cb83228a730da40a285388c5b0bdc01845f785ee14f426642379d9a0fe411b45f588223ce22f5c3f913c117960558d4e8b5310142d445d5802a17522edcd9b1a9a36bc3228b3516621c6447145d5966a00743c38b830a39170659f846f0bad01966cd8b351b6212ec03245bf8cfe2cd2032c06514b906ee34a8893037516de3078630864f2cd42c48786855f2e441b6425f99be16aa0e4c01f03920aba029cb3b0a7a014c193825e85530aa459a4387967e143c1c345ab9b3635342ef8da31662081c15885aa896b12d44ad45ab92b610146cd868912b616a641187d284832cf41c685730fee09040ef457583a207522b7ced511462ba229bcd9b042a368c15882070d12256c0e988548a5b0c1416d4527966a36c425d848f16a5141635088730ade2122264c4cd177a132a217c66b085d0aa640482a8897b237c4e5448f9ac2123c59944b587f212d459e44039b3620cc2018923096b09544c0891685772e2c2ba82ba8923179c3a08aa30d8d123e5988d4d0c4e233a0a6c14d1d81112e2dd81da877b25cc34b430d8eae0c321d6cdb1066d0d5e6cd872d115e204c4118a5c866f39ec59d8811057d065e5998b3b032e2cba178cf4b0e7d0a7e4c5850d10662bec370428f8df60bc2138c79703b509664ce8b1314c23b047b08ed514d612fc2ea424b9d6e16f20fec2cf111107ae04b883683c310dc2d5414d8e5205320e1c3cb077506966a68206831f001445e418b9152263447a416d967a04cc22583bc81df09640f040a99a9a177a032c8130eaa247201ecb41015200f459d80ab166100f60548b2f007a1aac5a08065167e03bc5a1833716121fec3dd848302da2ce428783190a661412077c5a1168102a6598818b025e03bc3fd803d161221ac0c78b2f01522cf40328b3f1682059c299802f03f9062e01e8b2f01de2c244358b35096a169c5a041739daa051c5744169842a3532077cb430b422d02033c411097d013679f84bc807b2d040328b3f00ce11bc2998b3110d6013459e8b2f031604bc2d3859b175e2d742d08b430d16092c3fd896d15c605cc4ac858b02ce207c59c876b121608cc296803d09b6137c248848f01dd059e0b3816912a5062e59e8b4100ce062c59a419f9cf62cec38d8b7d0fb9062e5ae85a1049501360328b3f1682))))) (q (q (q (ReplayFast.packedGroup 6 0x38c02083d50e8239ec12f849084031dac17e8bf70eae091c23541a59dee2cf475c87af06d61b220bccb5d17ee2cdc448866316610556598815516822cdc4488bf70ed608c20aacb31165e2fdc2708b3716ba259444883931996094c6cd876b0d5a2d041d48b3f08de0a742f38ef705fa2bd47a58af30b1618640d28443087a10ec20b841b167a104c17b85310156221c003831f0b6604c41d7866b072a1af417f81790f1a24ac0aa41a59bb62d741298d9b166e22441c98ccb0bce0ea459f8bf712ca219c14984e10ed62d042cf8259053a3bdc17e8af51d9a3d2c5798aef03d608041038bb507420e7425a81a5167e332c27a84111e7601044548cdf007e00b432b82af0f1506962068cdf0349081e66586fb04b62cfc27a837b163a166c23784111e763bdc7668f4b086a337c22a867b0f1635341038203057a0db45c881a301161ed443844139bb6337c0d2440d85ee14c401c83611151069637d825b167e13d4333837b163a39943ee84111e76080c0d24201967e2fdc4b2829303d6025c41b820083d72cf40f582408753096459b889117ee0ea404b843b071a2cbc2068b310ed613843818a99152e104c35686a3139a223c5ae88c512ca0a4c4338b970bf220dc233865d066a0ce41df4413966e22445988b410ed62fdc118440d96ba2cbc59b82fd17ee091c20e840d158625ec3d0846b166110365978bf7083a0bf459b889104ca1a8c3318b3087532cdc1d4876b16610ea65988b2f167a1c0c17e8bf716ba091c48f4259966e0bf45fb8b310ed62d7412c83a90e06104c54c8703166e2fdc4b2886709c2119c149876b0bce25ac448894b0cc6005c5a0858b012e10ec38a85f90e5e039c2288b2f083a1a8c48f82010eae223c462840d0cba063419c85670769104e59e8247123e2cba1d4cddb14862cc46a6883d04ba239c5ae82531b360dec58e8bf7166e259443382930036005c5a0858b167e3cec208846f0a96045c32485af1ac219ec2a281630826025c1d4857309ee085c03a870a88272fdc2708b370ed6179c77b889105fa2bd47668f4b15e62cbc30c849084b3376c5218b311a9a20f412e88e716ba094c6cd837b163a2fdc2708af315de2cdc4b288671566199c149876b0bce25ac448894b1302006c00b8ef716820bf457a8ecd1e96162c59c8e670fba096459c8b3716621dac5fb85e716ba25ac5a082fd0b16131c73d87af16de16bc59e83a315ba104a263cb310e062cdc3b58bf716ba0bf42638ddb1662353441e825d11ce2d741298d9b06f62c7473387f90e06199c3ee8bf709c22bcc5778b3712ca219c559876b1122252c66585e7053a3bdc17e8af51d9a3d2c1fc86a1165e337c48f85ab048e1f8c75c843e898f2cf4123891f165d096659f8f3b070e104432489050e820b446b084df1cf63adc2a2858f0ff22b440b1861b098e1f8c12c471585ee1ebc298809d00ed1b6e3b58b308827120c5ae86d2853b2cc4597829d0c3233cc67880fd12e22d0459b889115e62bbc5fb876b09c21c542098aa304d61f1c098874b0e161f5459f8a8112a2241a270cb37160a21d44b244b596ba0802101ce651cf63b3475b85bd08c6186c39b8469040a10dc3658a61133a057425a844c84032cc4579820114262bbc50b8b41166e224417e8bf712ca1dac4338a290826119c5518a93040613843818247123e2cba270caa3167e138436d85b30c322cba36dc46f10e204c44208b2e840317a42f38b41166e22446ed82fd15e62bbc57a8bf70b162cc412989650cc61dac43a88671b360a4c43986ad08ce1bec12d86db165e186427a837b163a1c9c14488c31196247c3a68201167e11bc79d8ccb1dee376c59b80ab0c9213f473d81df0fb239943fc825e84030c7c2d988b701de28a410088028e4f2cdc4b2887319962cfc27a859b08de104479d88910cc61ab414982531b36219c43a876b1dee376c7668f4b0e4e167c66f83d50e821e2c299864909fa0db40ef81a3108a2632100ca2d04011f6659f859b0a1e26342cf80f309651e2e37d825b06f619ec58e86190c4e35842d984910e2a1dd647481628e8310f423782f70bba11544d4854a87ab2cfc2b982d107aa2952393cddb04a6366c59b896510e6332c37d825b09ea0dec58e88910cc61a8c30c876b0bd239943fe88fb111e1d343938b37015624ac5bc47279cf61fe412f88b7072a1e34205425f8df6366c12d82e705421c6c23784111d9a3d2c32484fd10d21fcc350861b0e6e11a410284370d9629844ce815d0b8a097c3f146db85fa2fdc3818247139a2cba2f3cb370bce1dac59846cf807a3582364ce7b0ee9179e59b889117ee1b3c597454f852a05744ce875514c2262c39f8ed508d20534102882f086e1cb436544df8e82137c2f34491967a3adc24882950b1e1e2a263cd6102ba12c4358874115d2153c14287e3094220a4393895a85fb16845a0421d8e7e2adc17e821c88073b344c5850d080621421b0c03f06c1103e03e883e843b1b2436d84c7081d073e04b82910ae208720e3c1cf038d00f6384803d166d1f4e20886ca89bf0a1455184de8fa32bdc3e047c5838229c456847c18b8a2ae4345445b8c821132207c40f08b608123c5c61b0eb30574363c737133a11a45308759040b2d74102444d8fc63b343c54027804e2d821f2cb5d16820f942d08b4287cb1c2459b803d1666) (q (ReplayFast.packedGroup 6 0x35659d8b390626077c22a8030814f2cdc448837680bf169c59b89cd165d011e241808b1676162c02385dd1681011e0958af50906022c2c58b411676115459d88870a62033400e801f00320bdc36b835f0b9e035419580470472029c02f805a8257007c2418af501162cec17b858b09e608d40958b4100a32cec17b805104cd0aee0db8b550bed0a2e24382e10515059e221843b02ce2cf214ecb3d08760ed2132cb3d059213a20adc46f0c9213f40ad421783ba21ec563407f80fe085a12fc5330902244212accdf165e366c0b1895b11d2042612a810884b33b3437e8ed5096226742e38755032b143438f8acc82ef366c5c585a90575059e59f8b3911a205da0adc2bd03bd022e5a085a701162cc20aac0870db1022e5a0808b167e05545998b3702b62cf45fb8b2f05fa2d7442b86a30d4e0214132408b96ba056c75b81551ac62ccc01e8d9b0016376c3308cdf12420dec58e8b37167a02ac33f8af51d9a022c21e85bd08c62cbc59c85e91cca2dcc324846f0b1613f43f98e7b17ee0bfc77b8751199623a42d587e3089a2ba44ce8ed50b8e097c201898b1b5e0a74434408b82b62cbc66f8155032a09641ce85bb16662bd414e8daf11461924237858b09fa1fcc01e8d631b36002c6ed866112420dec58e8b37167a02ac33f8e7b1d6e2fdc17f8ef705fa3b347a58b5d0ea2332c47485ab052a118c39e899d0b8e0e845c8816701160cba1d0c8e9007a376c2d58daf1d9a176c3aa836d029a3b54201439d95ea0554599819504b20a746d788a30c9211bc2c584fd0fe6358c01e8d9b0016376c3308cdf12420dec58e8b3702b62cf4055867f1cf63adc5fb8b2f05fe3bdc7668e650b7a2d742318751199623a42d5873d0fc6267457485c71daa100c12f432f852620da15ec32f02d6219214ec087020e026c0d08b91065a219212fcf4b05fa1d5212ccb37165e1ab45ae8856832b2cdc597889317ee065434a88730b9906560aa8d63166600f46cd800b1bb6198466f892106f62c7459b815b167a02ac33f8af51d9a3adc32488690b1e11bc2c584fd0fe610445fb8b2f05fe3bdc17e8f4b199616ac14a815d133a171c39b8469040a10dc3658a61165a3cec4c58ed5029a176c043809b04662e4424a81fe82b72fdc59782ff1dee376c0aa8b33007a366c6b1866119be24841bd8b1d00160bf457a8ecd1e96162c1fc829d19960af43d78e7b0cfe056c59c8e650bd21fe43508259082211bc32484fd0fe616ac3f185c50c8226742e38737032a3b3459c85e91b36002c6ed866112420dec58e867f07f239ec73287f90d421714320899d0b8e1cdc6658a471a9a11a447182050e2e10dc37e86cb0e3e2cb20cac03d08de13f40ac8097087615cc32486251b361984490837b163a1fe43f985ab0fc61714320899d082214cc7a5825f08d2353479d8205094e127421b861f09a608cc36581951b5e176c5968d75057e08f212ccbf7165e0bfc0ad82bd0f5e0a746658bf7165e0bfc77b8af51d9a2ce42f481551ac62ccc01e8d9b0016376c3308cdf12420dec58e867f07f239ec73287f90d423ce430d8b3f05fa3d2c12c8b3f166e2cbc59c876505fa26b446b8b5d10ae1a8c05b42599d7216f421f86410fc62674530873f08d2081421b86cb0e5a21f43ba423d8dfa1c7a0adcb2f057a0e345fb82ff16ba215c0aa8b33012e0a743d7843b141a332c77b8cdf1ac6376c59b825902ce0a4c41b823d15ea0af45fb8b2f05fe1ebc6ed8155166600f46cd8d630cc2337c490837b163a0fe4005867f1d9a025c14e8d4d162a0c5c59b8ef7199610ec1c68a0d16ba215c12c8b91010e36bc3e587130d3e1a8c353850302ce0a4c41b83d50eae282c2ad8b57112614cc17e8f4b0b163ce41ce861b09a60e8456e80b7132e235c5c9866508e21e4c413860f02b60faa11ec5730c9208f212cc6a70d46166c2cf8b5d1a9a00f46cd800b0cc224841bd8b1d0cfe2bd41c6843b012e0fe429982fd1d9a3d2c1b68b3f1e721d5c1ce83af04b23ae455883a0875f3ce459f8b5d1a9a00f46cd800b0cc224841bd8b1d0cfe0bf457a8ecd1e96162c05a84cb09a60f1410889f50b561b4c34f80850c363ae42a7425996ba021412c43a19a9a2c5421d89211b363ae43f083a1075316ac0b18a430fe50e8679c8b3f07f21984490837b163a3b3414a854f0c8221f4363439d9e722cfc58a803d1b36002c330892106f62c7433f82fd15ea3b347a58bf70262049409784711b5e27343e582470e263ae43f0869f0fe6186c2a742ff966e2c240d742bd965e2cdc3568b5d10ad0a7659b8b2f11262fdc34a88730b99096617e848308de25020aacb41175e0552103c5df0f962b4c6cd86cf0a89069630e8ac90eb105e623a82e70c0a366c12d4155965e055459c8e67113a376c1f28d9b1a9a097412d8b31107a0dec58e87dd17ee13845798aef166e179c57a81790d5a2d744b28867156622441c98ccb053a2d0417e8f4b0d461a9c103846f167e080459e87af1cf6337c3fc85ab0349081e59b8b3111220e4c66583e5053a376c1038cdf0b55081e59b81790d4e1a8c30c81551672399c44e8ddb07ca366c6a6825d04b62cc441e837b163a1f745fb84e115e62bbc2f3843d15ea1ab45ae896510ce2acc14988910726332c3b582591dee2d0417e8ecd1e96162c39081a504022cfc79d84110a1e) (ReplayFast.packedGroup 6 0x3ec406880f121228cc04989730972112404d81db02521a5c0f687730c2a08ac02485330afe26ac1938427016a077c07e84331151004601e825f166a169c59b8aeb01f6203440789091612024c4b984b908921eec59c81ed086207bc5988107171e143c081825f166a169c59b8aeb01f6024c3dd81ed010e004404f816103be16242ea4103925200044e784070f362e02049c0fb03da00f412f8b35010e2cf421d838d012615cc13281a1171e027c120409384be2cd407d81ed012616242ea4093967e2cf41c680970876097c59a85a7166e2bac07d8087035a040c59f81ad167a0e3404b843b04be2cd42d38b3715d603ec406880f121207b42cf8087086215b42b8809b0a6615fc09789ab1722076c156892f142a1e0c09082f9041e08340ef87b7079a0f841df809305121d5c203835d0d71040e1dd83b707e20a240f68b350b3e10c4598809b0a6615fc09789ab17220ab4119814b0f060b942cd84ec81272cf421d8b0903de2cc43b987650c2a040c1158b391272012419f80930a1106b659e838d087628cc12f8b350b4e2cdc57580fb101a203c48481ed0b42167c0f78b3103c6003404f8757080e0d740d685770ada15c4232858b013e2cf404b843b166a169c59b8533025e0ab449781df0a3e015430c862303662ce40e381a707da1b520d6c03d167a025c0f683bb076e1fc41fa83f1066a0a2414882870a52103c09186b905f215fc26640fb8b422bac12f8b350b4e2cdc584859f010e07bc59886630532026c299812f0b122e44597823f10ba28cc44b80a5014218dc1c581b5035a00bc3c08483013a26ac0108b3f0e222cf421d8097071a03ec49782910a3a07140fd83ba84bf2cbc5ae8aeb03de2cc42d38856804b0094733424b93622cca11dc407168508d60f3890084431374079818a80870a0402141ef8b4e2cdc3558b2e82db1b8c4ee4119901a1dda08acb3b0a6218b207dc0f10e0e039a04fc0c30579024e00c80170876045408c844f07e2024c07d816d14b603c42368289013e1ee40f7838303e617b44708b38806700cc5a142018c8211f20fecb39167617a473d8e651d9a1fe4350849707f2092a0f8c9ad0eca235a0dfc5a7168106be4fa80b908b905de56a8b4282c32ce421e81db062a00ec300412b92fe2d0a092c1fd1679025659e84391486291c04a410d88a610b204ac38d0129036e5a1864d0c8607b42c580310ba903663138b3281ab00f46cd8cdf12421f2c47682c2812711140498acf01c902f6476895b02121912056c3bb106e25d446940a799be19ca045c7bf0565020e2e1817680ff2cfc2078117063501e65838aa515f2106203acb4300621a62035c06b168501ce56888f714e21ca2038c37b0cf501ae018845e80d32d0c56e88d70cb5017e5a18805006225cc584840480a301d403989b2803f2d0400f8b3316621dac44888050462014435687ae80a31c244028b09166206bc59740438526010a00fcb2f1126201402f801f16822d7403586ad0f5d007e5ae803d012e014403c853d100a00c4034801f0ae61a9459f819314a61c044e688571661007e03f801f08de2d0200fc03d012e01ec03f807100be10ec402853d00a201e403483a30062120c2c983b7015a1ee400f87af06220a2c242407f807a025c2d2853d024a0e6a03cc5510ab201ea034c031080a195459f84831095017e4028893007a2c24355806b012e049429e82f700be120c2a0839b00fa088413d82ff1661017e17b8805112600f458486ab00d6014404b81250a7a0c2c2d284d11682120423f805116122014185853d007a025c092807b00be01a417f8b3080d70a4c14086ae80d309d40f8816080bf01e403f405185ee00f4092853d00ee13345ae8483012e224c40280310d4a169414982810d5e0cc45a086ad0f5d011e06c836f04dd011610a8b331ac2189c3bf404392ca2cc2018c08b16762a745a0808b16762bd422a82f7008e2ccc29e8031007a0d44029858b04be0a0c43c83e3148a036c05e805f057616bc272807d010613ac4d58043008a086c110810d050e167c5a6404781162cec57a845505ee162c0238b410a62027401885af0bba10ac3d8404796ba01a45fb8b2f083a2cdc028808b1676011c17e806b00d22fdc59782ff166101ae1d28b3d15ba1b4c4bd8201166101a62d38b4080bf0d44018894480a32cfc5a08b5d165e022c59d8af508aa0bdc5fb858b0a620c94237835f00621d142d784d509260fa41c68b3d0b3602442d3842b0b3e106c59b806b16621bac05580eb16660a4c4b240479682169c0458b3b064a162c57a808b1676120c2d785dd05ee011c12f8050808f162c5fb8af501162afc561805f166e011c55d8af3166622445998b371676120c2d7853105ee115401881df014e2cec24185dd0b5e14c417b845507d2221c133841b071a2cf402a8b33166e04c435680d503e608ec2f886530a161af414981bf00d22a5446188d11556148c42c40d5966e1ab4133828300422cbc34a86ff052608ec4a940a7856a08ea02fc08b1676120c2c58af50bba16bc17b805f1666097c028405f9672162c57a808b1676120c2d78531008e2afc17b8bf701aa2afc5fb8a5314a2017c2d380a681ab2cfc11a80d5052e1be459b853f11222844095423581162cec55f8bf7052e029a095c23b112204ac2d3894a82571ab459c80150e81))) (q (q (ReplayFast.packedGroup 6 0xb8a296c27513250b8613a82e0857b09d415e417784ea05da15dc275057514a613a89a2855b09d415643b384ea0eca293c2750c95148e13a8642853309d414c451d84ea17ea286ced5133a171c4c584fa8a171b2c15389328913122424344f79b362cd46d884bb08bd126e59d8e7d09ed10be597842f09361da2284c7170051140e1028f4b0e8513f655b802889f72cb439f85f5040913de59c8e670b7113ce7668b3d1d6e18742c744459cf62cec59c8e650bd21f8c22244318bbe366c3e586411d9a02f43f18431088a0da40a2873b109d13b611785e5042912c602682f10f4e081218fc31f0a261e5c55286be854f12c42f58b3c8453366c2e282290d15029e59a84bb1b62337c52e81d5014e2c5466588731a9d00f66a685df16621514153803d0c0a2ccc4ad862715a50a9e6cd82a689d7366c48e85ab0fc61d6c21644e5965e27343de4297852e3582084cdaf1b360b0c08444e1961e154a11ac0c90f7901160228b308213337c5978a5d0212176a047cb350486023c11a44df802e00b40e340679e762cfc02680670fa60812209cb3500620d3c0bf8412841f1ad443188a881b3036410744d59b5e24fa206cb3511261032269cecd10d205720b7c21f02dd05ce766864102e5132e2318a3f02dd131e04b844701e113164ca89a10c9512d64cb89a50c9506567668b3b0e2e1bf476a819482e32cbc3b581d902e2178211ece7b0fc63b3411e8b3a840f189c6d88ddb040e256a235cecd1cf60a5422d846308d5129e5978b41007a2d743848b371666225c2d0843916610b5e4ce82d7092506ce0d98b2e888b171422244979cf61c6457b84448653197c1948b3489273cec59f8f4b0822119a226c4bf0899121e75c8b3d07f205ba242cd4d0a89066659a8db10331117e3e581be84a700f41298b32854f353459885df0a8a117a132c0431665088e59e839704c905560f3815480f7025c127807b044622e4153447d87ca02b2015c02d00560392162c91f165d06fe4ad81bf1bb50556162855c80a704bc59d858900a60552197c007167d0a7e5988d4d04ba19f459986271ac215142e18526838f2cec18981c6847b2adc11e829e86230c44197864a88eb03dc36880e488e30934581446d9cf639940fe845b08d7186c23444678e6e119a234c73708a5119e3a1820488bf1f2c389445d8b8a01cc3f18eb9015639ea229c7530409113e1f28b3d012e2ce451d870e889b1b2c10240ad815a0eda209c9931472104a102c20504ea11a210cc5cb04322d0a06ec03101b90ec601e853684ab02a412a4167887a059a10bc909042d019601e806480f3225403c41af876206bc5a14119966e04645a1403383ca00ca224c5810b19111636e864081131c2404444398e1216b45a144378e1224b2219c7090c5e2d0a218c7d10e3110b6308814c84a71c24129417982f21cd2213c43d012e14b2041cd9b010510661bd866711f101166a68044840b1064102441b966600f46cd8660883309d421b423384662d0a03cc079168507c60f88b42803f007c5a1410b82162d0a0dac1b516850c361868b42806300c45a1441789c22d0a17fc2ff1685104e2b78b42881f17cc5a140dd81ba2d0a0d3c1a7168510362df8b4285530aa45a144078ac22d0a044c0891685026604c8b4281a7034c5a142e585ca2d0a08fc11f1685100e32c8b4288031eec5a1413b82762d0a139c273168503d607a8b4287e31d1c5a1421384262d0a1f6c4fb16850fae4d68b42826f04dc5a143e9952e2d0a1e6c7a316850ec653f8b42875f27d45a143a18e062d0a1cfc73316850e763b68b42870b243c5a1438391ae2d0a1bbc85716850dbe4528b4286bb22cc5a143598c0e2d0a1a8c4c516850cfe1d88b42866310045a1432f95da2d0a195c98316850c6e4c38b42862b29445a1431195ae2d0a187c97b16850c2e4c28b4285fb2bc45a142e3901e2d0a170c97916850af64b98b428577294c5a142ad960a2d0a14cc80d1685018603082e283eb1bec0fa8597051e096c14bc03d1b350a2e2a6879484f715cc168838f14a9032635680c9166d09d62d08b4084df2cd4449866f0d81097e3228b151996160c6b14233855227320a8cb33165e225c0a8422b967a025c59b8b0912761314056c07b01590876597889714e5083e41e8d611bb615140b141c786060d620dacb37100a224415a41b3939a287c0ee41ad8262092a085cb3f15320e7a081c30f0fbd03ee75b8e7b053e2cb410e40938dca098a008cb2f04be2cd42d38b3715d603ec406880f121207b4584859f010e10c40f78b311466024c4b987bb09722ce422480110b36041c1be850f035a101c2c480010f6e06840b0809f0c46147402a829b0f55004612f8b35010e026c5c8801103c6040c0ed810b13d500465988aeb04be2cd42d38b371612168407d880d101e2424049897301362cfc0088577010e101c3ab88c901b6193435c866505f21d74299812f074e027c0ed41ad8b4e2cdc0f187730c2a08ac3d4892880232bac049897304be2cd42d38b3701f6203440789090b422c245988011167e2b740d981e3013e101c3ab88c901b6193435c866505f214cc0d641b395d6097c59a803d0b4e2cdc07d880d101e242404989730022026c59f81ed010e076c48a8103080e1d5c3ae8384835b04bc1d3410384be2cd40438b3103de2bac2d38b371612) (ReplayFast.packedGroup 6 0x25c26380e504fa0d42020c05f168214c428e834f166a00445988b39011e07b4599876b076624ec02080490626111c04b8557112e1aac0078b3f019a007400282cb06c60bb445a88170aaa1524130851b0a2a05d440186791172093408640cd869e077c1f78b34811f010402482e3053224241d9801116662cc43b58217063612e40078b3f062a1e743558a33112e18642d9834f166a060c10e8151100606a455286bb145205dc17a84490755017e59c801116662cc43b583b3112e1aac1a78b3505320b8c0f6800f167e2cec4848a330c3216cc02f80490082085c18d83150f3a12e40ec8183043a065c052824b100606a455281310d7628a40bb82f508921e1c1c6877c80bf00445998b311682017c2d3835080bf00445998b3b0c3228cc171829912122ce4223809716621dac1d9893b112e1aac5a080e701ca060c10e80f7000a0b2c125833b026202741c080cd0bb100ce59d853105ee1522007c01116662cc43b581ef0766003c59a81b50b4e2d02013c0f70315003e02f8f3b03de129c6cd80111ac219846a6825d16662cc431384a106f61dac11583b31682003c75b808f1cce227401386030e12376c06c81b501c62c742c8821f0c8e05bc15382dd092605b4594800703d239ec1b44027811e2ce41d98b4104562cbc18c8033094e00445998b310ed6143c733800f08de017c0f78007087a009c3e182450a6a168a013ce7b1d9a3adc79d8d9b1ac219846a6825d16662cc431384a106f6376c06c80e3163a01c410f864708b6132c76a82dd004e124a071cb310ed6038a047c22b03de0ecc59780f5011e2cea071c1b505fd023e0038b40801f2cbc21d84a7012e07bc0088b3316621dac1d98b41112e24ec0f2800f14da023c1f480d1106d003e02f822b1682003c1668b3b08022ce2025cb8f0ed6228c06585430a32012c3e4821b0f320cf2047c5a71681017e11581ef07660b4c59d805f01ea2cba02fc22b00be2cd45a0808f00662cba047c22b057a0ecc1698b3b03de2ce421e8b410a1e017c59a801116662cc43b584a703d21624207808f06322ce2047c59b01a2021c2dd8b2f02e2225c08c8a3312760fa430c89090a3e038c024803b0082167c55781db0abe14f4096808e86d3376c59a8589097636c40088b330ed6189c6cd8d6107662adc1b488a3028a14642828b2f19be332c270440f967210f45a0850f08de00445998b310ed6091418c87c2848b2d042ce8b3b00222ccc59a81e90a6a14bc12284ff06f9091659a85890fea091217fcb310c4e366c6ed848503a90b4e5a0822b00be001c59a41ef83de2d02164c7c10e310a7676685910b1e2d7c57b843e84eb101416b422b965e2cf42b98097053a0ecc0088b3316822cc43b5893b0d5610cc59e843b112e15cc04b82c904be0e3411580111666225c3558b4116621dac0f682308457169c13a822b1685097e3dc8b2503da28ea095ca310256004459986a907662924481840e83cb07b40f28662828f35345b084fb14c20bec39f86e1040a1b2c396887d028e2b2412f881281ff1f8c6ed8d9b15d2191c2d6837914ba2c5407f86451ac60d4466540b3967a0b3c26e88c701661342029c589071a0b4a008c2ff166a2d040088052895f027c49442ff96620d3c5a08b2f0b4e0bfa238c2370e3e12c21c3c5b91cf90b1e73d8ddb1b36053457485ad14ba0da40a28b15161e358c32288970b7e332a0e5c019002e2cbc09a87730c2a0dbc1dc80f710ed03e614381cb01f211c203fcb3f095e01fc163855c859b007400c8b3f059a0e1a07dc91701f511ee088847b0bad170e37886b70f8a0a9a2dfcb3710e61dac19844898b8a12222dcc1a71ccd0cde19b80288b5b366c3b0842c882709d4209440d84ea1032262c275098912d613a84b4862309d4188423384ea08ca2d4c2750ea901e613a807883e309d40f8401f84ea007a06dc27501b501ae13a806a80bf09d402f41af84ea06ba085c2750215046613a8118836b09d40da406984ea01a2186c275061900c613a8030882f09d420b425984ea0962248c2750921069613a81a4840709d410142ff84ea0bfa2d0c2750f5a2d0a0f0c27503c1164e13a8722887f09d421f440f84ea103a06ec27501b90bd613a82f4834f09d40d3458d84ea1942202c2750809159613a85648b0309d43bd42a984ea0aa21dec275077a2d0a2b7c275155a2d0a006c2750019101e13a8406811309d4044437384ea0dca2b3c2750fb5158613a86f6813309d404c40d384ea034a172c27505c9047e13a811e880709d4201440184ea1002019c275006504ee13a813a84e709d4139455984ea2c7a123c275048d086613a821881eb09d407a407584ea01d21f8c27507e1129613a84a48aa309d4543446584ea1192042c275010a2d0a21cc2750871084e13a821287db09d41f640b784ea02da2a7c275124d0fae13a83ea826f09d409b43e984ea0fa21e6c27507990ebe13a83ae874309d41d0454184ea28f21cfc275073d0e7613a839c870b09d41c2443384ea10ca1c1c27507050dde13a837686df09d41b7435d84ea0d7229ec2750e550d6613a83588a6f09d42c9435184ea0d421c9c27507262d0a19fc275067d08ee13a823a866309d4198432b84ea0caa18dc27506350c5613a8314825709d4095430f84ea0c3a185c27506150bf613a82fc869f09d41a742e384ea)) (q (ReplayFast.packedGroup 6 0x2cdc59a80011dee376c6d78b5d04a6366c12d807b0e922c7404c8071019a2cdc59a8b4116ba0ddc3538b3d0d46023c2998b3f0c92014c018834f12c601ec1298d9b1bb61bec12d809900e2011c3a48b1d1b5e1f2c20886ad0906167c2cd8f3b0086028c046808a819b358c01e829509960b5c15381090299028e21e836d0442068c1cd408f966e00040298ccb167e2cd40188b3d069e2d741bb807b04a6366c6ed86fb04b6026403880470e922c746d787cb08223d2c79d88931dee2ccc6b08627082e1dac30c8965001216cc433808f1d9a09542484099808e36bc59a8b5d04a6366c59b805319962cfc0188b3d16820d3c1bb807b0f962ebc4498ddb015611541c48b331ac20c8431384170ed62594004831f0b66219c0478ecd04aa376c37d8d9b04b601ec3a48b1d0cce3adc2c8858f1bb6332c37d8d9b04b62cdc000807b0e922c7475b8ef705ae057456886b70211023e59a80310cea14b41198a390b0a12f2023cddb0df62cd45ae82531b36096c59b8001167a2d0403d8749163a36bc3e5859f0b362ebc75b8ef7167639f420c80ab08aa14c417b835f008e256c0e084cb05ae0a9c2168a5d091d02362538d9b167217a46d786fb02f2376c73282a11cf61c6c59b8f3b167e000477b82a919be01440b48b1d0f963d2c208820281172ce459e8383166e000477b8b35069e376c01881dd111e3d2c1018a3902fe237c31e805f0a8e0c0203dcd4d0bbd017e59a834f006228e40bf867511be0372029cb37166a2d04449834f0d2a21cc2e640519182096c1bd8920809f0b5c6a68430802b2cdc0008b2f064a0e943568b5d06ed004614982810bfd003e1d08b308003004459980010ed62cc2000cb4107662cbc0088b330002169c2f0400d931612c2000c001165d0016100813f02e500060028b3b001e2cfc000801116660b8c14c84e31662022c4628315153202643b583b312761aac1a78b3503da2d04298800d02160e7c502832511721144019811506e21462006c1ed001e2cfc000801116660b8c14c84e31662022c46283150a3a1dac1d9893b069e2cd459e807b000a2cec5a08531001a04ac17182990002138c0078b3f00222ccc598808b062a1aa42d88a311682001459d83250d560c6c1d98b3d08760e1417c88c501321dac49d834f166a07b400a8b33112e015459f8b3115322ccc3b5863902ea271c40182190d8a047417281810d9900561aa80e908b210a4211847d0ae221bc1b388b8801b2d0459d832505d6014c22a811503bd0016000800f167e004459982e30532138c598808b070a0be446283150636147404c876b076624ec355834f166a07b407a8b5101a6069c59e8443071a01ec0f485890fd60f9c214803680032d0459c8319069e2cd4000824f04a2013c008800f05c60a64598800d167a24241d98b330ed600541c88041026235841a784a90a3a366c3308597166a12ec6d88d4d04ba19f43e58b8b05be399c3ee8eb709ee087c2658f3905fe174c2e182dd0c8e376c1de8ccb010e2ce421e8619000209441278b3f0b12225c3138cdf0cda213400287f3057e05b425f8502809f2cec18182f70a6211541af40058cda2ce40088b3316820014401826b015e02c405a833b007626aa00ac5a7168100061d9800f001a2cf45a0801116662cc414c82e3009e04c400089090082169c22040018a3a0d3c59a84bb0022366c33085971b622cc46a6825d0cfa1f2c5c5800d1d6e126c0008db104ba19f43e581be800320ec1538f4b001a2cf40088d61069e12a428e8d9b0cc2165c59a84bb1b622cc46a6825d0cfa1f2c5c582df1cce1f7475b849b0996003c79c82dd009e2cec5a08531024e2ccc3b5813103ae0ecc59c8319167e225c35581ed00023b34518808f060e107c4578737040a1b2c530816d165209e40714001801a2cf4008834f095214746cd86610b2e2cd425d8db11662353412e867d0f962e2c16f8e670fba3adc24d84cb001e3ce416e804f025a2cec5a08531024e39f4599876b0262075c59c8b3f1daa00040068b3d002235841a784a90a3a366c3308597166a12ec6d88b311a9a097433e87cb17160b7c73387dd1d6e126c265800f1e720b743558b330ed60ecc5a08613116e1f2448b8b6109620bec3708b290b4e038a000c23b0002021c0ed8cdf002a18740a38ac903c2376a020cb33112e1dac14283950f121e342d082b2802b2cec00a8040809f0d3c59a8589168200440f68b330486028c0f48b3b009e120c443404f96762d0429882f703da0d3c0078b3f166a003459e85890f0e14a459c8b310db213340f1823b119219942788a2f0083013c0e3400d8afe0d3c28e801116662cc43b583b3127607b40208051166a093c124805f1672025c2a681cf088e155c5a08243014a028c0f48b3b019a2ce45a0830900222ccc44b86ab0002076c006803b01ca0234080810f06c9039631d80550f722b12066c23b03c61b62047c0111666225c3558b4114620f7c190879e80bf14741a78b3100222cd4020824f16661dac1d9893b03da014402f851d069e2cd40088b311672010404b8b330ed60ecc49d854d05320b8c052808f009200ec05181db000208ec15989f70b0d017e2c482428083017c5a08b390626111c020834300222ccc598876b076624ec04780f70a621aac066805f069e0fbc59a40cd843a137c0ef408f888e) (ReplayFast.packedGroup 6 0x2d742934013802a004459e8b41000e2cfc03b80130a5a14c418a848301562ccc0898b37165e225c20180c916e6030c294832508aa162419080e3110a16bc44385dd07721ee40988323051202ec0ef80f703ee024405088310d2611dc15c81a908ea01f451c803304ce0ccc02d806105b101f6599889701920ee43d2863907da263c3388187051a118438e40778192001c59f8011167a14a45a0832502262cdc59780ab1666225c03b852d08ca115419089c9138a18e203bcb410027005422a80c30a62027417b858901c616bc3d885dc802300440618076802300545a08011002604b42c486d8802300040088b410f721eba03bc0010f5e2d02008c00116821ebc00a8b4108fe0c941cb82c10c620a241798913019202ac0898011166e2cbc5998897000e2cc43b58089012e09cc03b85a509e22e6a03bc01507de077a008c01502562d042988483028e04ac2128b4105e601f400a8b41000e2cfc055812b02262cdc5998011064a120c21582c105e62cbc18a82bb139a2d743bc823b0a62042c2c5807707de077a0a3c8850f7104fe1a88b3080fb0054000852b0b121c52008c015015604ac0898b41000e2cfc24182f312260c9421582c116ba2cdc5978315057627345998897046210dc00881ed0a3226cc03e83ef03bd04ae00087af1681044e2d38b40800f00540038b408223142c102410f933a2c6c233410d8b02332a055c10d002a18ac0558b40821b2cdc2d38b408157000459880ab013a1ebc59e410b880a0c2c0c44109966e0ddc353837281f3005458d80f911b1040620e855881eb0b8c43040e985320b8c21683870c8d03960ea82970651038e00a88850505037630b823b0ac903564f38014809f2cbc19f8615009d03366cd80cd031e058a066cd9b075102f677b80019682000446e40b9802a14f419740a9933a0032047c015010e112a00acb410b4e0052046c69b0d1e29c43f1405f890614cc30f405380de1c7a028c11311b1013e4e082a2802b2cc400a8b2e808f399c2e9403f88f62cfa00acb5d0029007e7a5829c802b011c59b8b35168200041bb86ad002a0c941d24015966a00c459b834f008e0ddc35386a304a600f402980151b5e332c37d81791bb639941508b391b36096c04b86ad000210ec5a08ef7167639ec2f4871b003e0f344a98b331ac614fc054874907f20e343978b1d01aa1fe422e87e30d3600fc00a8b39008e2cd404b8b3706ee1a8c1a7801f12a61e6c21d8b3b071a130c3b8888f0d4e00c4262830d0ffa013c4a6805e807f3ae41dd8ae907960a9c11b871f0b8e019c25884a31e71007e59d8b3500622cdc1a7804706ee1a9c3518253007a014c01f80151672025c356843b16820a4c00f80eb106e282c29b84b5098a0c34241840b167e013c288878f04d20d2c2e480f703ee16dc209403d8ae61a9429e8b3e803f011c1c6809708760eec59b8b3506ee1ab40238253012e000421d8053052603ac0368eb9106e39ec6d78ccb0df605e46ed8e6505422ce459d85e90e3600fc6cd8b411dee28341db80b919be077c0288269163a3ce46a685bd09aa02f424387e30c36023200ac0151bb6014c37d8b3504a6366c12d8b371682011c0478749163a36bc3e58667012e0ddc35186a70d5a10ec1a7803105262e5c2ad88cd106e033418684050a7a0e8c352806b076e0eec0d7833900da056473381df12b61f7400f8098802b376c0298ccb0df62cd41298d9b04b62cdc5a08047011e1d2458e866706ee000435186a71dee0d3c0188daf079a254c5998d630a7e1dc401e836d0b222cfc79c830d06e63ae476683f9002a163c14a81090c36034e320814d08e1033659f85c10ae611bc2878111069601b421340999cf62cec04b800108763bdc1a78031061a101429e8eb907461a9414a8a0d09820edc1dd84871e720ce4374861b1cce1f8c046cae9054e267425883cb0e3d00fe6ed8daf1b8e129c6cd808f0f96256c7a58047166a2cdc1a7840d07f23b346d7805319961bec0bc8ddb168200542538d9b0002337c0288b1d05be067c01f8eb90b1e3bdc04689051e72186c59f8e7b1b8e0a540ae899d0962298438f82f1085a081452e86cb10fa3534322408f8bbe3532046cddb1b5e2cd459b834f1682011c2068015094e366c449800119be014458e8e7b1cca1fe459d8b390bd20fe4766805319961bec0bc82df033e00fc75c858f00621b0c77b8f4b011a1d345998d6301aa1f8c21f408d9e96011c59a8b37069e10341fc8ecd168200546ed8daf094e366c449800108760e3466f8051163a00fc75c85bd02ba2cec59c87650df605e416f819f0b1e025c01886c302621b04334826f1b8e3bdc44781dd16ba0ddc13a86ad0dde1bb40c681930e5e1acc34286a502d2151c1dd87cb030a0f1c1e2895b1eb6132479c846c807f2cdc59a8b41008e0d3c2068015167600fc59c87650062224c361813104de013c29480690a7a0e8439883eb1666202c2378682809f376c6d78b35166e2d040238015094e366c0008cdf00a22c7473d8e650ff2014c66586fb02f20b7c0cf81fd1dee013a01fc047166e2cd45a0834f012e00c444986c300a60c645ae896306ee120c0bd86ad01162cfc28782d107aa0d1c01f890c81171a9c3518068808f2cf40238b37166a01ec5ae837680f70d3c01886a70d462d7418640479d6e2cf40298ccb0df6)))) (q (q (ReplayFast.packedGroup 6 0x54253802b017a009400880390b4e2d7421e838d165e225c59880f500d21d9429e8cdf1182096c1738317007a07d46ed8b1d05be17a47a585890ed60fa466586270c320fe404b80870f2a07cc0f3812d090228ec44781dd1a9a13d419384c3033201ec06483ed00fa006443b87f301fa0ac42bc863b03aa1144052829d093e3ae40f8878480fb005401c8589071a0cd40ef839d016a2e4c135407b802a004401c8b31062e10f41c68b2f00d21d9401e8097010e1dac2d3889707d21e540f3812d064e2d7407a81f3111e120454c85890c322d5c41b85f906b61bd40ef8739128e211c1f3403d802a129c01c85a716ba0e34597889701ea1dac1f48097010e00c41a7804312d606d41e6803d0f2a0d6c28b81f3007e079c2a68853011606e2034c0bd004a129c01c8f4b16621dac21e838d165e169c44b83e919962d7407a8cdf012e376c7338d4d00c21fe40368b3f1e7201f40348007004a00ac01c8e6719be2cc43b58b2f0b4e353403087f91bb6230412d84f500e20fe47668b5d06d6163c0cc8eb900f606d2034c1f9023e20e430d8737040a1b2c530899d086236c4018834f008625ac20e8069007a0dfa03ec02b0072005400380bd004a129c0368f39167e399c66f808716621dac59785a7112e0fa46a680610ff2376c460825b199613d40388f4b062e189c1fc80971d9a2d74039869f00fa02046d8843113390206008802b000e02f430d84b114c211347ac8f5b10fa13c4158854303aa08f2036c015010e11bc28782d100da04140f3876280fb00e40038b5d112e03d43b5834f12d60f3420e80990a2d01ce0158039094e005466584f5033216ac1a7804305162d12036c015094e0c64478827a80c300ac460825b042a0dec58e85a71bb5016e008803914721d941f581b2808f0a1c14888d88083005404089ca80732cdc2d38b40806712ec00a402b9b36129a012c0071cf5004659d800796ba2d042d380ab16662cbc59b8897000e10e459840079662005405e8ddb004a02ac6b088eb1b360dec58e8011165e00cc0648377033212ec66f8db1002e00643f98b3306a2332c2e88a5d0d6e199c2c88b37112e1dac1f680f502322d0419288a3148e001c79c8d4d03360b24244861b007202ac0088b2f00662ccc1a88b37112e100c5b98b41064a025c49c802b08aa12b201ccb3d1d6e2ba422a8531013a0bdc2c482a7022a26742588029057e399c44787cf008100ce0008b4100661ebc59e403381562cbc5998b37112e2cc41a880f508aa02ac599876b00222cbc44b8b41064a001c29882f700660d8401c829907d615f4107403388aa001c59f852916820c940088b2f0a620bdc08a8361007222a421e8b39153207c43b2888f0a7a059a012c0ab051d004e6a680d880230f940898011167a004c1d18025000e2cfc2948b3700620d3c5ae8526804b00cc1c480111d6e0184012804709a62b440898ddb1b3602ac6b0866116822cf402d837b163a2ccc0cc86b705fd011e00a81131bb6366c0558d610cc22d040088b3d00260e8c02d837b163a162417b8531004a00cc0038b3f0a523adc59b8b330036049c2d784cd090628bc232803103322cc417f86650b862344023401380020054030858905ee2d04298802508aa004c6cd8661000e2cfc0088b3d0a523adc0898ddb16de06dc66f8b391cca2484468837b163a01b409385af099a120c5178665166101b600a858907c61ec426984cd043e08e40cc402580da01cc03080331b3600440558d610cc2044c6ed8b33166235342428627051e03643468667163a16440558b3302262cdc597861916621dac44b85b31d9a3adc59e8007167e13cc2c78463027a05042b486b10b2a087c5528a29004901ce05e899d000e3ce430d844d1e962982036c01500c211540098b4102262cdc0038b3f01562ccc58d8ac90122028417b85890b6a2884522840900da0e8c1ac859f0b06166c31980ea80c3005400080bd0066004c0558d9b0cc2004475b8b3d1682044c59b8b2f1666225c6ed80071e722cfc2968f4b00b60dec3338b1d08aa021c0308031137a0d645068b5d0112078c0cc807d166202e4039876b01ea0a9c080899d047629842b7859109960b74226892b0ad22b22030c011167a001c59f8113166e2d045978033147214b40558b330c32004c29484650b1a120c15d8001165e273422a853101562ccc44b8007167e06cc31c81e3137e038c03040b99d6e2cf459b8b2f01562ccc44b8007167e358459882ff01d203d408040898a6226ac071407d8156358459986b705fd01de2948031069e28042b382bb011500ce00980ab00222cf45a08113166e2cbc5998007167e00cc7ac8f5b16362b2427884ef0c1a01dc00a8b41000e2cfc0198b1b01223d647ad84f10026044c59780ab1666115405082f70b121ec451083a308120ff403683590b3e166c46c828701d604fa03bc0010a5a001c59f852908aa01dc1e189d500c101de00a80a104a2024459780ab1666225c05f80f707721a9c35180b908ca27144e4863480c30d645064033817a02ac6b08d9b0016044c6ed866100222cf475b80330b2e2c7416f86871cfa001c5a08f3916663d2c02d81990382132c30d8737040a1b2c530899d054e10b417f405b966e337c2764033966e0d3c0188007167e14a45a08b2f01562ccc019830f16ba258c20e80b88067) (q (ReplayFast.packedGroup 6 0x4405e8025000e00cc0158cdf1182096c173834f0b2e03146ed8b1d0cfe36c414c82e303da09cc06480c31d72358c49081990382121c5988d4d07d2069c6658e67089e0b0c3f18f3914ba0b1c30d85c3133a12c40148ab7117e046a004c02b0022009401c84a7000e00cc05e80091472337c460825b05ce165c0628ddb163a19fc6d880c91d722d045988d4d00aa21d400681c1085e399c24387e30c360b1c39b811080e700e400a84a707d22cf404b843d164a254c28b82930076055418280ac80372d042d3803916622d0400d80030c062d7444b80f502020a640068cdf000e129c01c8011006600ac01280bd16623534313883d1bb6066473387e304ba096c2cb8b1d16be1dac44b83e9199601c46d88b410c3214d4299817d1ac2150c5a283ff05fe14e424486890c360a9c18e80a880372cc45a08073006600ac00380391682143c23780030c06353412e825b16621dac313831916ba225c3e18ddb07d203d441e82071996040403881ed053200347338cdf003601b475b407380062d7403983eb165e169c0064073965e005401c802b004a00cc00380bd0022399c6a6825d04b6165c00186030ed6189c6d88b5d0c32225c51c85a70b12376c41e83e901ea2c740388199199604043fc87e303da337c00d8eb7071a01cc01580150b12353418c843d091e191409787f3016202bc05a84f9068901ce52e8719011a186c03981450a86032c0a185d5035a0c9a039c025156e1a2405e80330056009400a803919be169c6ed85891b620a9c4ce84b114c2262c226887d063a35842cf85d5109a166c0ba887f01f101560158d4d042a06642d38dda803700540158011094e02f401287e31a9a097412d8597163a16246d8821f02de186c00d8011006600ac6a6825d04b6165c58e8db10b860a9c52e8ae90e4a123a00dc99d09622984226883910fa150c15884eb01ca13f2004c01105fa002200bc039090626ac0f184a4801b00e4008889701ea069a001cb5d1d9a169c01e802d167e3ce47a58073000613d400b8039005600cc00a8025000e004405e802d1e7200f459e8eb700e636c416a85a71bb607d458e867f09ea06640e084cb0c36000c66f8b310ed62cbc44b83e919963d2c59f85891d9a2d742cf812f0a66166c6a6800d00720094003802b0066005405e812f005a3ce401e8b3d1d6e01cc6d882d50b4e376c0fa8b1d0cfe13d40cc81c10996186c0018b310ed62cbc44b83e91e961624043843d013a26ac01d875f013e22a40d584d300ae043a006c39b016a084415880650019005e6b080548007001c019803900562cc42d38b2f112e2d7407a80731b620b546ed81f5163a19fc016803d1d6e2cf4001819909e9000e00a8025000e02f40088039167e005c00d8b1b024e225c30c8f4b0a523ce42c48ecd038211ac2658e670c3623441f581f10eca069429e81dd027a1f343328263000609ac4214055805600cc2538025000e004405e8b3d1d6e36c416a8ddb03ea2c7433f81990382132c30d848505fe003602a8af7029a170c41c8ed5133a245c006407380722cc43b5802d167e00f459e85a716ba0d3c1d08247058901a601c8031069e101202ac02b0022009425380bd1d6e2cf46d881990b26070473384cb0bd2186c39e8468805b00b42808039002a129c0128011017a00cc015800700aa04b466f846f0b3e1b6c04385bb005a2cc42d38b2f112e0fa4665803d167a3adc6ed8b911ac2198414780710c4e121434680831a9a03640e084cb0b36162421e8b5d1e960344063839b1156084411088e305262bdc12c83cd075901560158039002a129c0128007002202f466f846f0b3e1b6c04385bb005a2cc42d38b2f112e0fa4665803d167a3adc6ed8b911ac2198414780710c4e121434680831a9a03640e084cb0b361624766843d011e1ee401d88a901e63d2c063839b036204c417782850fe61f24471891715ee05342e1850c805b2cbc0038015094e00e40158033004a004405e803d167a00b429485a71bb61bec12d85bb02ca2cc41b6828f06f62c7418c87b9011e2b1402a80710c4e078c6b0834d0a6a1b6c75b8ecd16ba225c515856907d203d41358513199614f40e48d4d0b1e3d2c0358b4501b2337c6d882ff0382066c2a98258805b2cbc00380390022005401580bd004a169c6ed86fb04b616ec0b28b3106da0a3c1bd8b1d06321ee40478ac500aa01c401d834d0a6a1b6c01e8eb7167a3b3421e8897145615a41f4826b0a2622a40e48d4d0b1e00b406c82d70382134a01ec03900020054598876b087a0e3459785a7112e0fa404b83190b1201f401e8f390b36034423782db15ce167c1e285250dbe04cc143807a807b004401c84a7002a2cc418b8b2f00d21d9401e876b0b4e225c1f48097010e2d74039828b002200e400084a7002a049c12785a7071a2cbc07a87650a7a162418c829304e6254c57381ed071e090c1e483d9073a1b9c27881b117821332039c015002200e400080250056001c05e806916622a641c68cdf1182096c17385a7062e2cbc3b2803d03ea376c58e867f0bd23d2c3b5889707d2332c31383f9012e021c7668b5d00f60a4c139828705221d3c6a68b8500e62d142cf869f16be0ac446c861b03aa1cdc24b845280fb00540008317071a025c0438b3f007e166c068857308de143c16887950b3e2e140de84b680f7) (ReplayFast.packedGroup 6 0x2bdc2e1899d08cd011e5998d610c4e0d4417f8ccb15ee05342e1899d08ce12c443e8336805f025401a8a3500062ccc6b18d4d01f22c5401140218b4e2d02007cb41001e169c6ed400f8002003c5218a471aee35d40048b3d012e10ec5a08b310c4e2ccc0e981cd071a1cbc22b8b85066a141c1dd400f894e00e41a78009167a025c21d8b410042003c2b98b31008e2d7444880430ed6035408b85a7129607aa010c021005e00d2007c03900220d3c0048b3d012e10ec5a08b3f166235340238b5d1122010c3b583a100d2169c00781b51296000c0a78ccb165e282c59c89cd19be2a6446282b10e72239408140479a9a358c66f8b14801f00e40348891069e0cac2b087a1056a2cbc4e6800e806f35342a240358002002459e809708762d041c681c30e5d00be010801100722cf42b98b3f069e00c45978b5d0ac21a94034853d05761a9c027402196ba00e459e80210ae62cfc5978893069e00c435282bb062a27345a085a70cc62cc2010cb3d071a025c21d83bb005e00ac0128007017a00d459e8b4119be230412d83f91d9a008475c8d4d00c2085403881630b1e07040a6861b0c821c7c4ce804d089900d600084a7002a2cf45a080090e5e10ec04b838d07760f1c1e283b51e723cec2d3848b093a12ac59887b300c6135c5994023800e00ac2538025017a2cf466f88c104b60fe47668eb91662353410a837b00e2058c2c7861b08ce020c1524021804600e400080070056009405e8015094e2cf45a080090042337c460825b0e5e0fe4766834f012e10ec75c83c5005e3534030821500e2058c7a5858f038219044ce80351e723cec2b9888908de12ac5ae8a7b04ca035201ac0bd0c362984226402f8002004401c8f5b1eb22cf45a080090e5e0f1c1e283f707e60e345c28457012e10ec20884f1167e21340dd8047006d008e000802b004a02f4003803900222cf45a080090042337c460825b0e5e11441c68b8508ae0fe4766809708763ae445d83bb167e3ce42b88f4b1a9a018410a807102c6163c0e0861b0c82267453084fb089a1c7c7ac8f5b1072236403789d7151613c440d82870af60d6a010c06500222cbc51c802b1a9a2cc47a58cdf042a058c0108293050200e4597834f00ba1dc45ae8952804300940158007002202f400a84a70072353412e825b19be08540388eb9168201840e08487165e19d44498b3100122cf404b843b05d20124029803b006a008c0108b3900de101c54c82a7005e26741a485c7045a089445c86090cee3ce40a98a6115921132032c4a7002a2cf459f8d4d166215cc21d8b41165e337c23780651666358c2d3812f0a6602cc03987f311c6332c5ae858080e700542538117044e031a032c011094e00e459f8b4108de2cbc59e8b310ae60d3c004809708762d7429d83fb00861bcc505883701d603541a5870d023a045c28d8677151e03da031c039069e2d744b2405380720124597889316620d3c0188b4100a601740f987710576169c5ae813b00e501765978b410b4e2d740844053802200e45978b3116721d9402980390002129c00a801116822cc4203802f0b4e358c54c8b2f1126337c6a68009167a025c21d81f30ee204dc15d8731060a19e41f48a0d1996238c5a287d5039206741e583ae80a72d741b9402f802200e41d084e480130024029802e80b300940088007017a2bdc0a685c3133a1424258405380721dac598402f96622ccc00a801100722d04004853f0a66027430f851b005e1dc43b9833f00a62cfc0978b2f0192030c06080c5167a025c21d838d0b1221c404d8a7b0aba1e0c1f083cf023a28741dd83bf075e0834144864f0f6e2a345448a8515160ddc31f8541055a03ba017c039005600545a0809d19be002449080c51bb62cf42c48b310ed62ccc6b1812f0a66353458a802f02c600346ba8a471996033c42f402f8072005401280bd000e00ac061802f002a00e40048b310ed62ccc04d8b40805f15740048b310ed6358c66f8d4d162a3ae40628ddb1182096c4908071167a0fe4766858f1666014c79c861b0b120e341bd8b1d165e032421d81c10c822674258871f00de05343f08b5d084a0ddc0318574801300e400a8b2f0012225c0178b4101362cca017c009007200540038b2f112e2ccc3dc8129168203045c880c30aba224c029829b167a10ec04e853308e6229c30f802f00b203842cd805d056e14843f0859880a7005406180c100a62d02004cb5d0011014e11181a0801b129c06688e50b55002601c8007005600540628cdf1182096c1738b2f1bb62d0475c8b3d164a00341a78b3f0b2e2c7433f80650f72002476683f90b1e014c0cc809b045d014e01280bd000e3ce430d8b411d722cf40e08641133a12c418b805280cb005425380390056009400380bd167a025c139854d19be230412d82e7164a0d3c2cb80c51bb62c7433f800d1e722cfc597843b16823ae40048ecd07f2163c30d807b00061f845988b331ac61fcc1f489211996066447481c100ca034a03dc02b017a001c79c8eb91182096c17385970cfe2cf41fc8ecd0b1e186c5a085bd0c822674258871f00aa01ba006c4a7007209cc59e80970446097a004c039164a01ec01c8b2505320d3c0f680c9018a0cc4139800d094e2cf404b808114763ce47a580088103030c3878f391e960022006cb39001a2cc203dc039094e))) (q (q (ReplayFast.packedGroup 6 0x3b340138e65006e376c598802f051e19841bd8071163a07f43fc82d7001a3adc0098444801b002401c80bd000e00ac01b8ddb005e1984598828f00e2009c00f837b163a07f416b8f4b16661dac0068213006a39945a08ecd1e762cfc2de846b02ba066401c80110012224418f402f968200bc6a68cdf00c100be7a5802b0022005401280bd000e007c59f8b41007a12bc00685e9006e376c0138e651a9a097412d82e705421c6c01a8f3b03fa1fe430d8467133a00fc0038001002a007c59f8b41007a2cbc08387b91a9a167c59880371bb6009c2cd8ecd071a11145c28b5d005e337c2c086491996178c3f983b0807f3adc2de864909a500f600a809b168100de2d38b40806b104459f4027802a2d0459f801f005a2ccc083850f004d00360158007004a02f40048b41003e2cfc59c8e67166200b42d38d630836376c5ae8b2f19be24841bd8071163a353458a800d002a129c59f8b390a1e0c6421e8087012e15cc1688479020a2b0403f8624801b3adc006821f0fc6132c00282d6804f023c0b581fe801b376c02a810d0019007e1a9801e8043129c0158b311a9a097412d867d06f6358401b8082803f2d04012802b017a002400a8007094e00e4008801f1d6e376c01a8d610cc20a3c038802106f62c740e084cb16662d7459f82d708de0a9c068806f029a10f428782cd16620bfc018834f008622441c983411482009c29d4035802a2cfc2cd810708de04bc29980870b3e178c2c480d1013629ec4388271095e0f3c1f080f302b614641364021966200bc0108d4d0bbd00be0158ddb0332353441e4021804200bc01c80090022001c1a780310042167c59f859b0a5a2d743b58079008622440318417046a01d44a5886709062cbc51c86190cea010432489b90b0a14cc55180a304ee2ce2017cd631a9a2cbc5ae801100720024015852d00ea120c0188ddb147219d402085450c52058a010c02b1bb62ccc6b08b31051e189c0b18036803f2cfc010801f168100860158b411bb6337c022801501a211bc011401f965e337c00f8020804700040c88014803f00ac00a80250072376c59f8d4d04ba096c173806104ae16445af8b3103ce041c155803f166639943b5889706a21f8c1f68ccb003d008666f8021004600ac0128001002a337c6ed8b3f1a9a097412d82e700c2095c2c88b5f166239943f1846f005e00540688b3e805f007c665872f06a20f6c53d8b328047005459f82d10a1e12cc06880010632166c59880970876008c21084a7002a00e426c84db0b362cc42b9809708760b6c06b8b5d0b3e1f5c5db80f3050e07b40f280eb02ae225c1b68b32804728342fe8399072e167c07980ed06a20abc5994021805600946ed8d4d04ba096c173806104ae16445af802100721a5403e40219cca1f8c01c86951996032400fc011017a000400a8007006600ac59f846f167217a42e284891a9a2cc42b9809708760b5c153838d0e5e0f2c1ed83dd0d020f0453d86df0e2e0b3c5998d6114ba1fcc3138562801f2e5c1b74009800200ac0038033094e009405e8015001e36c416a8009167a025c21d8b411d720e343978457165e337c460825b0b2e00846ed8b1d0cfe166c01182230ae6130420a84e9024a00d45988d4d00aa39942de83f503fa116c07f899d0e3e171c00f84af038a090428c8123022e052424e8066803f00ac01984a7002202f40128b3d08760e3404b802309822ce42f48b41001e337c02a8573006a00846ed8db105aa230412d8597163a095c1fc8eb91666358417f801e804700cc0038025017a0044015803916ba003c6d882d5167a2d040048cdf1182096c2cb80211bb62c7433f8b2f08760e345ab8eb9167e3ce47a58023167239942de85e90ff2121c30d802f1682337c0078055000200ac0198007017a3ce40078db105aa2cf45a0800919be230412d85970042376c58e867f1d72008c2de84870c363d2c2cd838d170a1cbc22b806f054e26742338051002200cc0128007000200ac05e8015001e2cf45a0800919be230412d85970042376c58e8eb9004616f403782a7133a39943f1812f1e7236c416a867f090e186c3fc8b390bd216247a5859b071a2e14397843f08ce0f7c2da8767047d00be5998d61045e18640cc805900de1f8c153843f133a101c23387a50e5a20e443e80a707e1008e0008f4b1e722d042cd80211bb62cf40048cdf071a2e143978457087600bc2538025002202f4019802b000e3d2c79c8b3f001e36c416a8b4119be230412d85970042376c58e867f165e3ae45988d4d00aa0704243861b008e000400a8b3d0ada2cc42bb8b41062e16242cd8009071a2e143978087001e10ec09785331722008c01e83cb07b60f7c1df84cd047e0a243b380df09ce017c33240238002005459e856d1a9a16247a58f391682166c0108ddb0012337c1c68b850e5e115c0078d63162a012414381fb041223645a687b703a60f7c0114049802a00e459e812f08761f8400480970092129c00a8b3d16820c5c1c68087001e025c01d81db0aba153419381b88093039c54f8007006600040158025002202f400a8d4d167a2d040048cdf1ac62c540978f39001e36c416a88c104b6165c0108ddb163a19fc75c80550382121c30d8b310b123d2c2cd8b5d071a2e143978457012e10ec0788049002a175402b829b03c9012607c81d103aa) (ReplayFast.packedGroup 6 0x2f40ca4039801200e40f88010806f001c0fe401f8072007c035400b8056002a012c0250fc500d605e898a806700ac330402f804a1fe2016c02b06f500a60198a5c804f02f430d4023817a2672010c83900190076012871a803717a40084017869e00e200ac00911a20032009ca590019000e01c80110012001c05e800d006600ac012800f1ac2002c3308cdf045e0dec0008e650e0a2ce42f4871b16662cbc44b861916ba006479c860300ee101c00e8f4b1b62016c66587cb1a9e2e2c24780130ff21f8c2e284890c36000c2d38dda8007297438b8681054e2674258846713161cb443e831c80032cc401c800d001200442d3800f1666000c7a58b2f1472186403b843d112e2d7400c8f3901ea04040f6801b002a00042c4824f024e147c12180c907ae0f7c506400f802200e4004801f001e120c00c8b5d165e008c0f68523002e07c45984017801a007c004801500722d740078483004607b4291830f048e2cbc04389ab013a169c59c843d0076005c0488b310f362e5c4a940178066007c004802b002a003405e80070072169c6ed802119be009c01c80090022005400f800d001e021c4d5809f09062d742c484f9090211fc299812f00420064296855108ca036c00b81ed1192101c0b08b310a32199412183e1074d009e59c89210332003c04389ab0076399c5ae8483004607b4291830f048e027c597809d1e9636c416a81f5163a19fc00c8f3916362cc4235879b1d6e145c4a940238072002400a8001001a007c00780871356027c0f184830b1213e45d7848108fe14cc09780210f0e008c1d182e1070608ec13f8963004e004401c800900462cbc00c81f11661009e59c8161087a00ec28c8bb9156a090c1ec86908047005401c80090022007c010800f09062d742c4812f0f0e021c4d5809f03c614cc00c84650a46005c171802304c60be41d386e71661008e01c8009002a007c0068001001e021c5ae80171192120c23280210b1204bc3c389ab013e13e45d7848108fe14cc00c8b3902c22cc421e85190cca090c1d383d107b22ee2010c0390012003c2418031069e258a007c00d007200245ae800f010a01a2007c0330056001c00080150012004401c8b5d165e009c59c8319087a399c2d38ddb003236c40fa82d5163a19fc0078b31025e14cc6a680870b12337c02a8f4b14f6026c43880b51722052c01183d300520f6c11f843517720a6c06481f303ce008409080f50f0e090c08e81df041600d2011c025001a00ac0088009000e02f400c8f391d6e0704265861b1d9a000c235845b1ac63d6c3968839133a2c5427881d50a8603ea007cb31002a35340978015001a002401c802716722d7404b85a7165e10f4016829b01ea0c5c01181ed03ce157412387b900761e6c0074023894e001c019802b004a02f400a802d004e2ce473385a71bb607d458e87f919be08540cc8db105aa19fc14d802306d61f8c0018d63162a08a422d899d0b121e1c253800d002202f4004802500323ce430d8b5d004e399c59c85a71bb63d2c43884671eb620e41ab84f10a8600ba011c0150012004401c8b5d165e169c07a80271672021c04b8319087a006401180290b1229ec04d80c301921ee429982ef172215743c181f302961edc08e8519006b072c1ae402d802a009c59c8589047e00a4001838a805300541f08a7a804f2cc401c8015165e00a4016858b00622d74013829b112e1ffa016c00d0072007c0088009165e1d9400c81f108ca0c5411d8b5d0a4d00a60978014804f00e400680090022005400c83eb0b4e07c43b280f50a7a024c0ee4021802a079c3c8401d802200240068039080e037200cc46f002a00843b78011007200545988021003a0064599876b0b12152c177894f099e14d4098860b165d008659880370052009c5998021165e0044006800900722d7444b8765047615642d380f48043004401c8027005200dc7a58b330c4e2d74010802d165e1d9411d8035007b0034004803100d20c3c186403780220024006802b006600a4013866116662d7409c813505c2101c05b802d1e9636c42cb86fb166219f43e58b8b006b00ac0128011017a001c25385e91ac2002c33085971cca1c1438d81fd0ff22ccc5ae829f0fc6171422d899d0b8e16a40ca85a705fd00a6003802b0012007c05e8025094e003400a80110072009c6b0866116662d742cd8b391cce2cc421e80030632169c287828f0a5a180c2a78ddb06f601c40cc8f4b1b622c743f1806d1d6e167c0b7837d006a091c464858d03da26f424282ff14ae16b42e18609133a0a1c2e384fb00522adc1ba83790ad6012a01ac00700560054004800d003e129c05e8025002200e42cd8b39063210f40138b330006167c1be85a71bb635843308b31051e0dec58e8e670c062d74296854f033201c40368eb702de16ec3f18db11e96162436d80350072005404381ed0476078c0ed812d02ca090c28083e1099100d629183110a4e0aec5338a6914c60bf44de848505fe1a4c2d685c3133a171c27d8029156e3a44749895512ae28a40af869c804f005404d8026805f2adc12c4027802a2d742c48015125212bc28c81070f722cc40068015094e2cbc0438107065a169c0ad812f0a6611bc048848d0736125424c890b04361ecc310401f801a14a40044013805600cc22f400d804a02f4003802b003e)) (q (ReplayFast.packedGroup 2 0xc000800f001600cc66f822f005a39943828b390036007458e8037004e00bc766801516ba171400280230962119c0038f591eb6008401484f10022245c0044011806a3b545748eb7005636c40188017003e00f400884c50011004600985ef08160042015c02b0ba10036034800c807700ac0cc4007800e) (ReplayFast.packedGroup 1 0x168200042d38dda80030004732800300022ce40078cdf045e2cbc5ae80190076003401c8b30800700947a580191e72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000000000000000000000000008000080088000000020100060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000000000000000000000000008000080088000000020100060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000000000000000000000000008000080088000000020100060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 44, 53, 87, 91, 103, 123, 230, 234] 0x44000000000000000000000000008000080088000000020100060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
