import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6354698c3)) (.fork (leaf 0xd219c32829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb5d64234)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd5da4246)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1b43284d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2b45582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xc658523e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0x101177) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3945a8a5)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xe2dbe24e)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 10 6 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239464869)) (.fork (leaf 0x15224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11d88a)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21d439855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x20238440861)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x143856))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdcdb224a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2944682d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcdd94242)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69853)) (.fork (leaf 0xf21a432829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x20220430841) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb9d6c236)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde19c27847)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1161ef)) (.fork (leaf 0x1aa2644a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd95ab248)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44680d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da39471865)) (.fork (leaf 0x1021e42c839) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f63cc5d8b3)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe65c5250)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21b43584d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5b036)) (.fork (leaf 0x1d22a452889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17a2b44e88d)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x110197) (leaf 0x146685508))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdfdb824c)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021c436831) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2c4578a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd1d9c244)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de39c63867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x139842))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1c22844e821) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xecdd2254)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043f879) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb7d68236)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc5382f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x124898)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x19a2b44888d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xc7d8830e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43a869) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1de3ac578ab)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe45c124e)) (leaf 0x1ba3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x4e01c)) (.fork (leaf 0x1722a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x202384688a1)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c440871)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e634c59873)) (.fork (leaf 0x10e195) (leaf 0x145683286))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12689c)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x108a0f) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x11318f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x122814)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce38c638a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738e3)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822844e891) (leaf 0x148860))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xeadce252)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xbcd722e2)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4748d1)) (.fork (leaf 0x16a25449815) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdbdb024a)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x11218d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xcbd9031e)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239462865)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1da3ac668cb)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe75c738c)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xda1ac3282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x73066)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc4581300)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ba3544e895)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722644a889) (leaf 0x148689510))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe0dba24c)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2fc588af) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1a224446889) (leaf 0x141852))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x123896)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x102a03) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1101a1) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d53a8)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21c434867) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb6d66234)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16625c49883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd65a5348)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62b4558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2744888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xc758723e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d639c71863)) (.fork (leaf 0x1021e43b869) (leaf 0x13683c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1622bc568ab)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62744d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea19431825) (leaf 0xe35bf24e)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7)) (.fork (leaf 0x15229c52889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3b47586b)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbfd782ee)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d439855) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xea1cc32863)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdd5b324a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x131832))) (.fork (.fork (leaf 0x107147) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xced96242)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c53867)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844e899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xe9dcc252)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a432849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x2023fc7d8df)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a473869)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbbd702de)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xba16c2684b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4778b1)) (.fork (leaf 0x1aa2744a893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12581a)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc5588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x10e18d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xcad8e240)) (leaf 0x37c3f8600bf1742d84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1ea3946a8c5)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe6dc6250)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 7 5 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b435865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x6704e)) (.fork (leaf 0x1d22c454889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19623c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da3345688d)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22644b889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe05b924c)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee1d439853) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd2d9e33a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb2d5e2ba)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xeddd4254)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21c434865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x110a1f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2022043c861) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xb8d6a236)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xda19426845)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd85a9248)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3384f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc558a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d632c5586b)) (.fork (leaf 0x15a2744680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x120810)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e434859) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1288a0)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5702e)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63b47586b)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e80c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023f44087d)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdf5b724c)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c437869) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda19416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd0d9a244)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb0d5a2b2)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023e4748b9)) (.fork (leaf 0x14227448821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12a824)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 9 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61b43582b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbdd742e6)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134838))) (.fork (.fork (leaf 0xba14426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2744c895) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdc5b124a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xda1341680d)) (.fork (leaf 0x17a2b45588d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15e2444788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x121892)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da39462865)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1b235c6a8d3)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xda1ac2682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11f80e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x17a2d4568a5)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12789e)) (leaf 0x10d1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61d439853) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2c45788f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1131ed)) (.fork (leaf 0x1a228448889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd4da2246)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021f42e83d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16629451883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12b826)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635469893)) (.fork (leaf 0x1d21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3785f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb6565234)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc31853) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc5588f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23bc758af)) (.fork (leaf 0x13625449883) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd5da4346)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b43282d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63ac7186b)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x102159) (leaf 0xc6d8623e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d639c718a3)) (.fork (leaf 0x106a0b) (leaf 0x115623444))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1de39c578a7)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xe2dbe37a)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x85)) (.fork (leaf 0x1101a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239454869)) (.fork (leaf 0x19224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbf57723a)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x116a2b)) (.fork (leaf 0xfa1d439865) (leaf 0x110619268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd219c32863)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2744a815) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdcdb2362)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63746d85b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x140850))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xce595242)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe95cb252)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21e434865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x16a2b452825) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xba56d236)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3546689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xa213c2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4778e9)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd9dac248)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc35867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec578ab) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xca58d240)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3a472865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ba354668c5)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe65c5388)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 7 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c63897)) (.fork (leaf 0xe21b43582d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x6604c)) (.fork (leaf 0x1722c454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x15623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc357f23c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc33837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ba3344e88d)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422644b889) (leaf 0x144858))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdfdb836e)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x107607262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc5388f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd259d338)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c53867)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb255d2b8)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x149862))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xed5d3254)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a433829) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x10ea1b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043e879) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb8569236)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61cc31853) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba15426845)) (.fork (leaf 0x1de2fc5788f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd7da8248)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3584f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12620c09803)) (.fork (leaf 0x1d62b45588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xc8589310)) (leaf 0x3783f0600bd1742b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f63ac5d8ab)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x128820)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 6 7 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5602c)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63b4758cb)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d432855) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023e440879)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdedb624c)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c43786d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x11518f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x122894)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce38c63867)) (.fork (leaf 0xf61cc3583b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63cc758e3)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844e891) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xeb5cf252)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d61b435863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xba16c2a853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2744c895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdbdb035e)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x11518d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x121812)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63ac6d8cb)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe7dc8250)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1b43584d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x79072)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc4d82302)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3545a895)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722844c889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe0dba372)) (leaf 0x394368670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1cc29833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2c45782f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd45a1246)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43d875) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb4561234)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14e29451883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xeedd63aa)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 7 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21e434867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643484))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11b806)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac738af)) (.fork (leaf 0x1a626c49883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x124818)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d638c5586b)) (.fork (leaf 0x19a2744888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xc758730c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43b859) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1da3ac568ab)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d88b) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe3dc037e)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x87)) (.fork (leaf 0x1622a453889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc05792f0)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2023846c8d1)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xee1cc33863)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63cc59873)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12681c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be36c6585b)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11018f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcf597242)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee39c71867)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1de3ac738e3)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x112a23)) (.fork (leaf 0x1422744c821) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d21a432829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10613d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1111a5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c64869)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbc5712e0)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdb5af24a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac3382f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x19222424809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10f18d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xcb58f240)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d2394628a5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1378be))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee39c6b8c7)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe6dc638a)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xda1ac3284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x6a054)) (.fork (leaf 0x1d22e454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63bc758cb)) (.fork (leaf 0x19626c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc3d802fe)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17a2d44e895)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644a889) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe05b9370)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x132834))) (.fork (.fork (leaf 0xd216424809) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2c45788f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da394668ad)) (.fork (leaf 0x16224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x123816)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb355f2bc)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x10e1a1) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xee5d5254)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 0 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a432849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a473869)) (.fork (leaf 0x20220438841) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb956b236)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746689d)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1942a845)) (.fork (leaf 0x1de2fc5782f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x16a2644a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd8daa248)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3382f) (leaf 0x130830))) (.fork (.fork (leaf 0xca13424845) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x120890)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e434839) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xe5dc4250)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 2 5 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21b435865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5a034)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e88c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc4087f)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x10d197) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdf5b736c)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021c437851) (leaf 0x106605262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd159b244)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb155b2b4)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e821) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12a8a4)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61bc35863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11d80a)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xf61cc2d853)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63d479873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xdc5b1360)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be3746d89b)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2b45288d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcd593242)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14785e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x129822)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21b43284d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11f88e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da394568a5)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe25bd24e)) (leaf 0x10f1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1161ed)) (.fork (leaf 0x1a22c448889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd55a3246)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a844))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb5563234)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc758db)) (.fork (leaf 0x16629c51883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12b8a6)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28b422d86328e03385c2018e188dd339ac28c8e6c8dcf2a7c1b046e38c92255a16bc2d7091d1b7e0d781f88da7221c369418d831a28b236ec73d145d1b6618283930991098e17086d104c61b5e3c98a388dab0c5426446639456199456286628da7224c44e8a3705fa0d6a0eacc9d03aa327a315c62b146d1b4651a82e115220b72170c2e114691b3e1c88a34810b021451846cd94561cd432486ae8d6728a444385cb0bad1abe515854b12da199234dc28104f6123203cc0790b4a28da340c10f07d919d65188103039d19ce35986b90c511976516861d0d25190627186070c8a180231cc78f107118de1008a8503f918d64208ad7107d18ce0c38a2c8bb7176c5144631876a18be25b8490897312e45184629908e18a2316c30706121232315c46b104618a642584c88bbf177c5144627946212dc04181c48c4b28b434d8ac30d29188e4e984988c431fcc3fb848e88d728dc40f846b1045187e17382ed0989185e7468e9c8c2b15cc67e46038ae633ea2fec57319f117ee2b98cf68a47148c60b45f78a4630522fac523182517ae2918c108bcb148c6074113822630222f1c113180d17460898c048b83044c60145bf82263002297c52f17d516f62978be88b7714bc5f345b98a5e2f922dbc52f17c516ce28f8bda8aa315445c845b18aa22e3a2d1c5511719166e2a88b8a8a5b14b45b845338a662d822c3c53316bd14d629a8b528a5314d45a84525968614942948b348b071494598457f94461e022b2ca270ac9158e51385628ac3289c2b045539446154a131ca2504c5021e51280868afb0db41ad457b8c361a622bcc69f0c1619aa2bbc4d90b2e1ffc2c545759a1e1e4c688457399e213bc679457197da184c5f7456f830628b22b6c987145a013c51a455b8562010c15c4559945619ac55886688a6f2da45b585318b4628ba297cbdf09c62f82089cbfd17fe0446088861f1462044c51c4111945a0444518452b97da29bc5f745279832306c09ec13d029228ac3208a2c8a47302c2828c0c8a432f345e58ba714d62ea228fc51f177a2f2228fc5590ab615445c9853d170a14dc5ba853316ce14c429185270a5614bc290851f1d363a6457b451f8a3e2c12290c521162514be2978b1c8a5714ac59545278a4e2cea291c523169514c62988b588ab72e545d245598aa214f42968bb917762e9c5d48b9517422e445c18b7116d2299c5b545258a4a2c7c26a8b208a4b14945914551970e14045c4453d8a5a14dc5b9452d8a7a154429685290a4a2d145a38b3f16662cd45978b23046e2c822a8c53516a914f62998b628a6f14dc29a853116ad14de2998b648a6b2d3427e8b4e8a672d6c26c8b5c8a63148c2968b488a47149c2918b388a4f14ac2938b288a5714bc2958b1a8a5f14bc2988e991d2e2bd2298c51f160514be2908b108a5b148c2948b368a47149c2918b268a4f14ac2938b188a5714ac2968e971d2a2bca296c51f160114ae2908b0e8a53148c2928b248a47149c2918b168a4f149c2948e951d262bc2294c51f15fd149e2908b0c8a4b148c58a85250a4e3a447478aec8a4f147c57d45258a422c22291c5230a4a3a4c7488aee8a4b147c57e4523961614865128b068a3f288457c451d80122abc005451b80122ab4005451980122aac005451780122aa4005451580122a84005451380122a240054511800a295c0034505800a29540034501800a294c00344fd800a294400344ef8002293c00144e38002293400144d98002292c00144d58002292400144c9944e288c52144c5944a2884520448f9446289c51f448d9442289451e448b943e002a244ca1d001512164ca800a88f32294005446f8f4a001a236c7a1000d11ae3cf800688a71e74003442b8f32001a214c795000d109e3b5800287f31da400143eb8eba002a1ebc75b00150f5631b800687a718d400343cb8c66001a1cfc631000d0e4e3178006870b18b400343798c52001a1a4c627000d0c762df8006862b16f400343058b76001a181c5b9000d0bc62d9800685af161c00142d38afa001a168c57b000d0afe2bc8006857b15dc00342778aea001a13ac571000d09ce2b7800684df15b4003426d8a6e000a134c5350005099e299800284af14bc00142378a56000a11ac0070a520012117c0070a4e0012108c0070a4a00120f6c0070a4600120f5c0070a4200120c0c0070a3e00120bfc0030a3a00020bcc0030a3600020b9c0030a3200020b6c0030a2e00020afc0030a2a00020acc0030a2600020abc0090a22002a0aac4fd00110546264800882871314004413f88da002209bc2770009049e13a8004824b09cc002412184de001208ec2690009046e1338004823308dc0044117846a002208ac127000903c6092800481df048400240ed823a0012052c11b0009028608c8004813b045c0024099822a001204bc0ef0001024e076800081230274002408f81320012046c0970009022e049800480db0244002406b811e0012034c08d0009019e045800480c701b4000406180d6000202ec06700010166031800480af0184002404380ba001201dc059000900ce02b8004805300a40004027804e0002012c02500010076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x166e667859a9273332c2c34937994224c6646892b98f22486634891f98a6179661f85bf8a4e30aa2dbcbd10a6d149e3fd85270bca16fc5f88bcf0b6d149e2938c1c8ff72efc30bcb97175514a659785288b632cb429445518c2e15442d88e828aa3154474546178c2e1fec2d88e808ff7154474447df8fbe390c3f28e388fbf1d6c72646158c2a39043f28e368c2b1d6c72546038c060e546f346038e2237c22fec5fd072a37922fec7111bdd17ee2fd85fd0aea346a2fec7eb1a5117ee3f38d368beb17d42fd85751a3117ee3f58d268beb1f9c69a45eb8bd617d42ba8d168beb1fac69245eb8fce34ca2e8c5d10bd615d468a45eb8fd6348a2e8c7e71a61170630a85c1106633822e0c7ed19dd16e630185b91066337a2dcc7ed19d9166e2fe859b106633722cdc7ed19d5161e2fd85871066336a2c3c7ed19d1160e2c185f50a6a2fd42e845838a4e308229bc5370bd617042dc8bf28a6f149c60f45298b361f7c29b85870a52160c3fd454d8a9a00f4514491d9bae0ddc6ea4399873228d23d9c7ad0f66164636783588b1713642c8858a8f8328b434f87c081e7138c1d480f701e51f3e51586a30f9d09062778249074e090248dc4e30282042c079476b9452170c3b545798af228aa3a9c2290ea518c63188a3a8aef173436285768e3728a42ec8ab90bbd1bee0fd8a7b03fd126651786fb15761be224aca3b09322a7c24a40c78e36031a34ac6951459244e24c8a3a8923124451d449b893628ea37bc6f7145d244637d8a2e8d2f1a5c51646998d3228b2486c66d145524161948a368edb13bc3b649038a2e2672480c901147123ee47d8a3891ef23dc51c48ff91fe28e227fc51b09fd23f62eb8a288bab17545144825904a28da410c821146d23e627782409047208c51b458189fa1602479c4e301e50cae1958a3686630cc451b43a18a2a0e82478c4d900dd23be0598a28816b02d451448eb89aa00aa0c4c189145923a6288827887ef0fdc51c48e787ea28e20c2c185145905ae0b58a2a91cb138c30041c9839228c246fc1cb1461071e0e38a3091af073451846698cd228aa46ac66b145519963328a2a91a7146c50842e385c628d216cc2d914691ffe3798a2e8927124c51d451d89b2162a283c51d0a0d16ee515863f12da19a229ac5bb0ffe2f542908bd7177a2f045d685349173088c10148ab94521ccc2d085da9153313c3538c5089cb14742728506914f28b434f857a914b28b431287a10d46132244ec057098922564c3887992ae2b644a747fb8ff62d02254c4a91cc121962548e5e8a6f14dc5b647df8fbe2dea42fc98112ad217671d8e3d10ba118451c485d9c76262471e42ef9ac60bbc6b248599b6621346da41218562048415948378a221312419ccd704523352418ccad1057322c649481f8572206652d82b48127025c049856e902f13b4101418b831628b2409c35f152a0d62405ca3504fa0e443ce464f90922114523462f8ff216f63178a3a8b6716842d28a290176296c05b455588b604c4216453d8c8a192c2474539941615520dcc1b9036e123219cc339109a28da297c6590cb6123a1f8c3f1147114b626a85388a571954327848e8a4728bc37d8ac10ded147e30486f2822714ac2de8523022614cc5fd852f0a3e2e542968b9d0b6614845d8451f8b66148429e8bb5178e147c5ee45bd8a4e3092295cc39186e16f4613852b185116f62998bf70bc617dc2d1c527184514ce2de880b0b462f1c299853d176d202e5ec87ff8b462ef45e245a38a662ecc29acb950a4a2e62299c5250a5a2e7a292c5a30ffe202c29985350ff61492405c53716dd1ffe3ef8b7c8ff72cf40288b3e8fdb338c2898ce48fd734742888d1e8fcf28d469582951a590e566ef83951bc11f9671884471c6512a651d8e5d0952396a2d8ce7d0a3639fa2a8ce850a3a3a1a29ec52d174615443ef853d170114b62d887e50a6e14b23f2c7df16fd14de5b48a2f16d614dc03c8a288aeb28d46888d0f0aea098451c47e3838a28c23f0c6110de51f7e5bb808516f11f765e58bcd0fa717b42f384c88fa314fc2eb47cf8a8a19b23e0c61b0d2d103670b840d1c311e9e4b389548f4b044404281c48f47197424746f18de228ba3d0ca2d0d260d2434a479f839e28c224bc49714751e7651a861f098a01143684799916e22e424747978cce28aa3cac39106b9049e15c855b07c60f6c09380ef098917762ee8a288f270ffc20084c48f2328dc4118ad510491e2630f82b28f0f07ec1018a870e551e0640f8a368eff25b44b8825305611dbe70b890b1c311a4e3498a2c8aff28dc235881f04aa15fa028c0511469077e64e81df193d1dae2ca85d68e2728b451a871308b61c1416c8183023a1da604e84c48ecf1ea4247476594e20622014c90d1222291a012c03b004a00a436780c68ec7230c460848e85bb0b7451a476198aa31aa3afc827146d0c0e5148305060617523aec41314891d6e72285171c8d1cb62648779104d1c6e53480c2810f0d7454d835880531b3c01d8025018629a401440438c7e2552014c0850d9e010c00e801900520094008800d010d1c5e6c38d9c8e2337a428a8dea8113399c38840878112021a234c2270185099654e849884c70eac249408984c6022423482648e2728d422d82dc8dd31ba473847118dd239ba387c8fd14711c2636186008e0b) (ReplayFast.packedGroup 6 0xac2599c8eb09191d7670b8e19081a1d72598cc9d0e0e327a3c4c4370f1103ee07d8613145529a620184151472131448b8a68965f2c147004b2d821a0fc2595c59d09912ca62e785cd091d2b0e0428838903310dc13f861f1032049a47dca370662299419545158a2a291a389ca3912022b0c47d4705945a1c4c51a8a2d008e116c16e80590e092c9e02280c695df1ccc2d088fc93d72bbc4f5478984fe1e22534c4fd0991297e3c7876c93df28c446b8a6903910626516818914be062a389c04f0e251ea63d489ee964b1ea43b64b23845615ba213c0c300d202fa16bc26d084e0b5a590c0c5018e02040228792963f06c45184b1d91de022c05a442f885e287a58dcc4f18a2069c0d484c49633093415c4b1781a2034c5224b15945618444b3866484c728ec2538262955708a446b4a9b946e2aac4104a4f90ba2a6a4c9c85d149d247648e8992872b24741ca49498ae22522498ca6b126117ae53585ea8e1315c45628709197517d653585f492f729ac4bd45838ae2160a589c5710a69149e56285710a4d14ce2b8853296232b142b888a2961f15c45628782961b2b142b8870919692c2e2b88ac50b7d16de2b88ac50b6d14862b88ac50a4125c60898970933f21744cf44a990ba12a230ac85d0c292c2642e8710959b2b344ca45fd923a17f2301c91d1ba6180a583cacd1bed2c165668df89607170c2e3848e960305040a2848c95ff05340a7848c95fb20c457dcc7718fd2afe51587cf0a8a1a8c55f47078e161c1c2644af9912e234a57bc82115a6208a57aca2b121a2afe55f8796955b220c5564af3805e27ea578c98714712bbe03c8a2e907f0a0c144848c85e3212c178883e95db1cf43324ae3844607fa56ccac50ae216dc3b085bf115230f256ac2e905d62912560c61f04b60b8a4b7ca351ae20bba089c57112de2b5461d8ad11582044a56ac58302252b465448c26959b37cc1de8df48ae32fb45f78acd0ae228ba566c0fb1455217642e8a34958b2b14294854d0b612b1651585b1007e14a2560c5350a6528f651e8a36808311542164025808200944754abd979a03545e54ab994561a8c2ddc63f0b752ade025802d11d52abe51b8255155b16843c04aab95721d7a554ca2d009a28b422f810f028a15ba553ca2b0c7e2a821c9c7ff07261bda521ca2f0e7a290a44cc25d11f10e061c08899146d0b4e01888ea857f0b4c15f85d4893b12dc24e4aa194561a7c3058579156a2432038c07f00e12a7634f84c8953738444ce8a4f0a6f387470f87011c1238320d1cc4f03463142292c8a9187a1fea290c5250a4214da54ccd6d152f350c6ab4a95989e1adc6284a89989e066462843f194720fc454888e6950f37fc7064a5394a619a2542c5a30bc529e662786b118a129ce1078209145625b42bc4a7185260a342464a6f835606b42464a6b99fe09546804a4d87fa2932533c20d040e291252dc8e5091d296611380be94af36ac6df407180e223c24f3c04d13cd097e12f88f894ab088c36f413f827e29122ddc5bb14a72af43cb4a519c1e3872527c99f0e221ba443285a30112178a526c3fb1489292e4b6863f130e254a1afc35f152e0d6a524c5970a39290e30587fe9483164c28e4a3f83f229e40ff472d946e18ac314859f0e5928f631484c90ef22092519c4390aa9289651b877d13a21e0250fc44b0859287651488930a96286e51485a10e7a23f250cc207043207fa50bca37099218a42cf8824942b088c05f49d393a612bc51b4a13887a00e41584a0f835e268a506c731140718ec39546518a8214b2326c6510c9a123a462c5430a590ef651d83bd118a28e24fdc2b3151a0ada4f7c7750ed927b639886490e550c7651b859f0dee0c7441149eb8a6228a23b2ca2d0eca18ca4f4c64912ce256a4f3c02d025e23aa4f1c0311349276608488f287770eec1dc848c93ab06440ca84c4934b094c22282b093470884104812d040505ae5158037032a05aa4d0cd911b49263e6b48d7e928334fc6a949399a7e3562498c939128124ae6518cb49243328c65d491f98f6323a2dfc5bf18d5149e2938c46916730b462348a38a4e31023fdcc2d18811e0e3848937196d1c26384893119491c262f2892b192117962f2892118f917962df891f18d916fe2db85e518ad16de29385bf1885149e2db8527185d00ae007800d09aa012c34d802a8c2f193445984e30c3a1824384456b914615aa2b4c98f0ad117e650685f88acf28342b345f794161e0a292c5250bed14de2928bc10a6e1fec5e945b78a4a16dc30b8bc289531f7c254499f928612a24cece151c45266e7098e229333385471049979c2638824cacdfb1c09264e6e88602931336bc6e1497f9abe35d24becd611aed25ee2fd8d4a8b8333042e04977998617024b9cc9b195d25c66398c868227044c631496f822631822fbcbc10b6d14962fb8525173517de5cb8bae8bc739cc2a845a39ce639e2299c5331895160e2998c48822714cc0898c4c8a6b160c618453392de168c2fb85e30a6a14cc5fc496f8b0630d24a4c5831865154673b85508dd339a437444a99cae12a2432ce5310c91f7e71787de928738b43ef46159c561852388ce290c29180e6ee86028bfb376c2fe43959bb21c441ca8de28e231c446f645fb9a1a17ea2facd0b0be917ae68485ea928334142e845c199a617022dcccd10b71))) (q (q (ReplayFast.packedGroup 6 0x322c22583090952274c1ed80f7177e1232254cb9517f6301c6048dfd1b8e21646a78a3505de34ec63b8971174e27a44a4853318e2320c4b98c45172e31bc63f883112ee25ec4bf8bf91b161c5c4c48b55192628bc2d087331c1239441cf87dd177a0e44588835d07020da41b98b910c562ce44258a79194e1d8465f891f0b722484583859b1ab6350c4b78d571b0a35b46cc8d831b5636546df8da916da36ec5978b4d1c1e37fc4ce85371c1a12a43748a850112219430a8e1b0eba306c53440c18102030261ac03f18670e04158444b87220d62161c5a10e6628d422c841f0832108c2108883140e172c43b88ab11fa0e6401f82b1056a0d1c1b4837305860b2c0a1844b01c2031a618c4ef02f205fc5b98bcf07f230be5188423083e10642108425147628bc6158c2d13a627441ed849301ee18b401882b505960b4a616ca2f0b423082615c1b3036a30962468c23806200aa610cbf90f020e0415c82c706b92ed637b849913a62ed2582c26f1609307e0188048983b2ecc3ff4bbf977e0b4a60dc21f01ae2de260cc0ff11e50e7e51c861b18261c3c1cf86f0982f281c2e5872a982b1ccc44185cb0db1304e1bc83d50e1d04fe1ef813f02a30f6c0a883de94270dd450941439476127c24d814307c530464b3864912a1303e490859a981b04dc08a84c4981711141574c09981228e473189e51cc9302673187411cc9301e6bc8c071af21fe46bd4c07946e0c046bd4831993220c2559c5db1566177a602c1dd14611b6637588ab11fa09dc36c4c038cae04cc5164c018ffe1b6437b4b878a82095c11b8b87088a0ad25ffc0f713b12ff651b87f11106208a5fdcc65163e319a57ecc8b192e2bf25fcca3b094e0bf42494bc994762f242484bf786ea2f6a5fac2c705712fce5978e0e966b0dfc59a404392da010a5f8ca0717df194c44a4bed925624c25f5c42b14721e343898843113e00a23c4c4c5006a1e2201fc54d007e28aa5f4c03f11f9112e13f8ad5148a112c1714be784a60ae25f2cc9d03b2327a5f1c223147d2f8651d8491092612c425a84a3148a2e041c5836297bf088c09d820909d6080a215c42b08de1c4a5eec141028a18b25edc39106c12f662478b370ed92f5e185835893d32e544f44bd59902324c5db4429885211b43894bd3960e356a5e8c751148d2c9625383ab04c62a0c24d4805900a2c925e7c7ab0f62123a5e4caa5092d2f1e36186c5091d27a65de85209237255c56d89548f8b1ed44f443bb8776246a3e1c7c30f8a23f25e2c65911c92b5e3878ad711fd0dae1c4836b06b92e061b48b809787166c6538cb8978303dc1ed4bbf809628d2046c905011a0cc2079c10d01e5166e5be859a92632df449845b996fa16e24bbcb7d12ed17065be85c0960b1bdc3ff85d504e61b62527ce0914722c147078a4f133a37fc4c98dfd0ede38725ddc22103f1012602488ea894b129427f4a59809e2962468c44711a20ef41ed4bb9989e1afc6284bb7995231dc48f4bb587b62ece07d8a2e976307b41178a3c96572cac51b4baf8a221322050ca310446237c05087e2975b03bc1f14b2b965618aa3bdca37108e1dea5d5c69f0cd12e960408b508b1716ac2c54ba3946a117c02782d8973f28e422f8b9e97430e4402588eb0146030a5beccc704263312299cb7d0a6629fc62245338a66317253fcc4f18a230f453f8c3a94d3385c5348e1888cf119c51a425184a20f625cfca39096e1a025ceca35009e0e4416c4193832e064c5224b9b8b2a1472563c959158e253a2adc36d04a6156a5ccc1b916b623ca5cbcc5911522e4e61488b31456316462d8a8918761fea5c8c82306ed2e3e1c88a71010d10ce2198a1e971b28b4295869295eb28ac2a28af4971728ac34f8b898c1a23525c3c52d007d2e162b6856e8ef71dec54d4b838c5213243c6884295eb09d457a4315862a17525c0c373148925ce4b98b7f9916325a566c1af15c517ae3018acc8b37166c2f545838b0631725bec53318bd2c165828e028e8b1d142fdcdb71b9517d62fa8a6b0bf635325bdc5f51a912c1e2fa8d468e8b0e5458345fd9b9e17f2233c4611472261c2338a2c8e8312f4518446188c228d2109c741145e1d141098a288e8328ac3a08a2e96cb00545b24a4982e6292218ec31d145d1e660bc8798941f13b45074a69882e29a257bcaf7146d190e36186070c862392459c94911652de604080c496ef04443cf8b75844628c25b9c7b70f6a123a5b8c441087e29125b7c6070ffd2db66e685fc96d70ef424947a1945a261c3d04b69828a2d9e02688ea96cb0eec44c4b638a9615341584b61945614fc58a479982da1fcc3c7879896bf2b5415c4b5d939e234a24ec1af09392d6e1d883b309192d661c8836496af088c1c880c496ab24745664b538b6e2c2c3b08a8918752d460628a6101912d3e6dd8b4d960e2d2e6e483949693153415a4ab1809e11a22eeca290bb62ac42ee4a9d8d462a725a3cbcd01b22f2a3ccc7990eee1db2319ca4508a2065c31947678f5e1d9a5a2c5cf0b9a1d8a5a1c88310ed179e06a85e71451274e4e98a2e968328e4200810707e12cfe11180c4967b04d409c848c949318845244295852a28d23a4ca2b0a961d243324125824a1312576ca2b0a962bb259dcaad146d2ce60ef81d514892cde4028809091d2cce0a7800d051600bc5994b35805e) (ReplayFast.packedGroup 6 0x2fec3844717980e1c5a293cb950a4d1e665ca8bfb161d1e165ca8bfb16191dae5ca8bfb161514865ca85208d672fec3b0411397f6044c6398c888bf330243744555981202222a7cc071b05151e5fd8c708a472fec6374515980e3612219c1110d31050e2198142895312a428a82b88953224c2a788fc8867107c2118425084210cc51a447b8b421ccc236827711f911b639988ab186a1c6a0a1ca35147610840a187f108460e7e1c88bd68727148c5da41518c46208a0a1ca31146a0544449814308f628ec20f8419084610942108555145a28bc2d0839f09520e4c55b862d03662f7a1c9c419083e28bc2d0873311260bf45128bb5084610842aa8a2d0ca610940208a390726274c37683db01ee18b426a804b11d6153c236439385fa28bc2d0873311260e4c3ff846b0db2171c2e1876314d112a623d814302a2224c211841f083210842aa8a2d145e16841cf84a90a7706bc51d44a9884228ec5928a2f0b421ccc20f84231126124c4e9881b0a8e2f7c2d087330d66112a131c31304c5114e15f86290992114c412449b9476126c541849288db23f43b58b030ec61874472439f8e66194c3618bc71606150432885e111fa014406a8391018d05462368423028611ec51d841f083210942108a35008228e41cf878d095211ec51a8a2f0846107c20c84210aaa28b432984591476284c58f86c3178e2c0c26a862d01ee0e443cc81510a760e442d0873317020e0445588fd01c21ecc5c3453b85860d72254cc230c5a06cc51d8425146a308c31684e3160603dc1c88a2f0b421ccc2118a13083e10642108799176a0b0c1ae838107b61b643e1439f88f611b40a18a3b0f0a11ec51a8a2f0b421ccc211841f0832108451d82fd14262c7c3618bc71606135431680f7072217e416183db06ba0e0447e853b13a618ac51a846708f6108c20f8419084215545178bc7084a28ec26a862d01ee0e443618b030b421ccc0208a39145a116417e8a1303d608441cf88ad058605441ae838117222e0445584a90afd1e160d78a35145e16843998a3b05fa108c509841f0832109421085f905860e44611835d0c5a0e0427180f716060f6c45588fd13a61e1240dc3930c551f0e4e987fe8f670b2c06347998846107c20c8421084a010451c8467115a23623c2c2770ee311ac60045f98846107c20c8421084a010451c8467115a1dc2254c8450a2612a228ac38117d111b65178733028628ec2fc847b08da28d45178423083e10642108555147228ec5928a13163e145445683910926274c516865308ce1e1446e895b140e0d622fcc1af08f628d451785a10846107c20c842114762c94509849313a61ffc3c288e10a2b28d41c8841f0842124c4e985f90b4228ec5928423058614523c2c5a1142d1c3e23586d88bf3172c2f9c391102514565f083630a260e045c888ab11fa15fc422884b04ee12a607087850bf217ca236c4211476107c0d785bc82871d7451c894508f628ec20f8419084610942108467146a15545168a2f0e6616840a1846d05fa12a444987b1144a2f1c5da83d50f8512a651d8307128a28bc3998423083e10642108555145a116451c892f129625342128467142630ac46c84a90b421ccc5168a390d8a1b0c5e38b0309aa09a412b862d11fa03dc479888d112e0f7c0888ad70d2e2e3448a890f07ae2f42254cc230c5a138c07b88f316060f6c1ef81110e561e1c4e984a315ae1d443a7820515f224544878515027d11b651c878d0846107c210825f0f6628bc2d087330846107c20c84210aaa28ec2128a131856124c4e9846d0926274c51785a10e6628b451c86170f32148c3ff88e1182a3082236c46d0d861e62236cbb50ffe3054225414388f625143ae8a35145e16843998423083e10642108555145a28e451d842508ce050c17e846d11261ec45128bc7176a304c3e1446d946a050c23d8a3b084a11b458184e312dd11b62338421084a108c20c841f128a25343ae8a35028628ec517894b060e30ac3b8873308b22d7c2338421084a108c20c841f08f625143ae8a35028628ec5178555145a0c1c6158771142616843998c3b08b2368436286c3178e2dcc64584d504ae30bc31688fd01ee206c47984a9022211b43874b5f8e5608a440b8c230416081431680f702a224821eaca390c360f5456b48d994760bf42d08a3913a2308c31680f711e6044456b88d9142f2cec61047c394d206bc5d88bdf11561f0c47e8277142d29a61c882fd0e662c0c271861d0c5a2f1455b804b0dda23ac063872d0a9e17b42ea496f984618b2490cb8116bd1dc651d82fd145e2744611862d01ee23cc08887710e1d050e23d89450eba108c20f84190842119c0a18a3b164a28bc2d08a3913a206bc5e489e5120223643c08b3b112630b20a1c1430f66108c20f8419084215545168459129625344a28a3b084a119c50981af145e1ccc51c8a3b1792279447b861d16061e643958229102e2d641028b808f332c0c2d087330d8a2f1c5b9825711fa0e041c883628ee3236459d8c2c8ebb115451a447b9462106420f8a3b084a10842118a35008228e46188799145e230452f87730ee21e3c6d08555187628b422c84ef08ce284c161875d08960c24645847b13a60f6c07b8c2488f728ec51785a10e661ffc2548bb308f60f6a3aeca131476368451a80410aaa30ec5168459163e)) (q (ReplayFast.packedGroup 6 0x17d64bb85f498f317042fa4c7592ee25ea2d1c5f90b45160e28a8d988a8f160c2a345338a66151a633ccbf0b71316e62d8522863b11ac18e445388a628da60ecc1d147529260ac8a4896cb00445b247bb852a1eea606c74318cd273e1d989ce95672acc5144ad795ae28e22b2c0510ac9158e02885628abf0144513855e8ac301442b0409181223032611c13918453126624893098ab1d8c62a4c73835e30e2638c84d07412c9e0678b2698df0bf41b8835e864b2e3c0da82fd171e0d7c041832511e11f4e51485d517621f4a636ca2911261d642a08bc6808b011406f80c291f3096447c4c6b818213124c7c0e1131d31a66d08988983f318c28fc289183d04be28f8a2e825704bc095848c953f09f41ba8bf7153e1e5260fc12f183d12a62548a28977f2efc70b4c67912e2d72060c0d90181318e1848c6298cb1f8c03588d68dcf0ddc3738b0e98c718b45ad89ce895312a415a4c61994e303a62fcc8b17a92bbe28286288e130bf42be459b8e12166a40bc1af0446205a3accaef145115a62b4875898bb17142e4848e98af28d430f84c504b20b8230cc9970c3131565e7860d091d314e5ad849a989b212c412490f9b5236fc4874c4b84fa1e52624cc770f09311e2768c43835e2f8a5c9cb930a4531066b7854e987f0e9451d4c39967a22e261bcbcd01be2f2a534c0e114d130d64e984a70ee130ce5cd848e986300dc6054b0d993a327c0ec8b0c939f04ac4e74c2f845602fa616ca3b035e13b45e44c2b993a327c59881dd03b220da612cc9d193e07740ec861e984308141014c1d96b62fe2552c3df154a0f6260acd3b146a353c177881884ef09dc47e4c058a0a1312600ccbd0b712ffe02c812497eb31642914beb826a03ca58cc2e716312f866b6854e978b0b9c4744acb92aa2b2c4ac4bbf882a3862487cb6d1b76243a5a6c111031923763598c8091a323444a948db91ba236c3c0490f969a243a5dac6b3123d2e5e22389528f4728b429587a2971b35b42a78d94969332e42cd4b258d6632046494a99806e0bb415a4a6981c62912490c27d1241297654c854e942f0ae452e82b68f331e6449847c3932e2cbc30cca510f85105e1d98b5b107e307a20ac415082e1312302c6050c322f124e7c1b317fd155e2b3855693931874321494d939e272452349038c5a0d6240cc9410f6518363b98a5e8a770dd415844b986ba021c5c840b18eba28ec058847b835e28c2181ca3b05fa2c92131ca2f13a21f82058c0b11205050e64e8c05193d02c6131860d0b86171c51c8763145e050c51580b10fe618845e382c38c3a1902058ca31083e098c30685cb0842108c20c81431456109451d86dd0b8e28e41618bf9145e168423d85c30ec61c8c38e8223040622dc51785a1068a2ed451a8a2b0c921684233853b0f2a02c4181854515061752181c5a1145618a431588250c4625bc37684b901de1b3421484c90a020c0c30f8b48858728bc30b862105851836210894c858728ac31f8a2f13a22c54518860d05862d8a29dc38111262fd458742d185a2175218eca2f0e7a290c18e84c8873f088c0fc4263828628ac13186dc868b0f8c1ef89d31839098e518853b04c6108c2108a31068a0e041a4c79514690d160a18a2b120618fc3ae8a2f0b4228ec20f8419084a108423388b7073e0c2c17e834908f624bc4e9862312de0f8c25c8bb301de1f3c3148825146a28ac31f86af0f9e107c20c8423068a198c47e8929103210a4534439f8286240c3ae8a2f0b42098c51d841f0832108c21084670926274c5fc8919073e28d21a2cb630a9a0d141ba82b5149e187c16580d9018d24be515863f104618ac42288490a8a0c8c2f0896112d617a45418a4704521d440fc447b945618fc517841f0832119c2bc89191252274c23d83e2873f28ac31f85a1073e151419188fd12da0d64163881e873f16841cf862a923328ac31f8a2f0af2182c49483d50de1240e51688b788b628d23e2ca2b0d3e182c486460d945618fc2d0896717162afc58a862917222d8a23dca390c36246456b4349947228ac31f8967157e22b43c88629147228ac484860d15ae0d242ac40298052240a131ca3b04c6108448a432394561a8c2a2879685870c4c191849a84c728c43f88263028628ac39a8649140e119c51785a113a218445b087ff178e22dc3e24263946a281c441826310ee0e6451785a1028628ac39a8a3b083e1064210845b145a06bc5fc82c30d9a2a9c2a5896d17662ec455c896f16550b0e20c84230586207c1ba82cb0562029c0634263945e050c51587350c92281c4418a3b083e106421184250842251449787b70f5a1ed45ae8a35178e116c0208a1f08b227b4516874f0ea206bc2bc849f171a1cd451785a10726220c51d847b143622ac5b1830504c6132450b881a971b207c1748a670f0d2e1e2e58a5484ef09dc2ed438b87160da41ae451f93a2147a54ccd4f146a34ec1778a9896bf220c47e4b538b96112a587c38111060d72586cc0509892be63bd8b2a95b31ddc3c04a8384e60b4434a4a698a021322527cab31866176a50bcbeb0972188a4c9c2730ba921964328554893f28ec24f84b11225263e24f84a3148925be4e989d107b5050e2108143129b28ec48ac42514aa28c2487cc09149d23965fd8b9516a523665fd8b9515b11f0e60489928f67301c4c74709972a) (ReplayFast.packedGroup 6 0x8c41cb8d4c90bf013c617407f92c2217a039c07300fe0bfc0d688f09bcf12ec2834de584462e926f1cbbd17c61484613801c9ba3374451d4c418066015c06349419882353c4a04de186ea2d62591ca2d009e117c59147a7915a1e9a6efca290b961d626eeca6f01e612326edc2130e6207fa6ecc39105fa0d926ebca2b12ce15626eac08514b1374e688856e9ba30ed413242d99a9e28d44bf82ee823b119c4c3856d0eca0b6451682dd023a27526e7cb9d023a0b726e6c3751895372651a83911add36de5168c3b115236126baca2d025a35d26d2ca290b962d7a355cb011775086e10d8c208af71aac2bd4d5b9aea28b25ecc653130e256a252c78f17b1112610584d7089212924bec97d1a9e356a481c391120536764f487fa9b3336644124d5f821e357a6ccc25512dd240e53889e7120536460278391017d2c8e516810f16452d0e3f88b42980b2d1c61b8c050fb936265038d349b0b31145fa45959452220c2e285949b07281c5b987631a6934762758cde913b1d7c1bb8d1c824302d4090889c9aff279425b8a3917061a7c3124b5f96be28a26bdc219044a2912307c27f17cd05660ac8a2f0e662f1c2c9860f0ffd1a7631d869c9af3220c6bbc5a10bc11b8e4b386e29aeb040c0c88a629adf28d412e8ba29abf357c5164d699456358639a8649182d357e22f856e971328ac4b386490e6a2e22132ca3b096e09922dec5bd14751dd624787670ee9334e51a861f08be334c5604d59896a353623285069a97253c69a84670add35263d6896515cd351e63b8cac9a7f1f8c46b806b13a92e162338b849a730ec451d42e1946a09f41704d3797ca20dc5984d358ca6261c4a74d2792da349a5f3c43700811dc612982b917ce1dc2699c447086e255a698c43708b610b2696c437016210b247cc24511f10b0e36188c3058533466688a2e983303d460c4d2b8f6e14b2694c38507961bf2671c14319c512664f28bc883b3076424c4ce3966228c427e8be509891166112845919c51c163828a348c1b23043064d278f5a348a692ca3b13ca244c23d4b67805e2d9a531ca2d0316298c0c64d238c92281c57344e18a7a1d8c48d41c7947612d451d84e1035e244a034c069011e071a44ecb1d113a27ea68fc20d09fd294e515863f153a294a3bacb370ee90efe1df862c9a3b208454d89eb11dd346e17e8a3699e728e425b83a516812b0656084c499b728b44c388a68c8f191c4624ccf8c7e342253ec2fd19f11d4e51b8a290b96220c39985a10ea622aa46cc8d911ca28aa4f2c74113ca28e2376c54b0e6a17820c4cccf03120f622a3c547189e14cc5898c29184e29f46284553807e154a304c6c30c111b9637686e488db11b4514461d82be187266ac27d19b532366468a3698fb1dac67e4b6780222d9a1b3c17f06cd22c61d583bd074a2bc4021477591621dd207ec00f01f931366268a36966708bc63e460d8fe618324c6c00f16651246233898c84cb28ec1328490848309ec1204ba1845233ca4f3c29313cd0ee61dc8ba08777003c1dd401d8a4a2e4a00cc01d0032068a3b8c44715cd16362c68cd48ea709dc3b842e18c3e28d41708a6305c515a6109873503fd10563a985690ac10d9e515853d12da346a0c9c36f06ce064a128c41504a2131268dc60715d9345e2788d169a330e4402784269a2f0a442254d15946e0dc403a8904973f2e7c51c4ae795ce254a688ca770309343e0468bff06612f9e21b8be6848309741204b9f84b62e7a596ca39096e2cb2684c8ad1a1130c61768c308eeb1dd452f4ced947233b42624d0d93d6241236ac2770da912a640f84a88ed301643b44d0b811a049a326c74f0ea2193a30ec61d0c992b9e57389509a13261c48d4d05891a1a6c5b34d01877a2b1c4c383a514712d9e5808b6680cf019c036832a99ff28a42d088830bb5018e031835899fb27a44a48c4517ea317a67dca2b0c762a8267cc37116b133de362851c94b30e4452c4c2f810630ba577caef104933562d5851c8347313c6288b1b145622a451681a319a933ce04280be83130264076818899e3006400d801d101533be1488ce9147533b63c9825b07ed33ae1c0835a82ab05545b14c558c423152674c1470756116c275842d086d3396052809915492eb65d683da99c70e3c25a84e499c30b7408e82d899bf18b42254cdd8e2e26222cac5950bb9336e1ba862d16b11a7654e869c8bc722c42f14cd78b42098a66ac19f0989334e02382dc81fb03d407e8b3299a31b0c5b74c8d8e5a18a46464ccf814a03c40c44ccb940e2dcc43b452591662fd42928c5a974b03345d24cc79472041420083f08c13274430485a1198b1ccc3794cc3994e319a660c3bd129d32fe3938729129d328e51485c7194532ee4f488b317e92346468894e99730dd41ad4ba1851a2e8265bc733182d32d658f8490995f274c24d4cad9916166a652cdbb0bf9296e5bd8d5a8c9b193452d4c4d8b3a31322f1c77714bd168e2d185e28d571aa43558a46994728a444985410eb1328613e8b58993714843fd4c999ae2160a2dec62d0b7932464e88af8990f36b46df41b5836a321a646cabb1049322602880c2990f28c4115862698fb08440c08b2a97430c1c44c46e5946e1b9438746e791061b9a5ccc29317412cce00b801317310eee0db80130775181646186c30c0925de008800f1665)))) (q (q (q (ReplayFast.packedGroup 6 0x164c1858ba10a3912166778ae712a61224242449188ce29dc67082dd020637ba055c0ab14750d4e6638cec824b0db412984151d46156c0928a16815713b451a8a3106a6014405589cf025a17cc13e82d30c5902ae0558491146e1ccc5c28a2a892f322c6498ea51951124651a835304fa1c22242c4850921105612984a701190d4e1a982fd082a1a34028822914620d4c0968a35035e1124101820506da09f41b2838f0712125c319441586a618641de8a0701563a5c3468733145619244b386110dc62bd42ac848907ae10521a9c5cb01561ccc51b89d10fe2220c3bd8a351aee2cac2508b89025a0d4a30cc2fd1462129c24d458394b63a62055c0ab146e122e51a8e9c84e72f0c69b8e6c815702ac0968273076202ac51a8a31082f37b45804273945602ac5ee8a31146a16843998caf0936129c20b827d04e5105e2d087330b961fc44418d77103509ce3848cd119720d6c1c0815f0c420c742358b0482d7350c2c140ab8d1a30f471d8bbd1c5231147318e3d12e634ec7268c75191628c413984451512168474b8e2504521ccc02880ab1852326c46e8c93146a353c1778d5f12fe0d4c6e3816b1462307a0b5c4171ca221646fe8d3b1b4232bc24d84a718ee1ffc6c58bb517661c5c654816b13122d5424543539462168439980510b961fc44418d7704fa0d4c30c84179bda105a30cccaf0936129c40d448b9b1638246fe8da117a632646d58dbf121e2db45f08b2f1aae18646a18bbf02863182055ca3104e6014451a848b015634e41de8da4891709f42f9835385a6318a139c27307660ec41de8a2b0b421ccc51a848b06a61c741848e7d1a0a00fc47e83811895122e51a827307620ef45158da50be50d4e5188e970d1a01441a9834f0612122a6d2ca311d2e3a7c51a868d00a20e446f6848b9d563ab2139c71f145602ac3468a311d2e08a40288a351abe28e438e85f3060e0c246d28269146a17cc18585a10d1a1ccc52c855f189637340428567070209cc3df88ab0f760fac61a84151a4a122c31c4da580a208a43468d5f147219242d08a591896373404283811492286c0af8763007e352c0848d04815728c432485a10e6601442e58a070fe2220c0d78a351aee1e1c5fc8eaf060e0d3c1848da50b96220c6bb8a350fe21a34399887709162ac420a80ab1d353abe657881a9d5b28d45038051158e36965588ba11b4a15dc01f8b7309c63412755c229146a357c51c8ea988ce1da274bc4e9192134a613a826f0f2d32460a387531469177e46e8e96894328dc25085a113a234a2250cc91146d125e25884a1092d09ce13985de9ba7043c22f8dd28b0735742c14ea79916324c5188cc3195234dc752cc7717693a6e1f58cfe9b4b220c2e587331d36377a6bbc27304de35da5e0c039007e36922b1c3b31781155e2b185570aa5177e13785de9d4728dc12984a706613a8651b8253094e241274fc27d146905fe303817e986306bc05047d181020334064434b95320d2c618415f82be05b43e84e9d85fa0db4650490f946e362c42c8d95121d37be2138dee860713a41814e9b81aa35e274ccc9905dd3a5e6498e6c9d2b152455c4e938fe21cb247dc25305750cae19888fb065628a44f583810e6623f2748c3ab14753a3e515896d064535de3998d769d1b2f5c25c47a9891e2cdc3c787a88ea70eac3a94e8b89da39ba67dca2b0e6233ea685ca37094e0db46854e899a8a24e2743c2ef14693a16262861f1cc93a0e4598db7185139961ba8e64966b094c1448b349c8b30ec72245838b063a066a78d569cff0e445934e7d8c1a1232711c2e71c4539de56a82b49ce70b9c12782b49ce328a42648a9d0a8a0afc2f685809b93084c39881fa98b713ac1d5842c94ff28d400b801514e23722459c8b317ea316c53f8d9c9cdf089c0fc4dd39ba628b2736cc771c82322c5da4e6b946e094c2538d149cd312c425a8ad49ccf187c732c03513f51c161c88a35145a34643824e6397ea2b446a34769945a28d468c856d1b9e1fcc16e87690ec91f4658187350fa1393671b8afc843f087c0e9808111bd392e6ce8bb49c8f093c5e24a8d87c22a341ee4d479a8e2fd462d8a7f193539167148c4518b636dc6148c9a997728ac61388a91975390e7188e371c5f25cc5bdcafd1c5d149e71485268b0735cc2c1497d96f625f26aecb7b1ab92c1e583897c995332a46334e4199522d2271ec547190938ee2a381129c7314cc6414e378a663212718c533022537a646c8c80916727a44594de193d225226a3c521116508461088e308dd731f46a346e58dd61b926eec29d1bd134c659e8ddc99af13b46ec475384fe34c230ec753145d05fe0bf861c970b335c5174a77930e29da0bcc27d1bc105660bc81588fe7261c5c2460d85022d9a2c5c7f70b1511261be844886cf1eac306417382e60d9a2f1c7f30bc503f60a080fc9c67188c3964e31953a182c3374e2f980231e2716c02f028a38ae14480489c5314844a44df19be2384e589853313d200747028c851c2534de0a18019177234da711c24f103d37c661489e9129214cc0898df11c4336dc70acc8512e6384e57e8c749c0b044c64289729be328ec5188a0f184d37be62084c49bdb0e4442f499384de264a53bc56d08ce28b40c28a77170937ae4e78a709bd3187c1508bac9a9b336c3144d0b946e094c17e8d0a8463) (ReplayFast.packedGroup 6 0x36402284c4921f0e241ae4903829a053c68e40d981b22de206ec0dd1489220661d88811459240601b84a091f728ec318839f06120c1c57f48819456309c4548e4a90cb378474148059c7a2bf22abc55714751fde1c784e71bcd128e2518d1e8c6f27d431b47d792ce333a3b4c76911651ea67128b088aaf13b42ab463791021cfc5ae45578aae018651a822700c228d42b0814119a9018631b806103f102be05789fa80c306dc027822707222e643168061156202a45ac45578aae33bc51a4557946a155c3a2c2271a31155e51d8a31141e28d4518822b0aae1d146c880850aee1ea43e9cb7309c613b47168cd48f5328ac3d48a350aae1f0e693875304fa348c2238e23098a13b471680fd19a91ea651a8a39187e1dc65188cf3173e39fc262476995a236123b3cda90ecb3a1c5c644df9a8e2b4426f474594761c1651b83711d3e335c51a412b9312295c5aa812a8da7266c36987011c111a166ff86848ddb36ec3a246d3965e2662342cb2f1c2118ce6d58dc08c1f38c44b9460d9ca2267a2f9ce5110c917b66bf8a2c842308d4108449d8d8a127220ac415146d177e1168d588b1f30c45184583861239aa2b5c3a30c1d057e0af8a28843f087c5184561801a18322afc5831469155e51d8527946a2a7a1a9ca3908be0d4a26fc52717e912964c3865312ad128622288fa836b28c408781b4893b170c5244491851a0a4c34644659452220c6ef444989be08c625a8230831b2a545dc818c864b281c6a4430387663412134cbcd0bda2f2a133c64912d627dc57340ab89da02aa128c4d916e5064e51b862901a906365d781a282cb16ac2c78cf682572db472887c282072c7430f40d58b2e1fdc57b40ab874a1272024ca3b09da28ec51880510156040c0248a39146a08ac1c880c30b9637b41c885c30b8e224c62a84e302e60c944818a7116a62f5c183812b0ac102ae5188a3b09da28d451d80d5141e02ac51c8049020601441b38c6d194628ec52c8ded07220214234856b09c61c1453885f281ab012408188930b4228ac50e86ed00a20e4406a8468809328ec276804882c30204065413392823652024ca35009228dc51886c5015628ec09985c30d8a13640b04133945635840994161939e2e3c404818c80cf1f6c3694049946e012451d8268809328dc0248a3b05fa040c361876714622c7c51c830309322fe469383bd14562fc40968067146a28ec2508a3b146e0bf45e484b1096a064c3194067940e28e4028876508ce253c297878f11ee08ac5a64049820628e405580490e0a32dc45682670f5101260558a3500923a441488a331ad1012651a8103146e28e405580511a4e32dc51d8a2b04ce1a14297814905fa129c3b184ef0f1e201452c825500ce28c451a8391044e129c17e8a39035e1f4c2508d5b094a124424c8049004a24040b2816104a1040e51d81030d8a170c2248a371492021452c8a34820713b4081417f9916177a081ca3108ca28d413e8b53183e28ac2248a3719de1ccc2d08103153e0e44587899300a208ac05f8085060e34646f68a390b8e1d8c3918729160205fc3c78557146a09f431485050c16187c16e8467182624422abc78f0e5228d41c88bd7097220f441289d31a4a0fe46808cbf1d5105fe32485c70ec60144581864102fe04442af8d4b0ace1efc3dd44658aae0c1c1848103089228dc0288a31035e11922e9c5d3155d1d4e13e82ed1cc91c267148e4d092e2a245158c271bd23a9a232ca35072208ac54f827d0b421ccc5808ab107161b9c68c87d30232176c3ac80df007e2da46828b5b01fa127c2628dcf1ce611945b84557946a09f4081844a894b273c617848c8893112451d44898e421c944a74449820609a651a813384fa13b43844103820628c451d8269147613b40558705146a040c1338a3b0b962cdc09986c5031b3754520413384ce28d43428649145604cc1b6827d147201442478b730ec613bc2528255142e0b9c176827d146208840d784491aea1f4c16984c5040a01cc734818c84d328dc2d0868504ce172c3998649145609a45078b5e84df16845e0426984de155a081c103146228d411b82690ea628dc51d84ed09aa0bf46f684888ea7281c2e587330b422d0c6bc8b5f073203545584103946228e451a8a3b0b9602ac0288a070e0a32dc3628bc709da08845b98763094a095408184ef082d040e3a9894f1a96040c6c1846716e628d413e87650ee22d0c1cc87688ee328dc17e836d094e343c3b84125824a28da3e9c22104051c664608bc6892f237424b47058d86196465b40ab8e2a02aa369ca370fae0db41298d0d11f90636518848d0256042469f818c8d1b37b424646339476376230cc7db0eb101861c8806114e1127617e84a70939018603080be81571c7c05545f380c61b4c1ac808706ba2f5c1838a37015a29040958ca30ac102ae38c80aa8ad731543108b9a891328ec2538c52815728ec27680ab0d1a08a4242c147146a0a4438240ab8e3a121451a8a3b0156128451840ab946a02ac114839100a22e84242868d146228d41c88a3b035e283c6e98a39092221e41de88c317f228dc65184888ac328dc2d0873318aa138c302862d0fa600fc02444a19bda37aa244ca4918a9121651a80ab072228ec346873300a228ac2a5896d1a521e5c2b0856b132212140b982950f5a1eac5e783591606)) (q (ReplayFast.packedGroup 6 0xdb42f340938442050408480931319010e51d80430c73158c51a45e784fa2d8a132c3a504c911ee0428638808728ec276804282ab28dc2d0879115661b52021ca350bce09ec51b8043145a11ec0aa8a3114761fc412483b1035e21ac1788a590932230e12f8ac28bcf010c516847b145205545188a351476177e5c3841682ab28ec2768a29146e16840218a2d08f6220c51d89cd146228d41c881af143600fc2ee8a1d0bbe1bec558885f01c2038c3558249076209ec24f8b7102aa39da23dca3b09da28d413e8043145a28c40d7899085e306bc582418d8bce0632021ca3b09da010a154c2f1170505f64b78a36808728ec23d89cd02560aa451d8a29146e220c5a78ba71976309c3eb8dfd10b21cf44548bbd0b42362c6588de11462322c7268e431802368451a8d4f05b20bbc66e817d187636740bf855f14ae17ac02188c31182317413b8a1d1a762a5c5c68da9194a1a1437689a1182a312461b8bae808728ec5a78a3102fa30ec09589cd05521f5c6fe8d8b146e216451488830fe228c46d08cb1174e32ec6f08e431c9a300416c8cdd146a0bbc6a780431a762f4c64c8a570bd6322c61388a9177a36740bf8a97171a36a465286850dda268460a8bdc82fb28d41c8827d044607fc52a804f0bbe2ac4582817d023230b465082dd09620bac5c041339d1204cc60a8da9134232943768684969f28ec543cc4314610aa61548a3a808728a439e863f0256261c1088e8f191a1f1c021496f8c5618a46cc42a989da0aa4409c30b0e93204c36742a9946e0aa4155c78914690aa64e68a31188e13b411181af03fe32c46f08de31c9a30047218c27191636846e38a3710b228a439e863f11522ef46c584331bfa28d4177827d1896112c5828c3b1b3a05fc4be8cdd16aa2a1c5a78d3b12da08443a48e8f0552323415587c711622ecc4b74b4f974e36746e38a2902d6295c5b68685169e36a45c68e8917bb312461b8269175f30ac5c2cbed1d492a1e1778a290e7a18fc2198c27146e216445485a11b162e9c235890f12da111c69d816b14ae2db43428b4f1b522e347448c49180a1f74739803f0f891b563088dd6862b28a439e860b0cbe0c5426445959452220c2e286d50b29273651d89139456311c51846859bfa1a123c4ca2911060ddc2768c4a8da7236c68446858d0a1b4c30685a30be61c243c487011c122a1a488c3a50c450a864e682a0844b117411287f68f5337843b488648f13387c3d447099c3a1ea2306ce250c19137e26f87088c6f24443c442a193ea0a8224dc49b1475158e2768e9c87a325ac31b412b947604ac5dc848a8777308c222856309190a86444896311a50a761d28a3504fa0e4422f804f173a1b44151829d05422da4682834503720eec1f283d112252b665cd8a2891f728dc4e88ad885a3308c66f42bd857a0b42095ca2f147613b451a812b147628e45d78a3b146e28c409581af146a0e4413e89251b16353c1778cb11bc22f8c61388b31c8625fc38b8a29161e088c515856914aa04f442c843318d228c451d812b035e28e447d8e25191631dc5f18c27116631fc6498cb11bc238e457e8c01146e28a451a827d07222c3c1118a2b0ad2295409e8cf11a9e168442c84b71b1637f41d2862f0c4601a4411846b121e2204426896d1c821bdc52e855f17da30545c24baf945a29fc0da49258fe22f5a0daca31145a06d45d746f78286338c3c9825b1c8d188631086e5960630ca095c12b1469189e5148733146e168437b87ff0c3a33ac3724433945628dc4b389d1121d04ae5188a3b035e28e451d827d072228c40958347821e12dc679822b18ca334a095c39104fa37845ee8c27116638dc3078afd145228ac39a82ef146e216451d8a39146212dc6c58e0b145a30ec454863b1b3a125c2fa8bb917e237f45178701074a16840d786e70c4618bc4878b3308d6208c557844712d625844b68a9d0c9a0ee469d8b070e2e04ac51881af04462e7c49284330c4d04ae712812b145235842328cb5068e2d8a095cdc7025622cc6f08e3715fa30ec6ce8497182732646a78bd297e32f745158a2d0c760e4413e8a290e6a28ec304ca370dce259c517816113a21824310890e97bb2ee451d8a39146212dc51b827d145e0e9461181af17d6188c317862d089632d430e4bb989da28ea30cca2911261862487ca370b4215e4191862a86d309f41b4890e975f28b45a686aa973f2bfc2b54b61984634c20b0ca2b0e7a2d82034ca39021e013c1a9806902c1267e4cf8a2c973714fc50d44df89be21925b0c64b16c12e1651c8e0b17092e261c88ba08423152c39e896d0c7e08425c2c7011b2e321c2f589970c1a168c2f98b091c3a2fcc5afcca516bb36846d44b4d95022aa45374a7780962e824cfcb0116451dd651b864f0ee91fce51b83a5096e18bc719412b9b4204aa058c13b087202c462d4775929a208a248cd7b1842291208eca290722259445684910e661eb43ba811d0b26267a252c1090fe5124632d87b112a104762528a2d04562b2c4a88a7718060424248839102392cbe2288a6892070a444814b05860e0c245808e8a95eb09241d68d2c956719cc3274a9f94b20e44031449b89d20eac24d4413825a09f402682d281bb385c70c840d177e104c06d80dc933f030455949919cde2f742254911886e09fc12782e7057124061768900808b) (ReplayFast.packedGroup 6 0x1ccc5e0827d088a39cc5a18399110609dc67f87f1145a261c6c18cc1046e1c5411180450f4203e40be41258256012451d8a2900861ccc50385cb035e01fc2768a3504fa158c6118a370b42220c3f88cff04ee30d40498117145a261c0928563146e308c1c88a29061218b41dd81d9155d049624c849319820494433860505510496660825116b504762228a290e66049413782b080ff04ac0218049140e22b408e8a2b0dc62614608864900fe28a439982a1147618e4436886102a90476518804302be194c516822b180601240958a351ab628ec4e7804f0cb211145038a290b961ccc13e83910a3e307c346811d0762092409288f9153231ac67f415f946228a4021804904461ccc0958a35064a111451d85cb04fa158c1c88a370b42220c3f88cff13a22f0455786d3069603647398d750989049668d812482b3172c2c9880919ed01260248a3a80cf28a4399861900cd04be07a811508ea2a3206bc793149a035c5904093860e0ec40494117939e147c346410983d6264c73840dd872229da049ccaf0c4d0126276829d146e13b402487f90e91012674f8a31145228dc2d08049145a13b40218093146a1e24225815f05ae28aa049c043012601245168a3101ba0564276838b044206bc0958a371452168439980fd146a312c3c4844b009e08c41b988ab0eb209dc1848307007e2c0468282030212298c2b7811708a229142588302812728c40248a2d052a024c06ec12b146a119c11084ed0ada0e44625844b05ba0c2418382a3160212946824093852a010c51b84ed04ae024c3fc85908127010c0248a2d177a368414a8ba7187a1ea46f08e4d146204ac51b88591b1638dc30784ed1b8e28a40498a29146e16840248a2d00861ccc1708723025e2c0c15588fa812737f404987270b861ca43b188791a7631d451a8d4f05de0e44625844b0e8a2a7c1188ab112fe0dcc18382d701ba33744cf8a2b184e2d547048d9d132e18342d185f30e122fcc5b68a5719322f4c26f8497031a2f32049ca2d052a28c40d78a3709da28d41c88c4b0f12112c0278a9f046211a41b988ab0eb20c1c01f8b691a0a2d6c049849f165d095e51485c704ae1d6415542e1946e274414a8a290b4213b4399812b146a0e443c48a591d1a23ec13b80850c522f1c3c842d78826318a024c4ed00920a761b682fd038f0d7c51a40fd8e321222024ca3709da28d413e80490ff2112a024ca3504fa010c5188a29146e168427680fd038e135402487890896057c31689cf1455012607e81c709aa28d413e80430256261c0248159146228a451b85a10ca613b439983910f12112c455875904ee057c18483070c5a08dc51581d9103618ac38a87a083b32cf411181af13a627441dd824f0766306402240fd89da010c51a827d0256261c0248159146228dc51485a10ca61ccc27788c10bc6297c3b98d351596122412a871f088e11b40ec839118961e2422583730eb209dc61a8309007e0af468282b51cd203f460d861e83b309f42368a31035e28a42d084ed0e662a0c111839118961e2422580d90eb230d4184803f077639cc15a8a2b008a377432f8ce5090607644f741c780862f1c2768a3506d209f409589870092056451881af146e28a42d086530e66088c1c88c4b0f12112c14e837311561d6413b8309010a00fc5ab80bf0be217bc070804b186a2d6c24f81c716e22e0428b82d713fa27dc4b742d78e56254c3a88619129a2abc73b429d978e09f40958a29093a18843b1869482b304ac51485c70b861d8c65f40499462010c0958a37145216844c384ed0e660a540ac8a3514b20e44625878908962a7c558808517ae0c1c24e82e10b8e1c7439182d70ec61a5460f8b0314560fe414e8c4d104a0124423869d0c3639c2170c391146e2ac414a84ed153e112c1838b01102e04646258373044634641188789071606bc4558759007e1f345b48d0516b603f424f82e1008a2dc408d8e76857b06bc616849506120c1c5ad8b011c55056614a8a31145228dc2d080430ca604ac4c384ed0e6628d41c8878908962f5c184830702b2171c2e1871d0ec60af434a8b0307f22094314861b19b61a6451583d316c22b5a0acc29509da010c51a839117ae28dc3c48a31035e04ac51485a10ca61ccc455875904ee095c0ac83bd118224fc4938763093e2f1c6068a49186a1cac04281c70ea21d3c4b74159808628c414a8a35146e1e2451485a10e6609dc3ac825702b21f3401f88ab09da112c183830907222f5c11181af0ca604ac4c384790e3e1c544ab8d33186a39cc02285050c52209412a83bb175a339451584831556197c0ec4479946e1d6412b87cd145200fc2d0873304ee22ac14a84ed17ae06bc329812b130e263439289fd13ee11e41fc8825109218a4422857a88f328dc3ac82570f9a28a42d0873304ee22ac329812b130e1eec3df87bd0ace14e42fb85650aa615fc32e87a30d26189435286a1129a18842c587a508f217b24c6c295146e1cac6998bc71ce60fe430b469589da04ac27189c905a228aa15ec2bd13261a5230bcaef00890566276839117ae28dc3c48a290b4204ac30b89d111f6123c0ac862a92df28a451b85a106ba2cfc1b985f114d2145c3ba47918c0a1882181ca290b421ccc3ac8c35007e0c0c24a42d7945228dc2d0812b0c2e2c0c16b88fa8dab172456c45e79452))) (q (q (ReplayFast.packedGroup 6 0x9f417783751476155c5168027130e28ac6138b131b6e30ec4028c8b1462368431f88a901ae28dc6c5885907a205f43d38dfd0ea604cc0338d23058636245038bbd1bca111c4b083bd157a05e464d8049177e388c24b8b0d1d0a2c1c66e80ff08ea12dc0938e0904aa06343148847109619344528a0d0aba03f20c6ca370fe221646c58da11a9e2f4c64c8a570bd6265c30685a30be61c245f98ca51b522e3454b86eb1752220c2d0882481ff309c64d8dfd146e1fc442c8d8b1a7628c451d81af1916368451588a90c46163c63b8085176a15dc6308d4f1b06045c54b84d50bd62e343168da901ea03fc65289ef0d0a04543768aa51342095460a8b3b031904ce2ab8a2d145618fc013898702fa1e9c51a87531bfa28c406b8a3710b2362c69d8df1184e2c4c6db8c3b100a322c6d088a9196230045838cdd177a326c0928c77176a05ac52b85eb038606043a98d3b1462368458681328387216469d8da1185604ce5f68132830307b40c0827d06ea155c5168e2305ce111c10f89fa82fb28d45188375147606bc1d58de502b2335431b814d1831035e1ba827d19ae28ea013ca31146a28ac2ab8a2d1472070c06b896d00ba1eb451d81af096e31bc51b89110c52064c5e784e30c0e0e9431785bd0e5a2b4c3e4866304263724013889c81af070c14a8a31146a28e41128375147606bc25b826517920e940aa8a3703b2188c3ca8219040e055c1858a3702aa33cc3a98375052a28e41128861069e379406880d702fa202c2d98a91049e2f1419c8822843f00f452941c3946228d451c8557145628b451d81af038625b402e80ab0fe6086e51b887f1b99070e51c8a31147606bc0e18a35044a155c5158a2d0c7e05540ec8a191b9a28c451c8cf304fa0dd425b8a07043e05f47428467172e388a0ecca39096e0e9424a849f04fa0dd456a8af30b7a2cb41fd83c9079e24820e1c189147228c45158557145a28ec0d784b7076a057c6e8849513a603020c4ca351b99057e5188a3506ea06bc51c84550522057c0be81890ad60c24120807115fd06365d48798831313ac5cf417d947212dc1d28b411cce04220afc30704922d920acc04b12ed019e2e785cd168a019a0aac3870882135c251412b8f5a292a060c96d00ba0302092cc8b146230ec5158c270092326c13940c1818228da08eca2b0c162eaa08bcd8b02d62a5c6c586330ecd04265a08cec818321fc749409392da0d9c4c384e080bb3a5451540499c8a30ec5168a2b184e22a464d8b24805328ec31c8a3b005213ac6488a31145e28d4514805d14561cf4516863f146e1e2401484eb04fe0e444928049075604ac4c385a1044606bc049814f029a18b424c8caf17fa11ac599890f1252030431483150de20f540148630818328ac0218a290e7a168409580b183d61f3c13b81090b2a181c4358b5708f6123a049c029075628dc13f8925145234b4048cb8704aa093c13b86170bb501260148a2914561cf451b878909d609fc1c88925075616844818795009234b415382550056209468e81b9146228a401483ab04fe13ac696824f072228b431f8789025601fe1118a55183201142ed85d50e3a15146a6405d946a28bc5188a37005213ac13f8391124a04ec3c48a290b4206bc22c8c431172086c105805d0b9622ac1d580b1093e10bc12a8ad5170212445348c711049017601484eb027606bc10d845904fe308c21e8d170f2a0efc50f849f170101260148af51451010e51488830da900a6517812b009228ec0218a071462017451586491a4e01fc51a827d00521b0c3628b7315ce111c0488253094e0bf41b6855b0bce1dfc58c8465082a342c26283b3076234046608a2d08ce1a340138188805328ec31c8a2900861ccc02e8a2b0092172c51d84ed146a09f451881af146e168423288830fe233fc13b803f186a00a45b4809309c618b42498ded16b5024e02e8a2b146a00a451480430092172c3998a3719fe1fc444185a104ee04ac51d8c3508ca14fc01f8649182e08a45038a3114b237b402782bd010a070c0ac86e50ec62dcc2778b011a95024609580430c9201245038b7315ce25841338a290b961ccc51b85a108ca220c3f88cff168614fc1cc88a1113e360c3ba8a2d0bde2ac2014ca290086012451b84650a7e0f442e5873319fe1fc44418649182e04ac5168091072228b43a8812b130e0fac5148733146e168413b82290c9233dc2c680851712031402885f10f821dd422984c912c21a9401440918ec6019e4e48d8280bb0124021805d1462019c3298a2d146a09f41b6890104a628ec4e786590cb62cdc6018a071452172c1108d5b023a1eb444388770732013c28f868d1a32315a033c653145a28d432d8a3b00ce2f1c277811680cf28a43298a2d146a09f432c865b166e28ec2e5811709da024a02ec12b009228ec5148043140e28c42e581af00fe111409286c30d8a2dcc5738a3504fa030412984a705fa0db4033890113c6269408e803f01f22eb4232832b11a22a945ad8ea1130e024402e8a2d044219d2060ca31024a28d413e812b0086012450386c30d8a2dcc573807f088a28ec51485cb0e6628dc2d08cff17822d0c30c839902aa08ac224804f022e03041d8824909520ac417482eb1bba263c06141559462049451a8043009228a451b85cb0256281c36186c516e62b9c30c84650b42) (ReplayFast.packedGroup 6 0x354427dcd3d09c309ac27084fb1a0615d468944fb8fd63482270c7e71a5d09ae26f826b09c233244198cd889c31fb467344df996624da26bc4d71c7e1f9471a44d78eb63922269c13b05f107364e089c7138607341f1446192ae1182268c4d9010601ba238c9c108e1133e51889df13c2071451c44cd8356088c278814d0405104e20084128997277c51c89e10d0228c2263c96113022552252c2290ea9128e02d805301910fb61f68a38893f1bd451740b7816e28a224dc5d91451099e0428266864f0c9c51b432f865e28da05dc0bb145102e605c8a2887df0fbc51c43f387e628e2094c505025111ce28b847282df05bc515416982d228aa032c4fd00c90b6e16d8a34879336cc1e48db4893328bc2d089c30c261bca0b3c16714550dee1bd887f06b9125635f862889270ebc246449190ae216c523436986d23982244c3691cbd120e22e844d148911ee3be882688f309c41b8836083531ac40d484c9106d0fd649a893b13590ca61298328839b094c51b406b946207343f183f500d61e4a23ac9bd1372291a059c5970b32164c51b8a2906e202ca238c9c3138e28dc12983da88df093c1ff83de85f308240fd42df85be28d20c3cd6305f235920c1ca2f13821f8204eca2d030602740c3446d93e225ac4a844698df228ba202ce17080a3862232c81d146d116664e8c9f0e1a28ba228c9ab15c226ca224c9511592256221dc9df117e26aa218c9bf115e26d220ac431087629121cfc035017909e60d5814d09e20e7a0e2c10d038906363f487ef09910606288818d030209e211cc843047220e2209c0f906150fae20080f907bd0f862f785f1148d0f4e35e86b9148d0f3e35d86c1148d0da672d8e5d06d2271451b43c990aa214426443bf8f56232c4a843bd945619f4341866687772a040fd43078446032211cc239060d0ed611086de876708ac0644359900e20441ac432d865a28da1cec6491402255a196c32d151e0cba1cdc95515d6254a1c3c6a10d4a291a1b4ce5b095e3972195c80f06550d3e2e285d6869718fc4ad432b901a123a192c9d713ba291a185c3df151e0f82184c84115ca20ea183c46f09910c0e50487ad12a50b8628c84d28517089c10040ef87b60f8c07783ff09890a16145828485bb138c36486070c010b5e36482c3938626b215ec9f3137a25e450842a99386271c19442a1918e2324247429d913e22845234285850a12320e7c0cd019e13120e5ca31039e29d40e542518b4209441ba8a2884ef020c518427185fe0bec246426f850e15f2135c57319e9099e51385ac84cb288c2d342518b4a168412842579386168437e4251945200f4059423f91962334247423d945619b433587db055e153211dc9ff129d058e0b1866c800f1e6c00340038bfe000a11cc5b5000d08de2c480028017161400140098012143c00542338012143400542318012142c005421f8012142400541d98a0600220e1c4fb0011063626880088303133c004417d899a00220b2c4cb001105462638008826711c4004412f873a0022095c39b001100161388004824709ac0024001847e0002090c23d0001047e11d8008820708e400440ff8466002207ec1230009026e08f8004812b026c002405f812a001202dc05f0009015602d800480a70154002402980a60012011c0050046001a010c0050042001a00fc005003e001a013ca2f00522ee45188027147602be0338307061208246394067946a05e2013ca2b0aae28b431f8027146228ec0d7806719f629cc5714067946228ec0d780270a0a155c5168a2b0c7e019c4c38cdb0f8208a40288ddb0fa215e42238a3504fa388c742406786ea28c451d81af004e14142ab8a2d145618fc51c84b7146a09f4112826500ce30b40578155074a28dc398830b088e076431187c5040e00f409085d30a7502be13e83751456182c2ab8093945a1a7c282863f023a15e42ac803d0426040c4fd406782aa28e41128a1903b1009e51a85571462009c03380af1b9a28b4515896d00ba28ec0d789870c7e04ac48d886310ea21a443783bd17f228dc0608629157632bc31a8a3d069e02142d58a15012601442a18d2a815f28c451d81af146a0a4422c80af06d60eac24f8903117210bc53340af946228d451d84590522155c5168a2b00ce25b402e81af004e1eb40578a35052228ec06bc37119ad02be51b80c10fe20d9c43f89d3157622c424d8a3d093e0c24183834f15fe0e7c45c842f04460b0c5038bd9165205941068b170ec632243234067946a37340338a3504fa0dd45188a3b035e155c5168027130e3684515863f15b621b43db87b510c221cc433817d0fae035c51a8a2b0aae28b4013817d0fae019c433887310c21ed43db886d15b609f41ba8a31147606bc6d0863f13ca126417e8309146e362c42c8bbd0446376c05782c3178e332c39585971492037441a8b5b02a1035e06b8859177a379453e822302f2362c6ed8309015e0b0c5e38ccb0e56162c5248b83010a2e2406e86a3030201443168b5b0d2e3a145bb812f0f49035e51d8a370b060bf42538c1d16d634cc59a40af9bfa34ec6f882ef1a9e25fc66e8a2b184e2c4c6db8c3b100a28b44548c9b092e2f4c64c8a570bd62af451d8c8b146232c4566812518ee2a5c5da8b8d1b52329434286ed134230546248bed175230940574067946a373469d8df1146a)) (q (ReplayFast.packedGroup 6 0x29ac56284df1b9506a65be81a88f3728dc4e187808f232b3c4da47838a1a1e4c1854603945e168430147758a9628aa3b7c9c30fea26ba383c7fd05851aa650288071355102e399872a8813102420584c48c371c1c51742f3945a186c3548698830f358c6b2818705e51db64868ab511a91d9e35086a505391d8e42688e88bb3176451c4737811e237a07dc0fb0e6e1a840b1475b8eb226da171ca3505c6298416f47598d921b2c247418d9ac606346b2472588ce10644ab466b902226aa274ca2f0d8e270c2d080fb19890cbe27482fd0b05048e08d8123065d04de09b8005065d197641c8add10751816438829506b5180e51789c30e7a1b245b743bb841207f61dd81fc8af7259c2bd4415882a1812035c06b1471159e30185668c6f180c32e45678c6e159a323c6371c0517ee2fd8395872a191a0b1c54d02c5140e4df85028cbf2ca411381fc8b9b10dc2e6450993861422125c28d05f6092a313c4f70cbd16c625b866a8b1328c44ef84bd0c4d083e104820f0b121992203c3a704950a3e1478724880b385c70c8405080d0df61be85b08e432c7c09e872103f109964f5826480f727ac510807a8eab1ddc41446f58f5a2dc437a47158e2a28c23a6c6cb0d922dca3a4c9df13691cfe4e189b08e4f1b1c4d64183945e168439e81828e4b0edc44c42d7919a0b5a38fc8b5137e26d21b1c38f09ce0d8a38cc2eb05711c5611181ca8e230f741f180fb088e1992386c91d0cb90bde3b78a3885eb0bd417b8a44867f0cfc42c8a368dfb36ec37cc64716951bd63dc82b915aa28d224acc4f18a22a5424a433f9b660cfc6da46f39396234a17bcd6305ee359217acd651ac60bd451a42f785ee28d2376cdfd1bfd1af651681470d791ba61b68a3681d7261c295894e81cf293407380eb0f251b966498ca68aeb2c2431b85748dc7109c4ea46df93862ab236bc23f0f6a1db236ac1d709891b4e123827b113110c64ef84308d8b091c15d463d8c7a14fc2964407880e2912130c2610dad1b0e15a8a8b05651a1615086848d8318dc70046bd88b615ba35dc38d07411026204890b14711ade515843d0d6d1ae636389c3136d1ade01c81668d3b270c3ff437986f21a5a34ac253024d0d2e3d6834a8d031a04517468393be1a0a342c9df136d1a0e51c862f14611a0636381828ceb277c19589b68cdb0dc4180835e8cd712f440389b082d3059c076816882030404479426184c228d2333c2710b05197e276829a8be7223c44d8a468b7f28dc4e18aae8a5315c461d8a290a522ea44518a2d0ec2178c2df45358ae230f45168a2b18522a2429a8c4518b1135e42e84d683532b142b88a6b035113ee2b88ac509f509ae5628a6b0ae209aa2b6c85d0ad90da642e83688a73217429c45678be6159a32ec5f31329191e2f98df68c6f17cc6fc46359136234a318c5c30b8e08fa317c10d11e5189e51c810f11ad1896025848c8c472004401848e8c430984421461985da00d415b446188c2255c578461789ee280437d432d946e0dc4196461389e209ba281c503091e1ddc471460d916a27fc4da460585662b52300ca2d0442043c0c541b18d8e28c40d88221040117fe6b682ee8bdb21747088537133a14e438880898dd2146404485ec8bef25b42bd440b9216102c51c45f39be6233c6fa45ed9cf615422f5c2270b1d179e09c8ab68bcb04ec02045e3915230a22ecc45507d90c6e18d831311dd118e231845712a5175e0a3814912a1174e231845712b1001e00388fe8ba30dc41b245318a62168419745cf88ae10b21a5c96d069517362228447145614f41cd424b84962262003c00711ed16f6104813b03f90bce17984c480df020c03745b580ea13422c2c2210b090a26144828314dd16ce7068e1a8b63110427f42e1949a12ac17044ff895a13fa2d6cd951b5236ea2d5c03d0a9623ba2c4c2090b1228ba294c5b1007a14a212bc73d04ad16a670b89231c31169e05b803b11dd16962bf87968b3312f425b858a8b2b28ac30586b711a909d613a86928b2325b44a8458f841204b40fe458d989e1ab462844bd93be12f451c458b93622bac4d7427584ea1a622c4c611145501e603c85a111dd161e1138585828e07e22c1c37106b515fe4b0896b148d15ee29e89508aeb38045284339867213121fdc3fb147115ce63f8c92889f167c41443fb87f6113c473450f8e6a280a0b7ca2b02d229b40b7450d87520e9c246450b946e1df415e44af895e129c4d84493920e2424264414b850e052a116c3ad0925087610e822d1489142651b84af146e09c41b68328853726fc45a89ac829700bc0a588ea85330a6414d848c8a0722ec45e848e857b28dc43f87808177221428d873f057902d651480bb14ca02d20d4c1a91aa513ee2f28c8e89c331ec64a44df84d6143c6dc426b84d614346d3426b84d6142c6c9426b84d614246c0426b84d6140c6b5426b835213ec6aa41a989be06a42e8826b1a0d137e2708d4083531e0c2c384df199901be26c8075035a01ba0d3c6ad034e06a227cca0b0e99130e50585a880fb130c03e434389f20d0a1b4c7df06d114e63ef85388adb250c29c45679bf6381a2b2cdaf1b8915766d88dc28aaf361c6cf45519cea15422a9ce751cf10da672c83688a73395c1b444899caa122228cce530911135e71384d68a1f368c286cd8f0a1735f4284cd670a07) (ReplayFast.packedGroup 6 0x355a1e5c3cb0a9d10966278c51163614041bc4421898a187c47440899612022220fc7590e0d106613e8b8115aa0ada1edc02f00550da643f87ad10ed06a60d487b305dd0c4e45f8a0113be1ae2102c84b15ed04be4ff8706824f270c3934003800604bc515841f0832108c2108a2f0c06168439e81270c62171c3408623040a2d4c51a4305963e2dd40fc41278eba04bc51584210fea28e445f8a2f13861cf420f8419084a277c5ba81f9163e060c24c8127135d081651789c30e7a280436389ad093211f41ed40038006220c294416794560e1c2d24003825e28ac36e8003163e1fd40978a2b083e106451781830932270c1ed847f0b16277c0b3412788fe0f6a001c12f14561b7409387f5025e28ac20f8419084610942108467145e16844e188b7145a18fc3ae8a39123222fc4ef892f09f60c6418983db16c62ecc24c85e10f9e1bc4001836883f728ac31f89671715049e3fa812f1456106421184250842119c09388b7145a07ec51785a113861d7451c8919117e277c49789b513fe160c1b68b6311f907ee0978a2b084a1084109873503f5049e3fa812f1456107c20c8423084a108423388b7145a18fc51785a10e7a270c3ae8a39123222fc4ef892f09f6129c1ed8bb309321f3c35786f1000613242808305024e0dfc102451986da1a5227dca2b0c7e28e451785a112ce18444568b150ab21bc43ff800316c6153454e8375060a293a25ec703148d10a661d8a2d097e10a2244c219040510ae2d0842a86d30c1426441d986d212240ec44298d66178c47243cb9a9e28d46a28d570bfd0de635686b109910ad61e5837884df12f425b89b483c73274653412f825e078c15a87f504de28d21c9c945129626b215ac9c3145d09be2128421083e108c20c804114722c7c4ef858a840b1c6c01f8a4e825f04bc2108a3f16e9078e210812f122907662fc8555150904fe28c8554825f106420f84e9027e04bc3fa85c30b8e280451786c70d0a059a09fc9d3137e0f6a097ca2f025e1fd439986c70832107c2d0839313861ffc449813f04121b643bc8847105104fe09f87330d8e2804212842114621e1c0d7843b02cf28e43ae413f93861b1c214412f945e168439986c7138613a420f841902ce04bc51785a10e661b1c4e1841f0832108c44187fd072613ec3ff412f87261ffc3fa842308321ccc2d082b50d8e270c500841f084a108427d8381056200c40f1820b040a0d741ad81d9025e04fc45a826f136e1a0c31644fb942623f4387803f06da0ac20b3ca2f0b421ccc36389c309d2106421187ff02ce270c2d086c70e661ffc20c8423084a220c27d86611436284a0b3c2b51426059c3308a1b0a530e042944167884a10642748167054614a62118421069110a6500841f0832108c2128421128e194c32d8659145a19d421444fb82ce1adc5f44395980e2fec5ca839489e730242f644cf972a2fec29444c3980e155a0d4cb9517f606a2260cb9517f613ea135cc0717f62e545be826a897f2e5458844b5972a16da249cbfb12e110ae4498a24856b0ae41c08a1317d20ad2044cc090a720222214c5cf14710e7653789a286871ff414d434197f62e54588876115a22c2a198c8bf112903de515803901ed0c26223895084df2704393426795260aba121c4c50c3e090c15b40f7945603dc132c44502cd074e4b288b512a1072630f89fa82a3152426440ad8ffa1cfa054c39104462854025848d14de133a051c1110e8223d41f8408d92da0e7202dc391010d002e0568b50800f016c26240039472000c51b800b014610ac5188b1f085208bc3c687f504ce210c41e8821153616bc1cc80851452130c13286c7082a2cfc57180a9000d000e51c80a30f1a10ac1b680031022210c20a8399000f0d7474f400381460db451c800b045e07b43c687130926245c1378987000e12d4001842b14622c7c288808d09ee071a046c25306da044451c8987146a26d413e83630fea203419583610a5615d41cc838912ae0c2422380850ab60ae404684ab095a2b5410c81d30f3d0236198808d07b2131404d81c902a212fc1a083430981074e0e881d3098912d651c878d014610ac17e89a906da28d4421827d07320d82137c0a314721e34258842b04de204417e8843136a0e64279808684df13c4051826e89630a4451a4477806e0bb4361400b8856002c51c441589ee13b44da42379b7e08da11cc6c11c1d05b62dc8cab1979028e0518a2e81d70dfc3d4400b8f1a002a051c807085228e436580a30eb21e2c36b40a393fe28e451a816d0d8e1b2c403842b14622c7c214822f0a2207b411a89b501d61e34389883d0472124c48b808507320eac21b87a1086e0eac13f84eb15c6081c1068b3f01a6073c05180a9014212d42588477082a0f8c129875e8f4328a43d08057094e0f8a3d4c035057503ae51c80eb130e2dcc00180068f4328dc2d087a08f4f094c1ec47a5825a08240d841dd83ba31dc64f8c7f0dc9161627885848f472e545de8abd0b6d099e133883c8dd3204440387f50dd20d822bac7b101d5119651b88930b42119211bcb6d0ae9002e11b800b10791e8651b846515be20823afca3710fe1d7a2b8c4d9091d015e12a82530ae100ce01d8057056900a60198029056919462e486508f2303f426246df8f2226aa2b8c6df146d137e51b85a10f350e565be83950ae2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x313c64e8c9f02861c2c0d341d38f5a074a171c7bf1471008e12682b6804300840118a3504fe187c12d845505c51b5e138836d16b10546515815114a51b3e3fa866d146d0d2614a87ad0691001e07880068d8709f436145c7900e20ca20fc7b50f6e107a266c63f117e261c4ab43bb82720eea1acc8b506b112c635f810509890f8e53786d686b327043a340ed81da28e427886f30961080e143811a826310f4142813081db12c407684eb07c628d2076c8bf09e228c407684cd0276088410181ad053228bc394883306b21b3a076c4f10e461ca41048a290b8e170c0768a370e2628d241cc19101f205c205cca29016e02e401e820e876b2c041da483393be1d2456789aa904f08ac027818e902b0cac21d41318262173a214c9e908511fb62338455158d0bce31d88a705e62f421e9c3d314551c9651b88930e49166e2cd8c7c822b28e4518810713de04541f8476b8ed61fb2102c205146d15462a88a3686271fd4189474793662b944d644118e8e104231ac9bd0c690ce619c8db28ff31fe410a417b822205ec34b4601945a04b430047a7902a2902238c9d3138611c451b8aa30f4d208612a879a88eb11d44d8481d851a0a4c537828d14e22cf4079481b92da18fc1cd4809916a1fea01bc037101117f62fe8dbb1b7a21646c689a0902f0f1c1e18b6290130bb44fd47918a0a0f22376c46712ad10a621484988d7f062c02987908b071d1c46943f794720fdc53a83f287c70eac519422d845a28ca0ccc19903150cfe35f8796867336d419f8338864313c42c1431f94de22e2074c31f06420f8a073c0e701d203943c9456f94561cf458a4439874613c414884388a4b04dc09183f289e7088c53781f880a7062c029856e8863073c0eb8b1685b70dc45ed4217946a117c02782db174508562928b9280fb085403e82168113393c044864708621bb427945918c9216423fdc96508911fe65fa88a91725126661d8a2d1456309c45484988fe7213c4298a468fdf261c45f834a8fdb33f45a440c9958603223f5c22b17491a7634e8a2e8fd3131430f825b05c5169648282b113d6169216dca9305b51f9e514837f163914964a48a2d187a311429247e58d4e067c51647e1852a1eb404347df92ce25423edc9eb00ea2bda0f1c89303c51f5e62f8c66881f322c20747d1977a2af425f47cd93fe201c21d42f9963e1b1c17c47c1809e089c1c880c28f7f277c35447bd963e2eec51844ff94de2eea221c44309fd0bf617e866a8f77088c5378a3e8e270a4438940899c16022451c45e5887a179221cc4390bc91d861488a0119d228bc3b088cf0fea049a3dcca291126152c2ea476188b610dc08d42a18a961e5a076c2a10ec1029660a89a0813302941ee80ed0132063a052c0f1014a063a3d9c9ad136a2c7c2c4427784ee1f8a3d7c25d099510464ba84108f530bac40f42e584b60b9c17247a384b60fba3d0c9d5031d1e364e1872c87a721241e9478b84b61312383c6c7140a1c1a3c2c6c70e87270c3a1476193be11423afca4d07e5046e0a384f108590016002811a87a72114314854907a5046e08d83ee8e7f1b1c39f44318fea10c23aec1d115a916ce51c8e0b0e0216ca35ac6b50c9d14962928ad117e90e8606983a08e9704140c743d387a61e5a361c38f06b9066e0cd8128813b0274361414b84c220e2026c04d02951d0e4d88ae91359037e0668b7880672f345e580df168e00cc2f6452f9402232c466852e8e8328a45d487a288cb2b7423247279ae2130a390c2270e411a565e786948e4b2cac3bc8a9a8d2b25641cd8655047d154644984de8a2b14542a846038f5a281c4a945ed8bda2f322fccc670be9167e01c8694840b167c10245b99b7a17f20c6c5b90319113e425844e8b3b2f341f08bca83c71674425882883bb07740f145c1841204b430145758c5a0d920eecc8b146215d40ee8bb68a0314046274379989e0de462840898c8e383c3808e1d133a02222a9c5c112f514562fc855289871454261471b8a2a366a388c65b0e210c1636383048e27172c02d470f835e2f7a381c23517611bce1d181310872173a36ec2130e9508561098214885710ac51b46518f5e194236cc4470e49058e5d9816284970e9c12542379b5608da297c52f179e254a062cb1701891b5e1048c3885e728b43a782f28d87073c0614411912e1bca207c785126100ce208840f098900a60148033018d1ae66cb8b5c8cbb0dc4138835e897b1f6c3e6839a88b3327464f84590979097e12f865c8d6f1acc270453593e226ec4da44d78eb21dba0ecce1b1612135c0ec45238a6a148a358c23f0bc11ab646783a50bc103de5158209026a03da34ac3750575070e0e1816514891a161b683608d031234537862e8c6b27c44b487430c6914b6028852c8ceb11141ba803904fa0fac30f82ba85a720fc169466187d613120eec6b30a22077458d465b87c629b41ee465993a60f8a301c227040517fe01c844506ea20fc15d45ed979629a22f0ca01024d0b0e27b84ed058516e628281868aeb322c6538bb70aea2cc22dbc931125630aa2d7c6471c1d169601f88fc8aeb29e43594557985228ac5168c3d151212622aac44707350996515803904c903a607480e68a9f0a4c2f3454d8a5621e2204ce1708123862294c0390a7514060d38c5089f7270c36589ac89331fec359447f9a8a) (ReplayFast.packedGroup 6 0x2cf451b847100e201e415e82550ce9044e6138c77162614cc0898c8312e631e46008afd11650a1623386c708de2ca45de8445141a1a3c14242b789e204c2142cc3b0a8e14844a48db71c0a1182098c18901da002c1408d3b050a04c4613843d050234ec00580ed050a233c31d86c7140a22fc46688cb12da28e45948a0d0d1e180c0a38287056d10f621e88b28263082409685eb0b8206c4502863b025a082446788bf119a232c4b68a390cbe28343478a310c0606ac0d68130850b03b4467800b050234ec24c85871876151c07688cf0016082409d82f909a618ec3988a05177a14844a48db71c0a321457e85f50fae133c2e58787146206ac0d68285117e28e45f38a3489a7002c269458795d622fc46688cb0f5a28d440d844508ce11bc269c43d1b6e378224ccc3b0a8e309c5898db71c0a2ef4290846088df28e43638b29141a0e441148a3101be2c9c40386e3098a1e4c6798b41039a27944d8446189320e761ce85f50fad10f630d834b996205a20b6c499190a2bf45ea85f881db05b40c489ff001631dc0b682811a760cc40768b1f0d8e134c2c38cb10c36309c6418885162610f2076c49308de2ef429089490a66320c4b984610b7a25246db80ed069516f657e85f9066204ec1048039086e31dc63f8a310e1e22e438381ab035a28dc142837f04a60aec6458c93194e309451a446f892632c430d8c8312e631e46008a3115fa088c2de8c271165118663b8493177a14844a48533190625cc4548c27003a2bf42fa8c6718be1acc24c87410b960d2e506868f069505b600582811a7605b42788330887b36dc5bd43318c7e0d0a0b6c43d196231dc00582811a760dd427884f7146a18fc4b6839104fa0cc44a883bf08c20d8451c87b10eb2204467882c3090228dc5188c8b044601ac02588670da2320c4428c25192e05b463c406b94620bec17f8a3904e21434537806a887b002c1408d3b0d8e07dc0fa81ef140210f4005863b050234ec2788342887b0dd474f84f1011a2fbc51a846714720f6c5ed83910dd233c41618481146228dc17f82710a1a01ae086806a868725b40e9c9ff0f5a2542005c00b10b906ee46788b508dd002e0058cb118522c4c72141699c0a32145bd400b94621b1c515820900720a0469d8a351bca308c50086f90c26002c0e9813b087a1c3c13f8343117205a451b8a6f0c3e0dfc362400b9456308c6f28c29162614cc5de8521172632147028223041200e422286d7027609fc45c8afd02d231dc0d68a6f0bea187c63f822d0492319c3eb81bb0576002c26746d781ee28046f28a2b050234ec32983311472201c611820900720dd413e86d7146e1ab443f8079104219d2309c2811a7628d46f2861283a7194c0e9461383ee280451582090c251be651a8a01145608246e681f70c2713c43298331147228d413e8a2b007211140b4880b0c3e093c2cf439d990a320441842818502384a159c0cd00ee02f2140ca3504fa30a44f489490a66044c7108c27146a1fe41598761146e0a041ce8c2714621c3c37c8a2e873b184c27882fb073a28c237ccc27025a082451a81b1007237943e68a39088a20e41c88cd2856727a44a48533022638543fc8c290c92309c4f489490a66044c10a8a3118ee320c4b98c75111e0dd45008039146a30941c886f91472111419882b2911f32ac5bf47f993d2252429981131962154c3fc488582261fe64428972850337840068281111e2d9c61d8c7510ce31144f487f9112b321457e488f90ce044c140800d12e632146f0888f1bc2219c0898973190a279c741488f94562d9c6db48678a66151c58988671875221663b8c8290eb28e41d186e290e32dcc4ad469d945e168434e442388ce108c1cd476d8eda28aa3bac65b0eea1c42064c0c71461030e06183990191121e1b0848706b921be14a82db14690ca651b837f065120de5a38c37106e1f72436ca2d08be043c591822b009e34422bec23f025d0c1e0e783068a0f004c00682710af9117622e850690cf279c6134863946e1fd42df485d93d22e4a42dcac311e1186e2998de0868728141a144f58b4613d428a4235846a186a35eca2d009e1af2272c22308aa0e5c25d84e48fdf27fc3f744d194de134242bc7f50e7d071651884b7038921561dd87ba90a709543c0427793ca09da2dac2230b6a04e410045b58446080409a8b3d04e216d2145c12d05152146454863f17ea0cc451a8c4514720e446b78c3a8903279424089aa909f2bfc5f346f982862f9466945ad8df229742d644298852247a3c8c7910671133e5de8a29157a133a391c7231b651b96222864914551b8e51c825b07fe0fda0eec1dd169105d60ba86e2837706ec6458c9d0dc9212e3fa826e90830ea4080483f94e20b6a41ec07511e120ee45f8bee8ff7277c3fa89b68fe704ec1828a2e8da7325c65542a192da0a820cac7ad0ff5011e0238195031d090e01c8242883709c43694309919e106c18442df8c3e096c16f47bf979e2542011c2e700451ca65e788088e471fcc6da47139372275c2c546b580a613122e7c1630561040607a8100856f10dc2e7405580aa0ada253c9d3094e1d1a216c37f00722692193ca3709560cec1934003886e000c216459b91b231dc48f89e9003a317c5178c0f0b36050c5988511034519ce33986b48e1722fc3a446f39462043c03541a798a2)) (q (ReplayFast.packedGroup 6 0x15b636089988acb36b46e045579b56159229cce3b12e5136e727856c85c3393c29c413f9c9e04fa10fc21f05c10b4e00682d281ab035451b427384e628ba171c3ab05c511c66af8a2c865f17143d3409f865e28aa03dc09f00f50b9613e82e482d300440b44383938211c214bc4db0705009614b802485e70bcc51c41b3836628c2101c5330405152627b86048a6722cc6f4414b8296239a293c52714021b1c299831313be22fc51b866b0a8f0dc451a8bdb04f914ee51b88cf0a1a129c17f8d148a6728c42938a351cfe1fac29886c7140228d41c88ab1146237b451c810f045628dc1b8824b160214ca150c2a1145514c63fa85308a6709f46258e2d1cfa0b940fa85331832073a037c2ff00dd14ce46785210a1a0bf403745319472280442b86ad13ca0d4a026c3a30099087651c810f07e20ff422f83fb05d20bb410e82848a4701e4429414b93ca052c1fb43278c3e2b5403b83268a430e9c2868a6f04ed05b622f812d009e0e445188ded10da043c40e882719c205b221ec27d0d0910d6134843c870710d425683831a3d085671d897318ee085228fc75d0c3d0996740826489c30a0c01c8445049214ea269ce871031007664f801d1939048609084ca89271b1c249442d80720dfc129842d1526302a061cb170185134663287a0899f021452444cd93be1dba261c9c30fea20a2258c6b71cd912666228e62892728041ac405989560f6202ac05900a9119651b889304aa1194557449197c209920beca370fea05f2243c64912da28044a9446f85fe34c2230cdb3067a36d2139cc8b04e628c222bc8dd0d6d114649c894084e731dc2b98272887b2ef46a38c7718fe324c517859b18c230dc615442b886e111c3728950884720044df8754884331dc63f882a883728c4040841a883f28e422a887485c7233c1d182e282fb1e3451b416582ca05f432d42b780a20ada20dc73716a10fbe446882287cb2fb469b8c48876f0ddc1b68780876707ac5da8b470a010b9622f804f07220b920c3c18714690ebe7408234823328e4200810707dd022e12d842080fb020c02781cf076501ee045811900fa01ea1a5c04b019504de0258a14804b053c012412f963e06bc0978a2e824704dc09183ee867f00d462082ae865f152419f419989e228bc0cc84ed0c8a192c45f84f7065620ca190c2950f5a0d8216ec87b10ed066651a8391146213dc45f896d099a28b41a183bf12a20a543d8832f146e277c1a58a290a9628d41908a2f0eb21cf411084ed102a05cc16e860703310e760cf818486970dc41b0848710221b7c5174199822219bc09681988683170c47e432f89ee25b41df88bf12a21ec44ab8a2f09da22fc27b87590586114431188ed05b90c86233845b12ad0bce1db825d0bb10ade0278692838b28b411386bc836706cc0e242a589222a7214fca370efa2744232842a8517124c71742858de628e2132cd730e3508d66b984c2845b35c438d42158a8e320a101c8d909c107ae46c891e83230bcc5164177958228d20bac4b1145905be00684d082db05dc0ba4169802e106a0a9cc7d195904c631d874f0e5e1caa08dc7ad10dd044e27887f282030ebc0a6810081db2b6c20f409d900e1b3a04ac295084502364b589f51112160a00ec1eb0469002e046800b145a007446788bf1472013621b845704050076005809502260074005809c803b0234278828700160a0469d809513d228044b68a2d026228dc00e8131146e13c41438a2d08ce10dc08d83a3075e0eac51c8a35009a03b4333401d92b61eb451a83210a0e0cbc336804d05f608b400e4131945a03de3b08a34812b002c61e85470a46321470280950016148c62f89e90aad025657e85f8811b002c61e854713d20854702839d001630f40468ba9145a2af45de8340811b002c61e8547145a0a0469d808d0d8e322c4428cb118f2300444a85230e7a054c0a4812d0d5e1b6c63b8c9f19061b4a046c00b145a0234515851f06ea00e4104812d02621ccc51880f702de09940c88bb309d228dc138806f04a617fc68789d30ffe27ac29880bd012a2ffa0a9c547112a322c51881b118ee08246418c27192e2c4c6558c451a6e2fd2098cc3d0a8e148c1a5408d811a002c089c649013b32c461e8547013902360058c3d0a8e0234658809d977a148410a8168811b0a0469d896d0e7a152c0058a2d044e023446788bf146a28e45168391009e117c3e0809d0dc628c204eca2d039e0274082812d030a1f943cb408d940228b41a1808d0b2228d423382950722013c6e68dcf03ee0272079c0790f3503b650285c6803b09f4278801d140220cc51c83a3109d007665889490a660a12005c2811a7603b44678131117e22d451a8e9f06ea044c5ed881100161b1c0fb81f503de27a44a485331462322c442801d146a0f6c363837517b620441c88a3901e611e451b89c30b322d046f28a35072219d4127879c803b309c0a9801d02d9054e51c8cf1146a0e44027845f173a1b4437982a5053e16641f28658801728c400582b71d3e03b44f48cb1129214cc142853319620a0469d8a3515d60824611815302d10a16613801d02d1054e6db885114de0a2a089c0ed056e22fc51c82811a76002c09888b5146a25b446588cd15d618fc467830306aa0a146588a310226308c2228209007209041ba8223100e29bc10085b502a6) (ReplayFast.packedGroup 6 0x6640038063002228c427b8bbb0fea270c51c81211469066642587470f6613ec16b8b1f0b0a319451a845f0dc60d4c35f875302d325b45e78448824301842b0845f033d039e407880d179e17da061c1ab1775004651c806300c2001c5188221021e00444ff88070dbe279406181ab183207e4632835706a2334a061ca37147205a2008c00700c628c41108a39021e01845158a3704a60dc400880c3147228dc0908a391462043c4f2800700c6088451b825301ce06ac3418c6503f2137451a8a39021e09f41f8821d06a60f3407540c38dbe0c04407880d0a7a071c0d58c1913b207e41008bb309ce13741098207146a117c171843d0712066452682d507e211c40c784b30185071e51b816981ce04860b48a348023001c0318a31146e13dc5dd80110356039e73e8a34802f27fc40386de8023004400b82830ccd018e030814500c60b0c51c80e680e305040e3406380c20a246458a3110b21fd44e18da100c6002c69d8007028e38940a28a7b184e2c4c6588dc7146a0bbc13e87531a9e25fc0f088bf116a2bac51c8e0b1bfa1c0422f819f050a1b8c25d8b0d0242079426e80711b161c5c4c4870d132e136c28a813f1612387411c8b6d14ae32645e98c010da631dc71c4121946a078445f8a3908be22d46fe8d4f00c61d4c0a281410cba362c09041e1946a0a243fa89c303c2277c20a8dcc83c3353c0318a350ea609f41ba800700c20a2451887f51386051453d8141029228ac51c845f033e0a144f284bb109612cc20a86170cba28641068d8b15aa04844fd8dfd007a259c1074121984e2c4c0038061051228c451c87011c16018c1ba8dc710b21fd44e18da1001634ec0a38e25028a32c409081e1041a081c25d84b305ea25fc38b89890e1a164411c8b6d14ae32645e98c01116639320f0ca31028a29ec09081e105090a2614482db14690cf645a83590e9a1f7a16dc061058605040a28a37147205a43468a308587201c4ff88bf10650a2651b8145028209c4101ca3503e30e4421e419994720fb41fb4063945625b40a480630f5a051c4ff8ae714720514073c141038e28c2067cc77040502de6d48c87194a18dc2cd409f89b6033a036c13f0a29018e04f8a350f5601843d88759052a051453d806d13861fd42c58a3113ca277c51c845f033e043c26587e307f6239c12e83fd160213645e7823f05ae0b0c30b836b00c60e3c533406d946a1eac3d88759052a28ac4b6814514f605040a48147146e09c41b8866708f20d8c2a484dd033207c40f28a3908be101c58084d9107a01d45e7823f065a16ac30381730c8221e40368669016e169c088868901ce14941f984c505aa0e720cfcb1f14de1ebc2c5409f86ea0184515896d000e05240a3839b08ce05140a0809f033e270c3fa8a310242066451c81c7946a29fc34640719472043c1ba8145028209c423c816907322c04038883d00ea02140a580e7073e1e4a090c6fb163e0a24537858b02420d6a0cfc145028228dc1388546831709f416d409f86ea28ac4b68149028e01841cd81450282084c0f2818b13861fd404f870b117e0d9c4ef8985099a27c426b8a3507a6150c1af866504e21b8457b409f831628c43fa89c3040e0794106821306ea119c515896d028a05040a48a39021e28d41af86c304fa0dac138835d149a08141cc83f707e20b044f284b30c422dc45338847013e11ca0c5c1e506ea05140a08a3704e2071a082c105033e062a19bc1d70a3d0186276800700c10cd64e188bf0eb21fea199c38d01a62ac2193cbc5064b0ccc19b8a4485c728dc129837f064d08f66d98db5066a0cf453340f789a62682061cb710d4e08f2003c0c3000e03da115c4b315a906864eb8856818728d43a28527140e001c3f880c30f0a28c451a8e7f0a61030e5188a0f146a28c41158527000e364404285770fa628ac0618a350a4e1f0a061ca350a4e001c3f88a390d5a1dc2003c0071456149c061816d141e28c20b6c6c70f99030e0038a2b146a05b451c403593aa1d2c262401b864a11d2003c0070a4e1b1c38287cc800f089c51c86c70a4e28c40878007119e0e9435485210ac228d2003ca31044e28e451b800704a60dfc3638527100e281451a8ba5018628e422f86e3003600d2061c3530f2616c40e6843f08822e9451c845f009e0d4c3c989e5096612ec06183f680fb36544cb8da909b632942de403580fa00d2003c527000e068451882210fde121204fc595013d068651a800708b6149c36382e3100e28dc51c8a310442043c0a3829709ca209c1ca8b270342128c1cc838d010a29340a54395974a1b8c51c804f06a61e4c26289e509660fdc0ce80c384c2030a166cda10b850abe4cb85c08217136c2da40cf872a1452032cc870b45001e3638527140a349c324896d0f5a28e41a1860308c60efc46788cd1652089c4f6868f1462043c51a804f174a1f041c88b230dc6061442f8b01000e09741fb4035809e28e422f82ed006a18640678065055e1a6c55881a10882042c1cb838d059a1d7a2c8c99b0b210f4e51583d30c1619cc3b6432b8eda1e5c3038543065508de11b813e87db0fb425d8a4c813f027c26445c38aae36a43868633132e2db42e0c4db0b7b08e42dac5151c3a0e522d1c70d16da166e4cb82390b23136c70e85a3072b2c2409f426b84d636f41ca45879b7617ea2c1c6471331))) (q (q (ReplayFast.packedGroup 6 0x371c64c8c3b1b42097452b8d9d04e616b4073421d9456259c1ac8a310d921b2c45a8a39146a28b4111827d07222c8c55481410bae2dcc10e432d916a0d645188223163e270451c812d146a0cae518810f04fa0e4402782e508be1ba413784d0865328c451c886d14690a3e51b8a2f050f0a1c278836d14520d640898305145604f420e825316c615ba123c247051d0a9651487d50aa109a635086a50549098e40184fa844f09fc2f241a7963e098a0cdc893044d03866d080f680332ef40708c3b185228ac5d38a29003209a40d3416d84962d3200ccc29177a2e9c61d80e1003216da00dc7ad0b96221c31a86c70e662804403816d10ee28d451c88a1113e0ca40cd8653182e1d3c00d432990da28c2190c6530d8e280439986310e56233c41d8a3914561b34031896d176619e4243852f0fc213644078a4103ee2e843178624833b194c43c898b130628a43998a2b033a1b34142854b0be61bbc1a042e18d8e28045148a371386168465188570fea1d1c57b823f0c6220d452040e781ce0b8205bc989016d00366d0800c82a72ef46458ba71b3a31dc5da8a31145210d40a9428f85f60a3a17bca37137e11ea170cb6d0ace042e2d7859109ee042a090c887072213542a086551a56014450a8083051612342868863113100665de801902410b7e3d68a290c7e206c14486910ca10a2651488870e7a152c1988289047d089e11384c885b7224c11342d58a66324a166cd8d1a8605ac6ab876505990abe6ce817e80a728b451c845f00a61afc3c987a2855328e47058701132e038a150c9c10e8e1b24394428b849634c2113c5a10c520a2a0d3cbed034e31220fcc227160207e2105c36f0416110a067c5ed019d0a2e3bc84c2851328a42c9834e850b28ac0b9896d0f7d0a0e5ae856484bb36842ab40f781ee16e20c5c18b146d08de12483ad000508be138836d06c908761b6827106c1085e138843c841f28d416f84c484031fa451a41eb946a013c10b84270f1502364dd808c807700ec4fd41e58fea1d2201bc3b7006d07866e382ef045a15743868997038d076601f89fa813f38e430740339bfa378471c886515fa30041458c7f19262f0c4be87171a9e157c2ab870d14ae2db411c899b013e136c6ff85150dfa04fc6d48b091b2a387401983ca813f266c29b809e838f136c28a8da1046d070e148805a814b02942c3419f8b3a12fa0cec63f0e761a8415040e1987628b45158c291b3a03820cdc65312be260c30140339c2e10345f68033085103865da85e301c1022642c86fd011106662e58a050a1d062e3148724824330dc20740e39bfa1c0409040e1974e28a40c58bb4801b2f345e5817501c2038c52b8b6d0019062e2c681eb076608bc3ee4175986e09a43c8410b8b06042a091c9670c7e255a075c58303b1039e38082f680c3280421d400d9472382c20282ae800f001c5188221001a08240968201146a06ac0d6806101d622fc3d280e70586277c266866b107e28da075c007146208840068209025a08040d680610f4a039c51c8a3508be279c537850d0496097451b84cb13861fd44d840e7800e28c4110800d09ee163a006c06101d6270c073800d119e0b0c4ef87f5082a062203eca5d00f903ae51a80eb146e039c00688cf00c20b0c4198811031503ae51b800d000e13dc4ff8371146a0d7c00082ff160228c411086ab03fa2e6453740e780c2066400688cf01ce28d451887f50dbe088451c810f0ac21482073ca35146228e422f82210fee043c0738295146e0dc40068aa3074e0ea40cc85611cfa094c13884d900e614ec68a86c907820f1425684ab179e048a073ca39146a117c51882210fee043c51b8371001a2a8c1d383a9074606644678a2b00c2158413e8e7d04a609c426c807500e614ec68a82a90d920f041e284ad095603ac073812396320ae47428ad50a3e066a073ca39021e08844b680e702d2175c3d9826f024605d20ccc9ff09ee0622095c323175101962ae8d9500c903ae17680ea824337fc70e85b305c2185409f84f4818738942c8406394561cf4150400d800e018c00688bf1462030c51a410580e61312061ca3908be1b8c08782211cfe379452c8333104e0d4c26284bb096607040ce8a67040100462e48b42801b001c0318061002200340098015018604ac0618061024228ac4b680c3002213640318061000e28e40cc8a39145625b4061801109b20054006800700c601841b882ff1462088403981ad09fe043c100858509ce13741098207146a117c37181051472117c4f2858911ce1afc526844907120c82082c6df101a039c29e86c90c8221e419586890209066651b89c30fea1d1c51882d7163e0884087884b179e16142e9844900a60a12095c375146208840d684ff0402139c1038199058620cc3fa8811146e01d41298e9f06520cb423c84ab0256070c5b887191469066651881ad044228e40878199147228c40038221035a080410380150026003427f84dd09ce01d403982530a1228d43a9827d06a612cc1378ad50dd2207c1c48b70833328dc4e1884b18ca28d43a98352820b041435a40c380220054006800700c613dc27f8a30802301840088121000e018c518806109ee030c00887bd099a28dc1618b8f146904864ef86df10220b0c51a827d17ed00460318a2b00c2001c51c801113861fd45188221021e) (ReplayFast.packedGroup 6 0x9f4518836d03e2085c18b810d142e27bc63282ed05ce1b5428f40899b161dec03e8c3b10ca20147218c01160e1c5c6d089891a9e33c45e98c9914ae2db42b380891b52365452e80cf08ce048c6148d9d02fe29e42c6842515f2093c1738381142d033e5188cb108422f0c5f2814302ed01f65188223025a0caa002c27d147228c41378b1f145a0884087845f025a1ecc3fb8d7518ca18040d886bf01fe187c0cb815d02b6001412d818117020aea00cca29019e28ac39e800d1106270c3fa88b500fa259c51a80190c7e07ec2248abf050e2be2067c00d1452220c3fa8a310b4228e445a812f00fa28d413e8019087206542248be311b60d54203810480fb22d40764019801a1fd45188a39053622d407686cb04d6004c43684ef0af628aa009ca2d021e0712006cd8d146e32c47058a391bc200646fe8a2f0e0228c451a8d4f05de09f41c880411c4a00cc5158c27002622cc69d8e370c1e154c4bf871700fa371c0f882ff001a143402586d1191639346128c01059a2f0c57d8c92801b28dc51a807d03e20bfc1b68c4b09ce13746e38a39003228bc51880331456022c4548d8d1a9e0bbc65880131a762e9c6f08c27116638dc307855312fe1c5c1c880411c4a1c046fe8e0b14522ef404c821d187630045e982cd19321dac12e870d001901f600c8a39146a28dc5178a31006628ac045863f002628a439e839104fa1ba4129836d019e233c55183a90dbe27744eb811f10c21edc43987b50eb2129c07d8019145e033c4678a39146a047c3db87b50eb21d1c4de8a3704fa0e443748041146200cc0458bbd1b1a353c1778cb11456004c69d8ba71bc2309c4598e370c1e154c4bf87171c9a30045e98c9904ba1b7c4eb89dd115218fc514873d1c4a1c046fe8e0b088e34cc2bc832313060f246d0859d14ae12d431b817f00f903ee5b182b10b4a0f6424d8271176603ec02586630afe17c4063411f946e0db400c8a2f04a628e451a827d07221ba40208a310066022c0678bbd1b1a353c1778cb11456004c69d8ba71bc2309c4598e370c1e154c4bf8717119e39346008bd31932097464586df13ae2774454863f145238943808dfd1c1611b41848449057225846128da10b3a12d40bf8a5d1b2a0a0c6d48637132e136c28a813f1612387411c80f71709033e51c8a37003228bc51880331456022c4548a350c7e004c61383910082389413e86e905de33c41118dfd196228a406788cb119a317408f84d901062dcc2478a150a7e14b208fcba7196200646fe8a2f146228e451a82ef072228dc0208e250066309c5158013011622a46c68d4f1a7637844598e370c1e154c4bf87170e02382c5148bbd043a36846008bd31932097404c8c3b1b3a237463b84b114ba36541418da90c6e265c26d8515027e2c2470e8239194a03dc0ba840e81d3232c1c884d5009608fc3ac81a31429026651c8a3504960e4413e8cf10446094c087845f009e2c040f58ab1031e1fdc3688b410132047c25984ad15a9033e6c68d4f1a7637844598e370c1e154c4bf8717146a0e4451c87011c161b7c4f28e4d1682300419c8bd3193209740348c3b1b3a05fc52e8d95050618dc4cb84db0a2a04fc5848e1d04722d7a045ca3504fa0e443748a39049633c41118a2d16462aa40b6899f021e117c0278141045e1b7c04180730fee061436880cb09ba233c1a9811f045500ce51a827d07221ba41258cf10446308c1458a6f01060bfc0b780730066233c36f89e50a4202841f3820080671e4c2228a3504a6104c074808b0f39004e51c8a37003228d41c880411c4a092c6788a31044628bc1b68d8d1962382c5d38a290e7a25b42a5803304fa28a4436843918460a3c144828b0b92004c17f81208067042c6e38c4b03e2368426e84e705fe267c31f8ab9154e018c1e48c2b177a033c467895718ee19fc6458032819f28a4517863f00c62ef42a5896d157230ac39e8aa70792198c5d988a9174e378461388b31c6e183c0b98e251a9e28dc1298a390e0237f46c68e0b043a30042fa82d90e2e2624386899709b6145409f8b091c3a08e45b68a570abe2f0c06788b30cfe30ec15740cf90362f3c3e585930baa03643c9830b0e2210fc25580ce821725b43d6826b0c7e09da020c3a304fa13c421b8041029e042a13bca290a961cf4144881b077a1942135ca2d1646105a082c22306da09f46118105051e09ac537810704ee005a147c24b184611bc0f84105888a0db413e824b16322404082826b93c634c210ecde1197639320d1c085065d05b6516810f044605b4591824b04ee2c02085c27d09e215ac0a6822e8077100413e83910e8a187c558803b0f250066517828f116a389451b8d8d1962382c51c8de114520d6436586c9043a28d41ac8a31163e28dc51c839118460ccc14788b513820d645188b1f17c609f41c886e9082a275c4ee8a3904de0bbc6c68cb11bc20cb44328e430d960ca41508d3b187620146008b070e2e088c3648e25146e0db45148b730892111c4b3895d12c611dc58c859d161a353c5e98c77084232645e1825d14ba36541418da11b5228c45868c2905de30ec6458e0b174e2ef400c841b01ee10240d1856704d6042a199c21717d508765158c2712ce1cf430888b31c9a390c600821d0542048c31f84490f9e34ec51a8d4f19e20b642ac8b730f222f4c17787170cfe)) (q (ReplayFast.packedGroup 6 0x6652b801880ab1bfc12b403b88a20192018c24d064d004600289ff04fa13dc51c8a291896112c02d8381102228dc4df877b166600c400284f713fe09f402d8a2918960e042258811146e26fc599877b10b2362c1b98a3104460e2c1c889f913e2322c6588e0b147237844368be3184610e41bc8a2f18ee2c7c0d6850d1c4a168414f84df013e16640c18da1006a12e469d88e108ba30a461d88650aa61a744028d9d0e7230040bf8bb50c9e2c1c00c8d430a2e1c5c2ae8d5d16722fb41e58c15002100c651580311462088c5148a2d1646117c027810f029206145178a2b12ce15bc39e85950a8a2be2018c63f153a375c3088a2e8033353c2af40119b8e0bbc11686b914ae0042007c27d0a0e0db4145800f027200c4169808705921282008c6fd01cd00160028a2e801b28a4515873d13861fd44498aa10e5a0a941914005946a32c40068ba71bc2004461388b31c9a30047218a2b191628c43fa8a39000a1c046fe89c31452168442c8e0b04fa0e440388d3b160e01546c58717177a02844548019187636740bf8d4302d635742ae80a509f61b2c467858b0b3227744eb805f1682371c3868997016e3124228803a814b003442c8cb11bc2004461388b31c8639346008a39000a28c40388d3b160e01546c5871714561fd405088a9003230ec6ce817f02d615746a18d5d072209f43808dfd138628a42d08e0b014a371c386899714ba00ee0f08d951c4a321c278803a816f28ac31f873d179a2f2c41b85f10bde15fc2bc403b8076211c25c40a5801a21646588de10022309c4598e431c9a300451c8005146201c469d8b0700aa362c38b8a2b0fea02844548019187636740bf816b0aba088c1c8827d0e0237f44e18a290b42382c441805708d633c452e8d95190e18dc4cb803b1c4a01f41a68da1016d00ee51c8c8b146237f46588e0b083e36846718da918ee3294440823917da02940714019947200340028a31002201c4111839113861fd4087845f15621fdc00c84fb0d96233c2cc806907e20fec06d83fd170200ea00cc00d10b232c46f08011184e22cc7218e4d180228e40028a3100e234ec58380551b161c5c6d0898905de1c046fe8e0b003200345188ded000a28e4026804f002228ac3fa80710142088c1c8827d1452015c6788a7f0da201f458082a3069a00ac27940199b8e1c344cb8019182502865188a39145a023653f826a80ab32c46f0800d0022309c4598e431c9a300451c8005146201c469d8b0704460e4413e8a2b0e0237f44e187f510b2382c514836d04a6092c0208e2500aa28b461d88a91b3a05fc6a18d5d075e33c452e81e100fa1364365832f0b16022604280a880fb28a444187f505ae2dcc03e88cb011208fa03eca29011a220c39e8a31138616843fa8a390dbe09bc22487ed025e27744eb844712c2106c15c8b6302ee175408c83e100f9022662e8b9a80fb0b14063405594720014125825306da0034518801100e2088c13e89c30fea043c22f82e51bda1d14580882700aa131407e87b3119e0262038c223145228ac4e185a10fea224c4b6854b00e2088c515839114521cf42d087b901b2152c4b689c30fea094c125804104d6042c31f8ab9154e198c21e82db02a233c45d9831903c61e4c1ec83dd0f8e0c22038c20508d6294c5168b23155201c200cca390e0237f4705804d1c4a071a008ca35001a28c451c80050e0237f44e18a290b421fd442c8cb11c162e9c6f082ef087238944368019119e353c0198d8b006a30ec43288051c8630044bf871700221b2c5de858b0b3236845a0898900be371c386899709b6145409f8b091c3a08e45b68a571932157c5e98d3b11260814235837900fa05fa008ca39000a003451880331b160bbc6a78cb1174e37843fa89c30032233c01a88651c8625fc38b8c3b100a3004465886d0872389416b87011bfa28a42d088591c1614ac5de8089003208fc51c8005001a28c401988cb119e21b4611827d088a1fd416b89c31452168402b8b7318ba00445fe83eb105a02b458f8beb17c60d341aa8241024234c415c808311e2011c30f40899b8e36844c4870d132e136c28a813f1612387411c8b6d14ae32642af8bd31a7618d444982a5179e081457b846b12a60de442489831316067c0bf407d9b3a12fc6148211106d017e365832f106a2ff2023c05f0e2900d61c88a3905ca28c41118a39021e117c096804f008e00d403480810b32032c58f808f0e2900660068a31147221b41118391000a10e4712827d05de1fd416b87011bfa270c51488591962382c6f0874709f609bc58f8be300fa30ec43288051c8630046a7803305b233c46c5871708360064518886d184610e413e84451452015c5b9834d06aa112412082a51a620ae404180a10c3d00666e38da113121c344cb84db0a2a04fc5848e1d04722db452b8c990abe2f4c0678d3b08ce15443b9854c800b28d400680050fea0a6c365827d1452168451587f50e7a069c3088411138628e416b829b0e3e259c4ee89d702c21d64281877708060edc00c863f0f9e07ec46a8629070e22342114019947228c445a826f145628b4110810f08be1ecc63280530292239c40b856e800b28d400687f5138628e451888b504de0a6c3658b1f0032371c514885919623784177827d000a0e44111811317c6308c71282a109ba139c69d80890722) (ReplayFast.packedGroup 6 0x56365832e801b13dc2404005802a05ba000c001001a001424540339456172429f83bd0c7900862238344801b28bc00084ed0019004639e8883121d003651b8011145228d413e8391161e000451c87f50b7e0ee40da8da11b16353c51a82ef002232c46f08a31000206bc5f18c271166390c4bf8717146e21644c487f5145209f41c88b0f0b42270c411884d147211ac5158c8b18ee31fc6498e3915fa3004111856914aa04f467884b71c1600342198d3b1bfa2f4c38083a519e632640348a57110218dc7208a5d1b2a36a465282391c3a1bdc5f68c151342161c6ff8e0d01d638940108033101500a62f48580802328d45188001035e28e4000827d072228c41a3839104fa00445148a2b0e6a28dc0008a39146228b431d8005006e28bc2d08223035e1b9c4e187f5121e208c557844712d625844b6864d005228a46b086c68053112c1d28a31096e11f420d802901dd00de0088a2b145a18ec1c8827d14521cd40008608802300140008a39146228dc13e8a2f184606bc5f589c30fea18b422586c70c3900162768001945e0004002803b002213dc51b885713ba27943fa812703420b840fa81ef146a28a439986c70c62194c395874f119e28c451b89c30b421fd451c827d1682106c30f803f0c3e09f45148631088a13a425481bb04aa00dc262403f945600fc4b589610afe19341f7403f946e243c6068381111a07640b34033946202045a8808f0395004651a8ba71bc200ec0198cbb1c6e183c7268a2b1152309c01f8e250002124c51c8701000a1b1c51487330ca62ef46fe8a3109ee382c177827d0722092c37487130082233c318872b026207d43a883211a7631d4008892712d625842bf87230b3a14cc25a8ea7160e353c5e98727009e07c40f082ff14ba026402940119bc200ec0198cbb1c9a38dc3078a29008228e40008493049600fc5188391000a07d41908d3b18ea1ccc32984f7119e0bbc51588a9184e38943808dfd1c1615e419183c91a9e25fc02f82ef1bc200ec0198cbb1c9a38dc3078a29008228e40008493049600fc5188391000a07d41908d3b18ea1b1c27b87330ca628ac31882230af20c8c6a7897f19e20f246d0827d0dd222a46138e2506da094c3808dfd1c1601141b68a2900021b1c0cc8a310926094c3998a010ca628e4347867b009a0b7c00888cf146a37b404c40459876367424b8bd30e4e26240228a5d1a86099452b8637132e136c28a813f1612387411c8ca51b5236546c6885700fa13640448a4080bf07c417f809918763674022849714ba350c52d83af03c1014e61d86ea809f0a7443e8876808b28ac4548c2702a5010600086c7000a00ec329827d07221ba43898033007e13dc3a386df033a1b1c27b827d07221ba4240836d146228e40fa81ef09ba139c20d8045072209f45188a390db233c40bb8107022a235c29081d103ae012c020404587062c642ad84c5020e026c46b404195aa1b42019ca390002124c0028a3109ee00ca01fc4f1000900ee516800509ee000451c803b146e215c51889e5021e08840fb81f50b1231940298a348077001427b808b1461001651480010e661b1c51c8a01000a28dc3fa85a113860b5c42b86ad0bc228c42cc86310076010451486c70c6228e451b87f51462270c2cc86ad0b4228d451b8a39189600fc5c882e704b60ffc1278762808328ac22284e9037628d41118a2918960e445a08381008a176a01fc2231452312c1c88b41070201142ee403b946e270c2d087f511062ff402f882d199500160008493147200145158a01006628c2002c00506da00d66258a34800b00040028a290d8e066450085cb100e28c4111849304a61ccc3298a3906da00d44678a35006633c413e839116b2092c074804105fe042c1388a6f021a00ec197808501522d440e587e3095e023c08184bb09661e4c28c8711087e110401f8418807723344658a29047e2dcc29f8d2b00a219dc3458427121a17345d98782806b0db4000800514521b1c0cc87511402172c09888071462124c12987330ca628e43a38e9f0d5226f44dc8a3500660e445ac824b00820bfc08580a9010a0cbc009838316c60ac40b38163113e21f433886431995004e3298d3308561a1c3218b7280231d1c74f8d330b9e0e0a002ca39145a28c451a808c800328d400284f71962382c51c8de1145228c40088dfd145e1c044ff8dc704fa31dc625844b00b60e044088a371b1621642d089c308d62ccc01a800509ee28e400889ff04fa016c51b8a2f1386312c2258811145216845c88845070211ac42c85bf1b1631dc6e389f913e21c046fe8c8b146232c47058de10e7a004c31f8269007628a4599839104462f8c61187bb088a2c7c0008a43063a0d1422984fd0a8a264c3c980d90b0100ee65d800d1c9a390c63f8d3b1802324c5838717121e24b44b08e2508b22f0c0b5855d0b46368452b4013800a13dc51c801113fe09f402d8a37145e270c625844b102228a42d08b91092a2124422838108d621646c58a31044631dc6e389f913e21c046fe8c8b1962382c6f08a2d187a004c4368b2308be0b94027810f0ed220147128c27027a338c0c28e43180236741e78273176a018c4be8bed1a761c5c6a2816b007500d65158c2910da308c3dd843911660de40008e251b4239347218c7f006a300461d8d9d096225f438b89890b46)))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c0848e8508ce1554711403194721d4c3c9827d16820fc40848e8507d2113401840b984fa28e45188b4107e23a141fe80ca80ff3064246407b946228e40838513043228640e881cb0d8e0214389858b029626f414e40479bca28c2012c189004a057c06b4025947228d41488a31044a001c516804707460304125829700f629bc540814f004a10bc03f81c109660e44062407f946203e203dca31146a107c51c824b00de2bfc6f2822311722e642468e7f02021312023c9ff147228c451a8047163e06b45cf8247146e03ec4f280ac808f353c51a82ef001625fc69d89ff1c16001c5158c27162636dc61d8805191628c46d08a2d115203c451b8d8b10b2337420f8753161a01ec5188a350ea628e41d180f1146e270c1ba809d08aa001c5158a2d0c7e259c03f860d13ca04240668081008e02e203dcdfd01f6279442b8cb1084230045e18a97022e36745c686371b52329411c82a90b0e268403d8c1481fb081c2444087948a076c19d808681af28d41488007145a035c060ca2b146e270c06040fb94621d4c07cca39074611546f2810881e328e41238b9f00dd03be4ff87fd0dbd03ae106837c8187382c51c8dfd0e02030a074c18b1751030e11c80c281cf025c3c140df966a0dd4111806f01be123404b833f0f0503965d986070ae21a0203fca370fe2274451586110e7a01fa071ce87013d036e0a6814f09e2199c037829881b309c467c40cf80a20c1a065cd7b18c901a651c8e0b0e0201a2047c4910112027c04740b193fe0cf2052c37f03be07546128b0d16722c5c19286ba81230c646c6401f80720dfc02c84a1003e01dc17180e50179016612984a10c3e03e40b881a501e2016456a407f946e220c3e78af880f732c45c24011946e1fc40084043987628b445487d1176900ae4328c3b145a12fc0154035821a1232015c2d50bc62c92001c7fd0e85000601a84f1006a28d4000802b000628bc16181c28057000c31c40298d9621c2001ca2f000228dc00189c30fea00a427b870a8053000c5178001058600d451a827f146e000c3fa8a2f138628a43ca802906ee00ac5158147027a1cf4516890f006a0004496870a8057000445f8305099900a600089df006a044c0524003806a13ac6488a31145e28d451480cf14561cf4516863f146e1e2401a84eb04fe0e44492802b07a200044c385a1044606bc001814f029a18b44ef89c317fa11ac599890f109221144b0892d125201fc31483150de206441ea81ff006a09fc5ac8373000228bc51589df146e010c1e88391048200a419a8b9f11421e3c42d808300f62cfa03fca2b008628a439e85a1000202c2001c035075628dc13f89251452000c048402b806a28a4515873d146e1e24275827f072224941d585a112061e540658003054e095401588251a3a06e45188a29006a0eac13f84eb0006093c1c88a2d0c7e1e24000807e819f28bc5188a37006a13ac0008c430625032e01a8237145102de5378c18814b00043fa88bf135d028671e853880fb01f471e409f94ae0a0c42c808a808301041418da90bf900d651780348137094c222809e806b000404d82c3006a28d42b18a370625027e13389a4813700d4000831314021b1c45f89df146e0bf41014035800200d4161809a806b00d451a8001013622fc04f84f710660c040f8409f946a00d41b68c4a813700d431c408f8e1a2db4034406d93be22fc1b384d6806b01b400082c309da28d404d827b146e00d4516806d011e28c400082c30fe209241d8886b05e229644ef88c2813700d4516806d1452023c5188a3500020b0c2ef408f80da00d45168001058628c451a808f141229540a28141146e1fc45148883000221a41788a5904fa37b44e1868d13be02145ad8aaf04bd023e0008a29146e00d4516806d11060b0c0478ad9146228d451b833509de13b46f683b481331ed43ad408f806a28b45158a3700da023c00084ed0585023e0008a31117e04bc0968bba80db28dc3fa89c3000222fc4ef8415146a09f4514806d0e7a00d451685a114622a7c1c8844b09722ac4587884905e213340478535163e1c840fc84ef09ae14fc56c85d504da131c1f0406d945628dc00088bf13861fd44ef841500da28dc3fa89c3000222fc4ef8415146a28ac01a8a2d04fa04b474581b705a101a611c856d00d101562d780c2806b000401a82c309da02640008035058628a451b88830fe20154000803505862a1a01aca370132000404d88bf13861fd44ef8a31099a023c29a841504462c7c51f802906ee00d2014ca370fea270c514873d0c7e16844118b3308d6243c422884904d215fc01484c9062a1bfc3784029805228a204dc4ed102602645188c47146e0aac02aca37138628a439e863f0002261c2d084df104611ac599890f153a25ac4b0809b13f2269c3278029145228dc2d089c308d6208c315831500a9026e4e18001117e1fec4a783f90eb209b456c40298a8a264c15f8028813328ac4898a371386000445f806d09ee0792036c8bf14622f8c58f84cc80d301a4384806c811f22fc4fc89db136902366d4808b9b1a2e32044cda100bd021e1198231043d01f67228e29093101c66a28d5c80d3389426d40658e4e155a02fc2350aad014e38b8556809f1c9c4c4404d846a2622022c8dd106101065f08d96807f06a451a403b89ba082a01bc1ab17d5) (ReplayFast.packedGroup 6 0x3a12012c27d06ea28ac30580070125008e51b83711b1a382c51c80071456309c5898db7187620146458a31145a002434f801d0a0a18fc4548da1004633ec1088a73002632c40fe85ab007a390c6008d9d00ee01d405a8c7702fe061c440897d17da01c464c8053146a00941258afe804b353c23f8b8d013e36a40128dc706be2db418785671b66030c37e85a900a9008e51b8a391462094c51a827d044a28dc1b880090a0a001c5168a2b0c7e092c0758023088e1dfc59a881f007a29bc17187c50432376a012c007145a1eb4198881b119e119c37181ce804709f41b88a2b0c16001c516869f0a0a18fc08e85790ab200f410980230fce3a1200bcc2b03da1bda009ca2b12da16ea004ca31002600244ef8a35013a22fc5158017146e270c0128dcd13fe1edc04c4025917e001c51689870c7e00bc00b8a3706260092017c23b1b9900960ac827919a9005e13e837519ad004e0048a3505863732004c01700121eb40038a2d145625b402e8a35002631bc0be83770691004e00b80090f561ec43ac8a35013a001c5168a2b12da017431f87130026005c00487ad052a016c51a4013946e05f44e187c91122222c2c5819313ba2f3c1c386070cd1002651a8375002e0a5451580130f2a28e451880ab146e270c0aa83a519e612dc0d7809d052a08944ff87b70f6a1d6401288cd0c8200bc4db8111014600240ab83ff017100be0aa83a506ea138c4668641136e028c1fe8a4d15aa0e245798574804b1edc3da875910e628c40558a3706ea0a545b98a491bca021411181790c3e06cc579862c802728d41ba8017052a1e5451a809d002e27fc3db87b510c221cc3ac80731a760a0451a82ef002e353c4bf80251bfa0dd414a8a39000e28ac6138b131b6e30ec4028c8b1462368412580f1002629bc63b8af30ae630946618bd31102318454b849101c6017c31b80c3008230545f68cb103e60f6a009ca351462005c078829504a600fc51c824b01d61ed43db87591a9e21cc4ff80250ea6027469d8225000e28ac6138b131b6e30ec4028c8b145a18fc0188731177a379403780a500921e4c6618bd3002627fc056857d099e02a2009c04713da001c51688cf0a1a2cd41ed802f01ba004c0f380b30a39011e0238447124e07343a34047984e2ef464d8abd1a760a041778d4f12fe37f46458da1145622a46c68c9900ca31dc5da8c61152e038c5c686371b52030c07b8ca5008e1e62018ca351462005c078829504a600fc0758d3b05020bbc6a7897f004a37f43a98375147208940038a2b184e2c4c6db8c3b100a322c6d08cb1143230045e9839102f22b8c052823d18ee013c2b98bc3152e12440718637018600c465282e9074236a4188808a80e728dc4e180ad0afa165c52488351045011e09583c880630a54129803f05de0dd451c82250dea00c423088cf194a03b40464025946a0dd400b8295000e28ac516863f004a02c43ca4031947229142598087006100a61e18b350a1900964e088b51456259c51a809d002e001c516863f0726252c49e81890d9200a200bca31146a28e40038a2b145a005c012896d00ba02ac0be821a804b005c51c8a31096e28d40128007145628b431f83a501ad005e00b8188807f10fc3d44017946a02740128a391462001c5168a2b0c7e27fc00b896d03a6206c06083bf119e233423389831316092c73f8de507220424048803f038204dc537403f800e28ac6138b131b6e30ec40280a1145a22a45de8c9b092e17d416c8a39146218fc4b681d3119e02c451a8e7f1bca042453a84b313ca1e4c1fb86e3098a01746158223072203041b88d4f00de0274112807b15c600fc1068b59052629c416780f5018e02fc3c18b17037a033200bc007145a28ac31f802513fe28c451a8a39044a1d4c1ba827d01f2092c075801714de2a04579802f166a0bac3bf830912a6119c023879302120fdc0e084b30582031200bc27d000e28b4515863f0ea627fc51c8a310496094c03f88cf07520c2400b87ed166a207c4f2848d045e0b04164811900e6083a03fca3100de28ac5188007145a18fc058825301d628e4125827d0ea6089403f8447166a388c40f848d05d60ba408680b909662b5402380e701f901fe5158a31000e28b431f80b104a603ac51c824b04fa0dd43a989ff013a08944a9846713061b8c0238e850f2604244f284b300f62b5403f80eb1472092c13e8375044a2b54579881f091a2dc404b8389151a174418683a080ff2bcc03f40f9801628d413e82ef000e28b4515863f004a02c43a98d3b1bfa27fc04e8a39184e2c4c6db8c3b100a28c46d08a371b16216407c8a3710b2362c0058a3505de34ec0038a2d145618fc01280b11bfa27fc6138b131b6e30ec4028da113ca215c6588c01160e33746a78bd31932295c31b80c3194a36a45c68a97177a049207cc0f906121ab47118cb11a9e2c34600897f17a6337464c8a570c6e030c6528da9171a2a5c2108bc281f328d40038a2d145618fc0128a3101af379406540cd826604a2048c0bb13fe1b1c594871302620a7416e8a46807f28ac51882231bb6001c6138b131b6e30ec4028a2d1152326c24b8abd12da01741e48dfd146a28e41128c8b1b4218fc6588ae3024a083463b8a5b05ea2ed40278bed08fe1244071863701860104652803f1b522ea45c6825301221dd2065cb4104fa)) (q (ReplayFast.packedGroup 6 0x5e0038c3b184e2c4c5168a2b1152361471e8c9b008a262c4c18d8d1b4228d4177800309da002c27880091a9e25fc66e84f712da0efc0088dfd0f5a02ec1a188cd18ee024422b8cb11cda125c2af8a570c6e01a46528da9171a11fc2078ba900c61cf4019888718ba1d6443b87130ecd004640483590f621eac3ac4009946228d413e800900720dd451c800309ce13746f2854f0446138422289fb1c4600bc5378d3105d6041c0418b5708621e7a004ca3505de09f40038c3b184e2c4c5168a2b1152361400d800309ee13b44028a310fea216431f89c3001634ec51c84e709ba13c46d08bbd1bca39fc64d8497160e353c5e9804f0022371c0108a3506ea09f40088bdb1b8e28e4705801b1b422ef400184f709da28c473f8d4f0e0234ec0038c3b184e2c4c5168a2b115236144028c9b092e2f4c0058b071916012417784f100120c446fe8017011e2a5c6308ea48043362c64c8a5716da159c0348dfd0c4e22d44b38b1f10961bb41008109020e0f1c1e189ef066e207a008ca350036000c27b84ed1462379473f8a391b422ef46a7879305de34ec00580071876309c5898a2d145622a46c288051936125c583885917a6013c55e87f50c7e270c27880b11bfa004451c8a350036000c5188de51cfe0d5412087930fea270c0378021196207dc36386ad07b6166401a83f0804328d400d800309ee13b45188e7f09ce137413e8da1177a353c5158253007e02940038a2d0c7e13c40588dfd05de34ec0058c3b184e2c4c4548d85100a326c24b8b0710b22f4c0278c8b024a2a5c2488a570c6e01a40208c15170900466c58c9914ae18dc0348ca51b522e3454b81250dd632c45d486c70d5a1cc42d080570042004200dca37146a10b451a827d000613b451b8a2b04a6006c01f8dfd06ea18640038c3b177a01f47228c27193628b445480450c7e0bbc55e8d8d001634ec51c84e709ba13c427b8a311916125c0528049160e008c2238d4f17a6326463b8bb518c22a5c0448da1184e326c51588a9176a318454b80e3171a18dc6d4806901c232943cc879117521cf4191402380de3794125839104fa0dd458c8b3501be3a14246850d016d006e51a8a37001228aa007c06f1a61002600184ed04fa0e443748a31044601bc12983750c32001c516863f147213c427b89c1116a259c1ac80b100521bb41378b1f17ee04543718ced00d6073c040834a800728c400480af0006141451a8009013a28c46f2802f001e008c0048a35000614140128493146237940178e7f0035003e0078a30805f0dd401c827d039100965188a35072200242a7809d000614141048007145a379473f8ae30f7607f42628b1f03560a3432b825901b228dc4e1858b13ca277c4ee8a39004a0dec3c98245074e028c1fb83f108ce06fc5ab8a1501a6034402882b705960ad434b83d711d20e1434f84a5109a127c234875705ee168427c81650dba146c2414025851a0dd41214003800628d40038a2d013a009432986c71402018451c8391005e1ec41a487e106ee28dc0be89c310ae178435686b109fa28c4499859701aa379441a879319ee028c38e8274805f0a5451a8009041210b41ba8039088a373451b852910c2270c2914025946a000c01287ad1b99009600484e110aa28c2011c7c7146e08241ba80390f9603ca001ca310005003e51a800904120dc404e800f146a00241618a390496153c03783e2801f0d7c17d82ff167a07f417c8061147200dc5c740038006003c51b89c3146a1fd4004820906ea00e403c8af70c5213f400d800f146e270c51a87f5001208241ba803900f2142c6e6401b9b9a0024222820906ea00e40078a3700f2270c51a827d0fea001c51689ff05860af451c82550faa10e42cf844905ce233c6f28660801f28d413e800900720dd4104809d00ce0bec17f8b3d03fa0be42498061147200ec2228439044a003c02c801b1639000e518800900720dd451a8209000e28b400180230ca628040128811013628dc093873f0f0a233c00e89e51472089c58e80ca804b1b1c0038a2d0ca628d413e800900720dd4104835f06ca0b0c65b809d14722c7404d89fb0ea61e4c51b82c1058e1ab41fb40238012138442a4003946a09f4004803906ea08240038a2d0046194c3638a011bca179c6e681791022026c2708a37063e000c093873f0276233c4f280ca804708a400483bb147e1384537401d94021b1c318840a801328c40038a2d1456002434f863f003a261c0128cfb14e6004c3f78acd03fa150c0368a3706e2036c1a4881a803b00745188a2b0012008c0038a2d0c7e29cc67d8acc804728c41118a3504fa28c400e8375035e00242828007145a28ac31f8ddb0f8a00f44fd8de50c3d00765188223145600242828a31004600940038a2d0d3e004c01880471b8e309c5898db71876201467d8cb1180222a41088d9d02fe353c52d8a351c8625f401e863f14e621643fa8da1191600740ff8c77035a06ac5da8a7117da11fc177804d0922295c5b68567018600bc18d8cb8808f001c5168a3512da18fc3d683310736233c73f8de508ce1b8c2624031800e28ac0048a2d004a33ec34f8a310c7e29cc0fe80230fea270c2828a35083e2b8c0a78a39145a2c7c537859907ea0bcc0df80cf02f500be4e1877d0fb209443c04025946228d4004850504fa00942238e231bca) (ReplayFast.packedGroup 5 0x11fc3718091161a32c45f68c770085006e01581dc802f28b43fa82d7001a233c4b6863f1386081451c879314621b1c42b859901462d0408484c508ce14442978a9d0b2e035434c88350e3a1472007ca2d09ee1fd416b800d119e353c4b688a91b1630ec7228805042a28c442c89c3002237f46d08c2700ba003c64d84971b8e17d416c8cdd0e1a01a45b68a570036157c65886eb19f603a2009c00309da002c0038a2d09ee13c40048011146a28c46f28a391cfe1e4c3fa82d71386004c51580170c7e25b40068ba900ba233c44982110e7a066c007844f04aa1dd418c81f0802f000c27684f1000e28b4004800b18762ef472288050fa222a424b82150bea0b6427b87f505ae00344678d4f12da18fc0088a351462379451c8e7f0f260e4455e8c8b138637f46d08c2709821bac52d800f1b8e005c65881f70d8e166408483f1012a043423c83da802f28e43808e0b07ca11fc04782ee8027092c00f400f92da017427b863f077e28e43c987f513861eb418184670dc604241fb84c513ca16c413085050eb218a42a18843002621ac33e88c4801b098c0b4400b946a28e451b824b00160034016800e801b28dc0038a2d0016002400b80a7001a233c515896d0c7e2bb45d9800309da13c451a8a3909ee00445188de51cfe1e4c18582ac801b0024515896d000e28b431f8a350722000c27b84f1050a112437686cb101e046c51880c9001a39fc111804b00d5005e00b8dc7000e28b4515800b007a0024009869f0d460f2400184ed09e2353c61d8bbd00fa39146138c9b115201140508abd1b1a13dc0088dfd1b422ea424b85f505b23374386806916da295c2af86ea802f001c5168a2b001600f400480130d3e1a8c1e4896d0c7e2af45de800309e2201c00b8302801728d451b8a39000e28b4125800b0c7e28ac2a7800f801e28c200fc54f001d002e51a8a371472001c516800309ee13b427880090022092c1b884e709ba094c13e800b04121114250801f05d604d409c8b3d04e2345403a84ab162e02f2005ca35146e002c408880703e1002e51a82ef000613b400584f1000e28b40048a2b1a9e25fc4b6805d09ee0efc4548a37002228e41258d8d1bfa368461d8cf10f2233740108d8d1b4228d4177800309da002c2788007145a00245158d4f12fe25b402e8a3919e21e4466e8391157a22a413e8a3709ee004412583711bfa30ec2338bbd002e371c0f8870d05fe01a45b68a57003632c40fb81f503d20f6c159848d108205da010c81b10f212f418187b1119e371c386806916da295c5de801b196207dc39883db0cc60394518401b984e2c4c6c28e3d19360114600855f02fd))) (q (q (ReplayFast.packedGroup 4 0x1784399801d106a0d14326849d088e260c34a400f92fa337400b4005800613b4005800718762ef47228805042a28d45188de500121fd44e18013040a28b40068a2b0a0230a464d84970bea362c55e8e7f191613dc16b885909e200446fe8da114722ea4375897d19ba003c6248cb10d8e215c35685e10b32232c5a084c50032153c3fa84f706aa0d5c59488f906d234c441687db000900666e380178e1a01a45b68018801f004c6c58da10016216400184ed000e30ec5de8e45100a085451a8a311bca00243fa89c3040a28b40068a2b0a0230a464d84970bea25f466e818d09ee13c40088dfd00e2326452b863700d232946d48b8d1a9e11fa006ca35000613b40058a311bca00243fa89c3002608140038bbd145a13dc2788011147239fc3c98abd05ae18fc4b6800d119e003c00b88930b4211942a5873d0e062a743378bb307be111200bc007000613dc27684f1001228d40058a311bca39fc009801719622ef455e800f1c8a322c61d8a2d1752007c3e8801a803f004c6c58da10016216400184ed09e2001c516800918762ef4722880511522ea43e88497042a17d416c8cdd146a28c46f28e7f09ee1fd416b800d119e18fc4b683bf1a9e270c102818d191600446fe855f14ae18dc0348b6d194a371c6d487ad06062e3423389831316) (ReplayFast.packedGroup 2 0xb5c5188c8b042a2ef46f28e7f1c8a1e4c40280131b1608140068a2b1852153c2808c9b164a125c2fa80051126168431a84650aa2208c3b9800f072213b451884f70fea0b5c1aa835718ba0da4416882f01de02b400a88cf0eb214ac44c86511a6201440418a14801f371c00781dd1962194c36388570d5a)) (q (ReplayFast.packedGroup 1 0x204427b8832800f000c27b84ed000a0b0c45f88330fea07c451b4005946a002451c800309da13c427b8007187628b46d080111bfa002c4e187f510b2) (ReplayFast.packedGroup 0 0xca2f0002000c0038a348007000c2768005117e))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 19, ReplayFast.get4 done.1 0] = [0x4080000804000004000004000000000000020084020000810000084000000, 0x8080000804000004000004000000000000020084020000810000084000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4080000804000004000004000000000000020084020000810000084000000, 0x8080000804000004000004000000000000020084020000810000084000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 19
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080000804000004000004000000000000020084020000810000084000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4080000804000004000004000000000000020084020000810000084000000 (by simp)
  refine peel_all [26, 31, 52, 59, 77, 86, 91, 101, 158, 182, 206, 215, 235, 242] 0x4080000804000004000004000000000000020084020000810000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j13.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080000804000004000004000000000000020084020000810000084000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8080000804000004000004000000000000020084020000810000084000000 (by simp)
  refine peel_all [26, 31, 52, 59, 77, 86, 91, 101, 158, 182, 206, 215, 235, 243] 0x8080000804000004000004000000000000020084020000810000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
