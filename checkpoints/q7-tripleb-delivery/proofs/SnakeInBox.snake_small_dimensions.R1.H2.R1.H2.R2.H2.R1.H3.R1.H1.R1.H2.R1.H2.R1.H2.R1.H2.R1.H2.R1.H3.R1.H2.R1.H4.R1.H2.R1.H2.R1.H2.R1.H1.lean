import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfe1dc39837) (leaf 0x13583a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f636c5d89b)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b627c4d81b) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12781e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d2394718a5)) (.fork (leaf 0x14224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x102169) (leaf 0xfc5f13e0)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15226444809) (leaf 0x139842))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb6565234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844f899) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xed5d3254)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd5da4246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x20230440841)) (.fork (leaf 0x15e2ac4782f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x132834)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021f43a83d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ba36c668cb)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xe6dc6250)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xce595242)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1025fd3f8)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10f18d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbf57723a)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x5a034)) (.fork (leaf 0x16629451883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf4de2258)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56831) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613424)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744681d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe3dc037e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a625449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xca58d240)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xff5f73ec)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2444688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba56d236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd95ab248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x10a60d418)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x14622c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xb255d2b8)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe95cb252)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d239c63867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd1d9c336)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5588f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc357f23c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf8dea25a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239464869)) (.fork (leaf 0x1b62744d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b724c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c457831) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x110619268)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63746d85b)) (.fork (leaf 0xee1cc2b837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de39c578a7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744d895) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea39471865)) (.fork (leaf 0x1a228448889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc8589310)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfe5f525e)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb8569236)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xeedd63aa)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x124898)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10116f) (leaf 0x10960b414)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 0 (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10914b) (leaf 0x1d239c728e3)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e25c4781f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xe7dc8250)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x122894)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc5588b) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc157b2f4)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x73066)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12d8aa)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a472869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdd5b3364)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c457891) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10e615428)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8c5)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1288a0)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a626c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x121812)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x130830)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbd5732e4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7)) (.fork (leaf 0x1c22844e891) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12c828)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644a889) (leaf 0x142854))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdb5af24a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1b235c2c857)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10c611266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xeb5cf252)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x123896)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2c45782f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x106605262)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce394718c3)) (.fork (leaf 0x12223c46889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc4d82302)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfb5ef25c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da394668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x10615d) (leaf 0xe05b924c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16e2d459833) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11161b268)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63746d8d3)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3945a8a5)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da394718a5)) (.fork (leaf 0x1a224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc758730c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xfcdf23e2)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1922a444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11b806)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4c821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xee5d5254)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd65a5348)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc5388f) (leaf 0x153876))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x108e0a264)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f636c6589b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13783e))) (.fork (.fork (leaf 0x10114b) (leaf 0x1b235c6a8d3)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xe75c7250)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c718a7)) (.fork (leaf 0x16a2744c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xcf597242)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc05792f0)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x6a054)) (.fork (leaf 0x1c62cc51883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf5de4258)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdcdb2362)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1021e43b869) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba354668c5)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4768b1)) (.fork (leaf 0x13a2544681d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c1380)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16625c49883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcb58f240)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a452889) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xffdf83ee)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44688b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbc5712e0)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5)) (.fork (leaf 0x1422744c821) (leaf 0x14a864))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf1ddc256)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12581a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ae0e41a)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x14624c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xea5cd252)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e2644b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd2d9e33a)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc5582f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x202384688a1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12e8ac)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdfdb824c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x110e1a268)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2ec568ab)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2844e895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf37c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca38c52865)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x120890)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfedf63ea)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb956b236)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822844f821) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12b8a6)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x110197) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x154878))) (.fork (.fork (leaf 0x10c16f) (leaf 0x109e0c416)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043f841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb155b2b4)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea19422825) (leaf 0x129822)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a815) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd159b244)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x103e003fe)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11e88c)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x79072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf7de825a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12689c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c457891) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1348b8)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b634c6589b)) (.fork (leaf 0x102a03) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1de39c678c7)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5250)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x13e25c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x101dfc260)) (leaf 0x1b23544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11d80a)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x4e01c)) (.fork (leaf 0x1822844e821) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf3de0258)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xdbdb035e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc568a9) (leaf 0x185703604))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ce12422)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15224444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb5563234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14227c4e891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12a8a4)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd4da2246)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc558a7) (leaf 0x152874))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x107607262)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11f88e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfbdf025c)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba24c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d459893) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c268)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 10 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be3746d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2d4568a5)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144858))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16224446889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc758723e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xfcdf225c)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19226444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb6d66234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f899) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xeddd4254)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd5da4346)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba15426845)) (.fork (leaf 0x1de2bc5582f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1328b4)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1be36c678cb)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xced96242)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x102dfe260)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbfd782ee)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x5d03a)) (.fork (leaf 0x1c629451883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf55e3258)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdcdb224a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14266)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x106a0b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17a2ec5a8b3)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe45c124e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da39452865)) (.fork (leaf 0x13625c49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcad8e240)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xffdf825e)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbbd702de)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e899) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf15db256)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644b889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd9dac248)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x10ae0e264)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x18622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe9dcc252)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c53867)) (.fork (leaf 0x10e195) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd259d338)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x105603262)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023846f8d9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d452825) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf95eb25a)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b736c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x110619430)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b8a7)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2744d88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf24e)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a22c448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x120810)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfedf625e)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c23746a89d)) (.fork (leaf 0x15623445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb8d6a236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x149862))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x12b826)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10d197) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd7da8248)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10a16f) (leaf 0x109e0c264)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xb0d5a2b2)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xda19416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11e80c)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7506a)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf75e725a)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12681c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822c457831) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x134838)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f636c698cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe5dc4250)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121892)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1308b0)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x126645274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbdd742e6)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x87)) (.fork (leaf 0x14227448821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12c8a8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22644a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdbdb024a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12266)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb4d62234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4e899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a824)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee39c71867)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd45a1246)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x106e06262)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce394718a3)) (.fork (leaf 0x14224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfb5ef3dc)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3946686d)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10c15d) (leaf 0xe05b9370)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11161b434)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2dc578a7)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c678af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da39471865)) (.fork (leaf 0x16228448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x15222414809)) (.fork (leaf 0x16e2bc53827) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12f82e)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11e23445883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb7d68236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844f891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xee5d53a8)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b817) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x124818)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xbe15c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10960b264)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021fc3785f) (leaf 0x1378be))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ba36c6a8d3)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xe75c738c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x122814)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1035ff260)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x72064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12d82a)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdd5b324a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10e615266)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da394668c5)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14585a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x128820)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a625c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcbd9031e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x13a2540e815)) (.fork (leaf 0x1722c454889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1005f93f0)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2744888d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbcd722e2)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x85)) (.fork (leaf 0x1822844e891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf25dd256)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644a889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12589a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1b23542c855)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x133836)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x18624c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11a804)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeadce252)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de39c71867)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x123816)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc4782f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x105e04406)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfadee25c)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdfdb836e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2d459893) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x110e1a432)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6989b)) (.fork (leaf 0xee19c2b837) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2ec578ab)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc024e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x12e25449883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xff5f725e)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ba3546689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb9d6c236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf05d9256)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13225c4a889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd8daa248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x10a60d264)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x12622c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1298a2)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd1d9c244)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc558a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x131832)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf85e925a)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d88b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdedb624c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc48831) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10fe18268)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b634c6585b)) (.fork (leaf 0x104a07) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1a233c668cb)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe65c5388)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcdd94242)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd260)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11d88a)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x4f01e)) (.fork (leaf 0x15629451883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf45e1258)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56891) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613266)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb5d64234)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4e821) (leaf 0x148860))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xecdd2254)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ce38c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd55a3246)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x10760740c)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d2394718c5)) (.fork (leaf 0x1a224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc658523e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xfbdf03de)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe0dba372)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c436)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(finish h)⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dd46234fb99eea31127a8cf5116c93ede7a88b629f6b3d445b04fb39ea22d7a7d8cf5116b93d667ac8b569f5f3d645aa4fad9eb22d4a7d5cf5916a13ea67ac8b4e9ebb3d7459c4fa79eba2cda7d2cf5d16693e8e7ae8b329f433d745984f9f9ee62ca27cecf5b15a13e6e7ad8ace9f333d6c5664f979eb62b2a7cacf67155d3d867b08a9e9f273d8454e4f639ec62a427abcf63151d3db65408f6d1eae29ca7c8cf6d14dd3e3e4ab84b09f1b255c22f4f8b92b2046a7c4c95900953e1e4168a2310613e162ec89eb0bad3e0e1398f289f0315ec2eb4f7f8a8e15244bc4f7d8d92235437c4f7b9e66128c3c2849a9ef303644af4f7798be1b8c6304f7598823cdc6214f538c7618f431f86411e5e1dc43ba89789c43257c06a8e2101b53d365538aa91e9f12b44b04f5d965a3cd45974f599696161c5a64f55967626b459e4f5196b23cf45ad4f5f89ea258a7b8cb19162e2bac4d38aec9ed72c040638b029ee73dcc5898b0116063d947b98f691eb62c4c7b58ac115a22b8c7b98f5b1ece2c4c7b58b1515f22bec5758aed15be2b3c7b88abe9ecb2b544d28ad69ed72c0c5808ab7133a2ae27b9cf731ed63d6c5698f69158a3d9455a8f61154a3d7c7a88f551eb23d747a78f4d1bfa37ec51a4f4d9e9a290a7a7cf4f14a13d767ae8a5a9eb33d645344f559eaa29e27a8cf5115113d7e7af8a969ed73d6c7b48f671ec23d8c5738ae915aa2b5c5688ac115862adc55c8ab1153e2a447b58f571ea629c45398a6d14c23a6c52f4f6b950229ec53e80cd1ed53dce7ad8f691ece2bf457f8aeb15da3dbc5718ad115863dc65578aa7132e2aa27b7caed15d62b544d18ad69edb3db452e8f3114bd3db67a98a609ed7149c4af4f5b958e3cec5644f699ece3d945594f679ece3da47ad8f571ea62a0c5428a7d14e229cc5368a611d32297a7b4cf6315253d9e7b08aa09ecb3d947b18f5f15293d967b08aa29ec72a2c79c8a8c9ec32a647998a9a9ebf3d447ad8a869ea33d547a88a769eab3d647aa8a669eb33d747ac8a589ebb3d747af8dfb1bf228ca7afcf4d14813d767a78a4e9eb73d447ab8a749ea33d547a88a649eab3d647aa8a569eb33d647ad8df91bee28c27adcf4d147d3d667a78a4c9eaf3d447a98a629ea33d547a88a549eab3d547ab8df71bea28ba7abcf4d14793d567a78a4a9ea73d445298f531eaa37cc6f88a2a9eab3d3451c4f539e9e291a7a8cf511ea637d46f98a2c9ea73d3451d4f5194923d3e4ac8a449e9b255451b4f4b8012278c0054f49801227840054f478012277c0054f45801227740054f438012276c0054f41801227040054f3f800a26240034f3d800a261c0034f3b800a26140034f39800a260c0034f37800226040014f35800225fc0014f33800225f40014f31800225ec0014f2f92b6255c4ba4f2d92b225544b94f2b92ae256c4b84f2992aa25644b74f278016254c0044f25929a002a791c94100153c8649f800a9e3f245c0054f1d922a002a78dc91300153c66488800a9e2f21d40054f1590e6002a789c6f7000d3c4637a80069e1f1bcc0034f0d8de2001a785c6ef000d3c2637680069e0f1bac0034f058dd2001a781c6e7000d3c0637280069dff1aec0014efd8d72000a77dc6b700053be635a80029def1acc0054ef58d62002a779c6af00153bc6356800a9ddf166c0034eed8b32001a775c597000d3ba62ca80069dcf164c0034ee58b22001a771c58f000d3b862c680069dbf162c0034edd8b12001a76dc56500053b662b180029daf15840014ed58abe000a769c4e1000d3b4626f80069d9f13740034ecd89b6001a765c4d9000d3b2626b80069d8f13540034ec589a6001a761c4d1000d3b0626780069d7f12640014ebd892e000a75dc49500053ae624980029d6f12440014eb5891e000a759c48b000d3ac624480069d5f121c0034ead890a001a755c483000d3aa624080069d4f11fc0034ea588fa001a751c47b000d3a8623c80069d3f11340014e9d8896000a74dc44900053a6622380029d2f001c22280049d2b001c22180049d27001c22080049d23001c21f80049d1f001c21e80049d1b001c21d80049d17000c21c80009d13000c21b80009d0f000c21a80009d0b000c21980009d07000c21880009d03000c21780009cff0024216800a9cfb10a40044e7b884e002273cc425001139de21080089ceb10640044e73882e0022738c415001139be1e980089cdb0f440044e6b879e0022734c31b0011399e18c80089ccb08140024e6384060012730c2010009397e0ff80049cbb07f40024e5b83f6001272cc1cd0001395e0e580009cab07240004e53838e0002728c1c50001393e09480049c9b049c0024e4b824a0012724c1230009391e09080049c8b047c0024e4382020002720c0ff000138fe07e80009c7b02340024e3b8116001271cc089000938de04380049c6b02140024e3381060012718c081000938be03280009c5b018c0004e2b80c20002714c05f0001389e02d80049c4b01640024e2380ae0012710c0550009387e02980049c3b00a40004e1b804e000270cc0250001385e0028023000d38560028021000d384e002801f000d3846002801d000d383e002801b000d38360028019000d382e00080170005382600080150005381e00080130005381600080110005380e000800f00053806000800d0005) (ReplayFast.packedGroup 6 0x453e79b82612215453627f866ea29724241db8968a29307dc1aa514782320d4a8a2c3b5228544267f891091e5d450e1c789cb070d45063ee87d912f144fe3c0913d9fd225b289dc4ab095e44e64ae80bf131a02ea89bc3bd02620e4a89ac6a312c53db6262852c9f3f16142e74f6b85a61f844b24f6f92ce0e6419a4f5b869e25a286bc3c121ad3da6798844e9ecf258430c8a050c293dce2b586109f3715f431e86309f3b1e143c18f2a9ebb257c7bc899b01bd3d6615c82b512ed3d46658825719653d564178a27105544c68988f551ea23d647d38b491eba3e747cd8f731ece3da47ad8b29162e2cac56a8f6f1ed62b5c56a8b19162e2a9c55480a10a1225727b5caaf15863dac56b8ad516322c5c55b8ab9018614944af4f6b95a22afc5678ae515f23dac5874f9b9f362b7c7cf8f7115e93e767cf8f711f3a2be45888f7316553d5688f8b72a2632e145c191311eaa2dd2898cfa7168a3ebc7db8f63a23e2dc27d3cfa71ec63d8458891311f3a2bea7b1cb271ec22c2c5808b03164a2c644d48b169ec344c457b8af51ede44ce7cc8adaa2633e647cd8ae09f333e6489891331ec23d8c8978f6ca2673d345565131a2322af2897ca7b08ee29f2896cc331e8230d2895cc6d1e7e31ba894cc7b0e1231f2893d12712be34d41898d32a24f34cc4388d34a24b44944b38d9711f63652892cd95215a365a891c96d1b7e436c6de4f959bbe3d246f051219bce3d2c6f44f9d9f362b947ce91191ed22b027cdcf9b22423d347ca5121a2322afa7a6caa712c22aa47a6900112b9447e5b38b69026e25aa7bbcc611eee25a40fc8c5ea23b15c4308511b8b0a1a6431a5119956e415c55c5117962e2c642ad91158aaa3cba889ccab197e33046588cb3194a273c64e51118e0621142298720a21f3cbc886cf3b1e59442e0f78215039d44263638728a20f21344248978a20b436c1f151038c7e18f47f851018ece25e287fc7470ea211ac87b8f2f0ec225e287bc75f21ed43f630b8960a1f7238c46750f99af20dd46bd50f78eca3cba87acd7906ce35ea879c9611d663cbc7728eeb0c2543c62e990e51d663cba877c9671136286444e50eda1c6194481150eb8f3e2592874c60f12c1439e0c58976a1cb173c76f85d2a1c7194c32b8ff0a1c31a9c2bf85cea1bf340c68290650ffa259286ec18902993e0e1378f82a1b70fc48698966a1b30f7c4b64e5d854e397415650d783ee0d3286acedd1dca1742869c92912c143464af85312182433e29e8f2ea19b1a0c343895d007202e2865c96b074204cc1c450c98a3e2572863c35d06be3cb2862c397073e25da861c76f0ef23cba860c95f0a623b0c29650bf8f42259285ec89712cd42ee2ab855912f142e646b88d311a223547978551216f154c4bc50b59af223646bd50b39fbe0aa4858c7f90ffe3cba857c833140220d2856c39d12d542ae0849018a15308741c650a792ce0d7c0848338a14b25ac1c789cd0711428e1aa89af069d428679e835f02120604095503f84c640fa84fc85910ca25e284ec1ed058e0aa284dcbeb03522fb284cc6010bfe425e3808f2aa12b16144b450938fde1fa479750918c9a25e2847c27904e213a4833508d8a1a14e2845cff10e4542265cf8bb4a10f219c41b5085897618ca841c0dd12bd42064b1859f0cf141fe4b5907d876641b283dc7a912c941e63708907202941de4b59075876a41b2839c57f0c5941c64648a1d119941be1c3896aa0db0e1c4b5506b9b523d146d550699d823b2429c50179d8e405a833c6fd1065419668182bd1a09418e6bc8d7b11c62394797506181be257a82fcf2f20bb1b1c3d4505b84c60f7a82cc95f1332036282bc07f098e257a82accd519d5414e69f8f431a8141366e4904ca0a31b344b3504f93a60f82817d02f1ba541368178dd0a07740ec4b2504b91a623444bc504987de0f8a823c8cb12d1407677f901ca087077c82150458c7a18da821c6d112cd4106272849aa07f0fbc1ee503d8bf6159a815c939205540ee14d89c5053940e66bc83611af540de4878386a06b1d444f5874ea0671c8450f871ea0631fac4bc502f9b9a3d1c6e7502d8e161c4c3a5502b8b0a18b2810d02112b940a62768518a04f219c41750259d9e3b9c79750238eae1d644bc50218a3227dc28b501f8dc625a280eced91e55406e36d8746a0330ce44e2833aa02f3c4c79750158e92287c3a3501392ba1a248034fe19fc22592808c6c30e41403e1a889c906a5403634f8672a0173d1c20d500987ba25b2803c95d108a13cc28c50058416081c79450039e5e3fc436a874ea00301bc25789649fff259c19a833d1c960d747964fdb84223f6a7fec3b5076e173a7fdc11906993fe62c085ce9fef0aec15b8f2c9feb193c7f84ff38e9628743a74ff18eb61d547974fef9dfe3cac43d896d12ce0fbc1ed4fed88b21d6c3924feb8a3a25727f4c40507b13f9e42b886112f13f7e3ed8fde9fcb20fc41c89789fc709ec13e8f289fc33c2c3d28fdf8fbe3cba7eec52112b93f6e1068f289fb3176450485d29faf101420386329fab12bc255895d017e3f4e07080e31e593f4649583e09f9f10241ec4fcd8efa1dfc7954fcb87b23f2613b82751e513c2e4b287a11e161e927e3c95d05de3f1603580b69f8709b41358f289f8337bc6ff4f759eea31327dfcf7518953ef67ba8c489f77)) (q (ReplayFast.packedGroup 6 0x376a7dbcdd51bb549f693e8b949ec749f45c95131a4fa44c45cb4fb39f662df293ed27d1ec63edc7d78fa51f4e2d1a93ecfb3170149ee7d98b7e9f8337647e0502f9b9640ba891cdbb224549e66dc9122a2eb36dc8ba52779b6a45d2835cd9320d549d66c8906aa25f363c89751279b1a44ba7c8cd8b1f213d5e6988f569f2734bc7c950539a5a414c8938d38a0a7414c6a2527399e249c666e926f999649b665a915b993e3dde8948c8a9f4731747d14fab98b63eaa7d6cc591f5944ae62a8fb4a2533ee4894912b18a63ddc631512ba25631c2894d12918fd3dd66118f749f7f30847df4fbd983e3ef2896cc1b1f753ee69358fb9225a30648ad8c28a25b44b461b526b980649a65f7926797b249965e29263976649865ce8fa197123ea688f8b769f632c7488c511fa24a447c7d88fa9167e2c6c7d0511fa23e2daa892cb051f2b2b645774f9794da3e5a890ca6b1f2d3f067e091211f2a3792890d1211bd93f067e091251f2a378a892d1211bd541ae8358da7224a3672835d06b1b6144be8978da5224a366a897d06b1b5d3e467c88da3224a36627c8d06b1b593d5e7ab91271a793d5e8298d489f273e4c8938d3a9f27414c6a34f4d9e9a449c69b4f4da0a6350a7d1cfa31e9a3ddc6354f4da25631e27d1d129190d3eae7d58fa31eee31a27d1d12b18ed3eae8948c849f5b3eb47d58f7718cd3eae8958c749f5b44a46414fb59f6a3eb47bb8c649f5b44ac6394fb5a25232027bacf751f6a456c6184fb5a25a30fa7dfcfbf1f6a456c6174fb5a25a30f27decfbd1f6a456c6164fb5a25a30ea7ddcfbb1f6a456c6154fb5a25a30e27d9cfb31f6a3e945a18fac9f67447c5b75119a2323ecc7d58fa31681446688f8b6c9f2f3e5c88c8f4d1f263d5c7c8912ea4bf15cc4b0525d9b3e452c6d0510190e20c4c4af50ff8c7618fc320863d21fe1b5c797846b0e9643dc8804fcb92da100c7e5525b92da10247e552599e6a04e40898102a2ab340c68290df22a943ee4b486d721f5495e79b87050dba1af292ac9630d3e45328a4c96908064522885cf372215494e79a810702054946799809100ee019a927c96d07de0f8a926c96d04c60fbc1f1503fa07e25b286ec03721b942e6799807b00cd42ae4b3835f215542ee46888d3217642e2925cf3703aa073a820cf332081492689a81baa48f25b413c8fce9efb3cfc7be4fe99fd225b2922c5e703022c6458b85450a7e457c079895ca287450c4b55243855a27241574e3b8a0617f47bd4e319c7238c41554e339c6638ec15552418562266c155523f905a27fc41a523d92c218644f786169e971aac7a5890d10de254282cd0592105406680c8966a4773cec047523987c225b291bc3d912d948d61f1896ca4670d344b452318c2a2582917c61312c148b630c8960a4570a5c4b252299e6e1af27a2cf451231489e44c8966a44b231c4b45223919e25a2910cf471285487e79f86f8a43b23144b4521b919a25a27a4cf490845486605d895ca42f14644ae52158a2e2572909c51b12b9484633a8962a41f19c44b1520d9e76138a905c7a712c948263d189649f17161c7c552079e6e073a902d05712b61322901c7a512c9480679c848ca3ff3d0c43b51fd866a259a8fdcf35020547e614a8964a3ef0a644b251f5853625928f9c29f12c947c67a1831ca3df0a744b251ed9e7a16728f5cf3300cd47a605a895ca3cf02fc4ae51e5816e25728f1c0b912b9478605e895ca3bf3cc401551dd867a259a8edc33912cd476619b8966a3af0cec4b351d586aa25a28e9c35312d147461a88968a39f3d141ea51cd9e7201728e5c38f12d547261c4896aa38f0e344b551c5871625aa8e1cf350acd47067a081c2a37f0e444b551bd9136259a8ddc89d12cd46e644f8966a36f3d244a751b59e9625428d9c67712c546c63088960a35f22544b351ad81ae257a8d5c0d512bd46a61ed896ca34f14cc4af51a59e66126a8d1c53712bd4686296895ea33f14d44af519d8a5e257a8cdc67912c5465e298895ea33319cc4b151338cde258a7b2cf4b085545ce1b1836912ed3e967d2917316422c8c58c8b171ee23d948b98b211ee22c5c58c8b230a7e2c0c5838af122662b547af8ad69ecb2574074895f16022c1c57891331ec32b542808ad6a2e745cc7b08b0316023d947b08b01233245cc8cb913315e62b647cb91191e9a3e4c7ab912f1f2229ac4c78a6ca3333d84580917312ba2bb4578919722653d965758af11eca44ca8cbcad5012e2b5a8cacd03212634128c9c9630ce2283c33a5191908213cc7c3518f842a086c79450d792d2103c4b4811921ad463604f809d1e51462e4ae868309563faa8c4c82b144220c28c3c95f036a010c06a5185973217845cd518384be3fdc150518190ce1bf43a7517f81b6257a8becf310dfe11cc227517b92ba025407380b8a2f31fcc3fd8978a2ef0e3c4b5512fa25e29fa7b0cf611615448e8918dc2a2eb448c6e051739ec22c327a6cf4d1555446688c8abaa2e3259436688510f4145be4b084a922db258431f8614a2d732c41298cb2a2d32fac3218beca2cf25ac1cd914b071d459668187e11a09458e393845d007625728b0c709042e20b28afc5ef031245767978f3f1e59456e6139135184945665fc8beb137e2fb28abccb10eba32ca8aac7f512f1454e4ae80b7134202d28a8c69f0cdd) (q (ReplayFast.packedGroup 6 0x50167638ec12405500e7698ecb240550063198ee10c594ffe2bc86371dd617429fed07b1d9a42fa9fdc6c124514fe610c82131e514fde039923aa7eb1d2c50d874ca7e711ac3a553f193d6400a9f7cb990bce2e6a9f6c9691ad240e49538d711b024eca9f5cc4f208631429f4cd2725d234a29f3cc4f0d9e31429d7c35b275d4f965f5865517d94f8e7e991e29d4b3a942eb53e1a2020c1c7f9846b12bd4ee694f92e12542347c9518f9327714f3e31d93cea7bf1b1c3948f0f20f54f764f38726a7b711d44af53d98ade235c8d7535f8c7a4d7a779cef31e4a25e29ebd001095647929eacb19162e03cc07b8f2ca7a7470c79553d19dd243f29e7c64112f14f3667d8d0ea79701a48f553c9876646fa9e3c04726114f160f99206a7873aa4750919ca78339b44bb53bf9fe23cbc9dec6d50ea14eee3648724a7734a9c6a893b3276f357c9dacd711b013dae7b58f2ca7674abc893902f24ee3edc8268fa4a76345cc79653af86b225da9d6c63f1e5d4eae5e58bdea61b4c344b553a98e46285439253a7894646929d2c47520f14e8e31f8632a74312a43d54edd9dba48f29cfc63f097a18ca9cdc95f10d64e6a9cecf371e554e6e4af84c508ea4682864c95d08ae1c8c9bb8eb113da43229ccc49f23494e5e2288f68a72b15e431e8634a7273bbc7718634a723468c4f99196a71f1b3482fc7211d5a1ca27f0c9651fc23f7c254905ea71b115c29e90c8a7173f7c79786c724154e264b5839b21494e1e1cd9136a70b25943668927217d4e0e22d88f90e414e0626091a4a6ff2574427845b12ba12ac3469216a6fb25947978fdf0952482a9bdc585098a24e431650d39256434c4b2537992ca12a496f53779d623ab49095375a3623b2c87e537392ce4c4c99553359fe64cd29b8d341054d45c64b2892722e14dbe3409080a6db026404d8f28a6d7452c1de8746a6d30cbc91a53679e564d1c7b45365831e063497353638c6a18cc2bc84bb1fe14d862b788f3235d4d7e2be8634a6bb07e43e882a6a6b7257401a80f723c54d660a889ab02ad4d5e4b281db056e47ca83ac13120e94d568a583b30e8d4b967f8864925c94d4e07d80f912ed4d462d59132a69f44cc5069210a69b12ec29d8538a697241c7cf534988a63da29a3c5a90b4e3caa9a2c5ab23914d0e0998f28a683415c03e91a0a67f0c1c04a82e0a67b1a5c352904aa67743048cb8eb1262541c68388968a1e31d1c3a58f0321e14ce62d285a31e554cde09691faa66b25a408c840f21ae1d3c3a581f9078648ca999c9650946249c96f533189fe2574341853b094a21147f552f1a31a4bc2997c967124e1b3491352df92ca1b3496f50458afa4112996cf2f1fe21b5c3a8532b92ce46e48dd86c9265315bc7974f0da3763c3485e53279076210c8255325a2063fc4991c56f245d4c8643c887b1e554c7e3619228a63b259425492311da6480a98dc4bb263318fc98bc637141618ca92bc6c124ad4c3e43c930ea62b05d40bc8ff6a627235446b8f2ea6231b0c92b4f4f9e9e2572987c6c524ad4c368e489b7237d4c2e0e99206a61300bc04d812f23bd4c1e0fa9206a09341244b6530582120552981ce3f246d4c064b68409246e4bfe0c7818d1e514bf634b867d24214bee0b5816f1fed4be60d79210a5ef044c8fd52f5829a26cc0a752f382d605bc79652f1860e0b82851d0a312d1434e86983f512cd4bbe01b816f02a54bb6018813b23bd4bae27b91a4a5d30bcc4288964a5cf087c1108f28a5cb408c3228ff0a5c71b6c91452e19a1e34448328cf719b2338a96fc965107a42fa96ec9630b3e1a048d952db92c616a42829132a5b325748f3899523c54b5e4b4840f022e48ca96ac95d01e64b4e0369218a5a335646b752cf9ab235aa7a6cd4d1a563d32966cd071a314b2e9368cf8a593337c67c52c799be33ca962ccb719994b0e8948ca0a5833234650512b991a329a896d12d22554afe5f88c04a4c72fc46055269a4c22f6a935cbc717b53ee65e38be09f433e845da511fa23e2e427dacb7917213eee88f8b8aa4df2de45c55273a4e249cc6845271a4da49c467a526da4da49bc670526da2b649b4667515b9eee456c65c4f77a2523ddc6515129a2523eec7da8fb918ad44a68948c8e9f77499c7dd926b1839499e9339269180d499e932926717e54996930926517b949869309263179149867d09261176d3e867d48fa117413ea688f8fa91719447e7d8911f16f5443e12e87630ed20964887515f8bce06048af503d8b4e21ec79a85810ad640f295ec94b09994aee4a484b2a57307040df52b78382014295ac317009d4ace18b8228a563104c08e5123883e06f27cac41f0099449620e83809f3310740f24fa79f4e3e6288ccfa7160e44648928b1e9f633e9c7d88f95161141ae8359122a4eb49d48915279a0d649e2957d27524f14ab66bb8d86a55735d46c352a99aee3612953cd751b094a966a98d64a547354c6b152a19a463d5a94fcd011a294a7667f8d14a5373404689529999fe344a94bccd519d94a5666b8ceaa52732b46615291995e330a947ccaf19894a367d18c989eeb30447ba528b98263dd2944cbe917f94a1e5f38bfca50b2fa45ff5283977a2f4a940cbbf17a944c68988baca4ff44c45d54f99960e3ec27d3cfa71f322b727d3cad915e53f066eb8fc09f4b37547e04faf9bae) (ReplayFast.packedGroup 6 0x54b6733952b9e723cb2a84d50912c554a679c82c71e59549e01c814eaa4b045491955238ff23cbaa90cf391e5d547e7258f5aaa3b1b7c914551b90be41e2a8cc50728124782a8bc4f3108a20b2a8ad50126e9544e380931eaa23060c0c38f58aa1f211c41e922aaa0f541c4b1550d89e6141ca0491e6aa171a0c28394092a09404e4ae845b2025542634c92daa81313cc27f940912b9541e34c92dcaa0b2574343803523c5540ea7e8152aa031a043438150a9ff043409991faa9fb042c92f89669c4353cc7108e5d1e5953ee04b850112bd53e68ab8cbaa9ef1ca482f8f0f1e5d53d627c9380a9e7257c070807522fd53c65cc8b9b0302062479654ef861e53b603e82a6a19f14ec8674e49829e39240a854eb92be465c4f8919ea9d31bf4422882ea9cf161c2c28f5aa9cb11d48cb54e381ca039c4bb54e184c207d498554df9cca3cb2a6ec96d07de0f6a9dcc2e505e61bf48574fa19f4e3ec4a418b00a8bf241c7fc945f202947e64b291f913a248aaa20c86709fe20aa806c4ff20194ec679e8f2e9c8b25a491991d51c8a4ec292ec9010eb24fd29d9d3b324ba51029d9c96724ba35cc95694ab27653eee273919aa86344845c3895d28622bb47dd908929223e829f4d25d27d2352c6608cd319764ee29f6d25d27d9536e92e93b2a4eb497493a52a1a7d24a827a6cd4b27d23d327c8d25d1f21414e9f49052a4f7448493d512da7ce44b2894d12127ce3e5c8948ca69f5b4f9c7d64faba7ce3eaa946d3e725193d8e8908f629f6744847d9511f9f2e448488f527da24249f2936cf9727ce44849368cf29eef44849f38f971eed4b0e7cb912127ce4b0a934d1211f2e49a2932d1211f2e4992938cf9727ce4484938515b9f2e44849f3915b199953667cb91211f75499e8908f9724cd535e8908f971f413ea68908f971f513ec68908f971f613e9e8908f971f4d49868908f9724c22f82941d27f25054a0693f9280a59744849f38f9725954abe92e92aea0d749748355279a4ba49e2897d25d225d449e92e9126a54b352c95252a39a964a8a7c9d3e91f253d5e9f48d251ead53566a58d4ea9a7352c6a854d189d613bc79550438d9e410c4b254cf88160ec418581b71ec953364ae80e3006a479aa65c11723f53e0e7948f83299307d415354c7829e38940aa5151a2a2258aa62cbc11795530e32c86551e5d53064b085f3297f18fc7b354bd92d23cbc98986d7208d52ee484906ca03f07e480f51e1a3c2262c90c53fb8dba4fea901d209142a480aa5cc95f012a45faa5bd4b11cc23cb2887ccb1221e32caa5ac96b077a04ec836546d908251b2a59c475120e1d1aa58c2c1059225da800d00112c152be58c853f162d52b64b28cdb20ca50daa55cd811b0642d46b48d6ca95335e47338d7aa94f217c41b54a58e0620f441654a3a2d652866528c891921527e8179277209a525aa4ec62f142218b2a4dc69b0c023dc2a4cc6fb0dfe3caa9f5c5f912c144c646c837112d149fe890927f226250a45c351319ec644c2890cb3b22422cec0858b3ca243259c92f8b3ca4bb49744b54f979f2e50c44ae845d22414f9e9f393eb12c94fa66948d2727d221544ae54979bba3f029c5d38b12c9525627c84bf2349524e1d98392a92346145ba548f92d207dc1d99232a91b2594254948b8ffe43aa75fcebf1d7a46829abc96d08064122733c8f311e23cba982c16b260939a67348e67055950aea1593571e5938ce3a690e51fe138c67188e3323cd522682b84c50555521e880886305614d869b08966a90b07b415b9240a9072c640748b169e0f3c1c90d4f1192ce1b243948f11235d520617282e0a8ff259c2b786c3217951f627c84fd1e554f7e9ef8964a8f70114a3a5479927a48d2a3bc28f05264862a3ac02f23bd51ce8d38ea3234151c64b38f2f26561b247888728a71b257429e8457271a27b490953a389764e8a9c6d38d12b951be4af853b0976468aa36c4ab217d51aea3289ed264543464af8f2f08d64342a34c95f0a7612ec8d353e1860644047f893e12659519e393872908ba42b40a75041897e4102991c9610c7a4c8aa32c9610c7a15bc87e50ad91f642b44b34f098e463c243904ee7a3623b9c918546383e2481aa30c03323bd517e36e8f2aa8bb3b842e8500fa18e403a783cf072439516e1f383e4a8b3150c2a08978a8af0e6c8e453bb9fe24eec79754559c9e3cb2a29c5dd0af23e129dcccd119d233ec9dc54519fe23cbc3648728a89f38fc0ab544d895244229eed3dd0e51512e8a5874aa89309547965447880a0f929e5c071279551162ee8f2ea887431c8ed54419ae64ab49d9943f9b02360c81c8d671ad950f66b68d7ca8772fac3258beca8730fcc7a4543799c650d667b8d0aa23325849178a03246142167f8910321093dc625f862c9f4f3e9c7b89118a8670ca48e95431a24200ec7cb542f99223292711d21923ca38cc7118f2ca85b35e44798d7aa857259403682bb207550a65cc81731735509e68182cd1a09509679692f3284700d49ac5421881e07dc15389d90565507e6ad8d6ca83b257c03e91aaa8372594367895503c550667db8fa49d4b3e7c2c28ea4a82f2e642f78b9aa82b2f0c5e554138dc60ac2a08c5790c6a3bac2eb540f9d8a3cbaa06c3072817420c72e8fd2a813038c4af5405a80a18daa03cfd3210542c668190b11a09)))) (q (q (ReplayFast.packedGroup 6 0x12aca18566588ea1a7c872566399621da4659566197ee2f04935565f9aaa356ab2ec96b07424d12a96d1312a594e6e9cd86a712bd596e3cc8797235d596638384730e8d595e3cc8797217948764b4921d14524892b2ac83d0dfa42ba9b7c5f312c61a64a838a0126dd594e6b383451ad1594635385850c7151266bc8d7b11ca58b27a8ccb119663d44a24564f92d64f244da907eac9b53f48fe564b907a5902a96d5472a59592672391d4ac8f0ecc1ab4f6f92ce3dbc1cc8e4b23b9591626091a0ac8725a408c954aac83217c83355ab80e656aaa8fc9690222547ab1fc67d0d2a46ca861ccb1218632caaaec2f52ab958f62c191c2ac7725a41e08ffaac7301f418382a6ac6f25b4ac6896121a60fbca3656358aa2155c8315633925e1904318527d982e57ac60a52a5a54a49f4b188b8ea4fb49f45d3563197322e6c4dd8b86ac5f332466382670f0e2592b16cd792a4235ea9a4c4ef269158ae4b385710d9a58a68d78a292179589e9a28962ac4b15142a58f2eac47452c1d9921aa8e71314a39562185c20ba41718976ac3f258c34c85ab226554fe41e88472a7e39849154fc592ba3ca49b68fc4ac3b407c0f887469ff725a42028ffaac371c0c9cb5619a36620548cd5617826a51ea8ddc95d05de00e48a9522792ce489c50b91baac2b415c80f87d3061e0a9ab09c4f709f63caab08c17102da25dab07c4a1234958364bc86412c17247c918560999ce360467d8d711a1e5734aab560796ea3ed45d18ba528522e1c93755679f3a559ab02c9352369580e7738f2eac0324ec201921cabff1b047ce9228abfb098c7ac82aeabf711d4afa55f98c7e18f49f055f79a1634348b28cef258d40c63f19030abeb1a9c7cf55f382ee05ec7fb4fad8d3644ca942c91d24414a26944928517d62fb45f189bf17ad3b269098ec9242d3c8e85e8f2323793d864af8b011ec23e9aa69ccb10eee32ca99dd31b1fe63fc4972857d0c6a22e445a9014a67b257c99e933a9c4b259c8ed8155029e3894863537188124dc2992d32512c13d5e7ab94d2a5473d5c9514fbd9f7a3eb27b1cf63174d4a9693e8ba8a9a7534c95255f1a9a635827d1d0531a0e34727d5cfab27ce3e8c64d55ef9f56325aa6acfab1929414e82994d49f2734847c955eda0ca259485885ed0bd24552af5c9610d2206bc4ae55d1a5ce5742ae0ce8f2b8156563699594a7ef38549fb531da63a2582aebc84f2bad56e6adc8960aa0b1a0ca8254ff820a53fa7ddc9630d3e3eeaa3dc09328f557a648791bea7f71bec9fd546ba8d625829aec41126b941d683a896aabcf4dbc4b152fda5fa258a975c5fd09464baa92bc78324ad4c4643c9310a5db084497655e5a2960e428a3c969080a451aad9c0432b65578e10694e0a9eb1e2ca7a556988aa55a2ab5cd791af643d4ab5552186fa5482af0c26103ae442a901d20312c9577e2fb849d096e46929a7d34f12c557762fe84b5093a4baa987c783261d436e86d90d89f1f40047c755dba08625540f04fb5a4f63ed2aecc26105654b4e969895cab6f17dcadb55d78956574aaeac4570e4d574e36689270f555746384883d1065573e4b58fdb07324722ae6cd1f1f25572e23a85ceab8357044b355c987523d22ae3c57f0bea56faae2c69921e1570e23990f0ab834c4c2b79226ab7f15ac8e155bd909647faaddc925236d56e62b4863d245943a64b090e9236156de25195709ebf0c2417054fba9f63d7c4ae55b592be45fc4c89082a5434a8495155b3812604bca3a55b1a16a25a2ad7cfa929ae4224a148b86ab5b20f44b255ab92be45fc4c99060ab53342cad3d4d51a36414aad2c8e91af5458641e9160ab4703ac29f895ea88b177ca2255a18c0217fc795559f9c2a384c58c8b1727aa03ac4ae94af12bd56768678538a957259c6aa8d5b1ae64ab4957902f292e413493b94ab224d566eac88f87107a563aaccd03920c625a2acbc26319b1565699086bf2451564e65889cf19654b369668f4cab231e1c1318964ab1f098c4b250978e06425aac6c96d2352275491c558b90ce562623a874aa77b217c9de558792be219c8d0558592c644cc4fc91b2ab0718ccac0ca070c61434e8698960aaff13b424f85f72ae147868f0895ca1d32844874557d97ae45a45ef8bf4aaf725a41da91d1139255227d0c95d15da3e82abcd127276f534c9db5577906a27ec415546da8da25929fbcfd327ed397e9198e5f23a555d62bd89070ba2283c2ea55738f121e2c79555718f16130c8d2546384d6074c1039462aadf039407391731fa545665fd915917ae2f7aab6c1d3046955ae1b68976aad316848be5567908220b2806d00d12c555965f594c317d9402e165900aaac7557c96c55618306061c4bb51eb80f247aaaafc09101263ca2a90c36106f625a479688e32a4155761768976aab7343c6c095599a3e35c47c99557a9a6357aaaac1f72481554e03e953aaaa304cca93554f8d0a23dc8db554d938647d2aa5c969076a48caaa4c969076a474aaa3c36f11b225a2aa2c5050a063caaaa1c96503b654daaa0d1ab134246b2a9fc847107a47d292fc96724be46baa9ed01f248154ee15689c7055554e63829440aa6f25948f9899523ed504e36f94129e873d0c4bc55358d3618b2a99c07d055954c60209058aa5f01f44af4f4f8d0612ac90b5001a0023d3aa93c3a12a4d) (q (ReplayFast.packedGroup 6 0x5cfeb9f8f2ea8b70feca2d5737805a5cdabb6d2c325895dae433908eaed3340c1618d04a42b115c7519214aecf23744708978aecb53f40aa576388ce3caabb0c4f108a6485abafc4bf20895d763a689e90ea15d6e23985ceaeb317dc8205757a1a63f4419f91dcaeab1b14a36575391c63cbaba8c7631e5d49ce3bd885f106544864b683e707ee48d27cbd06519b14f9e31f863d279e1d847974f4d9f92442aa0cccf72b9a342caab95a71ae2356c6c08d6d24f235f4817912f283249de93b904cacbf25b41f383fb24714fb61f383eb12ed4a56869892723f95c16274886310653e8636d9034adaf17c47a24f8988ee3e22b7cd6f92dad5b3eb678fa0ac5f58bcb829294a92f5c14a4b5687ae0a5a1a9d9d7052be24ecc9f6965eaccf5be4b679666ab5f5be4b6795aea0a758bcb7c96cf20a549f6b1796cf2df249f47a693e71f2e44849398d189eeb58bcb828f74a9575c14a55574fae0a4eca9f4d62f2e0a4fa2a18d6cf2df250c2ba6d70527d9536eb8294daa58b58bc9625129adf25b3c93e9128a52f58bc94b5055ac5e415288fd6cf223d49b6b1796cf2df249f49364f77ad9e5be47bb52c3ad9e5be49615269ad9e5be49345265ad9e5be49325271ac5e5be4b67927d24e15366b6794d8a4cf5b3cb7c9266a9af5b3cb7c94d69f535b3c7d44fa7ad9e3e9a844d6f921114986b7c96cf24c14a0eb7c9282a4ff5be493f8bbd17a94b2eb1796f92d9e49f4965502fae0a40ba826d70520995d2eb178cd0ae935be45dd5747adf22ee2ba2d62f19a55d0e427845d242d5d064279384ae7f1b5c99689e90e995cf62388746ae7705b48e052018ab6115c900564d9ece5932b9cc96d07ce0fe491a4ff5a3ba0cfc91a50eda1da3fd48115737807a477ab9ac96d246a26f48d4573389ce433c29157319e165bf2b97cf0b20495cb69f59192a75b18f49d6572b80e646b2b94c10723f55936918923d21a65932b93d4fd23615c96341884109e640929e0d1db278239ce8fe8e7323b539c64b3896d07ce48d473891dca2b75be4b1796cf1eee4b14b83915aa93f5c1493c949eae47551c79d8e66ae435b14af3571f9e8225dab8ecbf7178649aab21c40f2c855c6e23a90c121e15c662319396a4c7498c7de571790ce5952b8ac3a7029d5c4e869832b0d9a46e2b88c1f505555c3e4af886729c95c3625f96ecae174304b4057098d9a5b02b83d59319395c16b8289691b8a24ec6e357059b8a10446e35281adf22eec940570397ca4562b80c9610eaa1d6c7f895f3894a5bf4b7f5315a62a57cc7ac56ff9fd627947ee53d19dde4f42812c60b2316485c7549024adfb46c48129230a5ef041c97b56fb92ca1b1cb6356f9975e4fac5d856f792d60e8498656f592da09c42049236ade725b413494dc9c4f389c79656f183de3ca2b77d5571ae15bb638287071e555bae4b68409207d3f967f2907aadd3259c46a91b8a68704d49a156e7a57e44b2b72d5eb23c95b8e4b381dd07de4772b70d2c725995b7e48386d70e0e11cc3a656dd8dae1d32b6dc2af133e0ac2b6cce990e995b5eb6794f12b3e56bab6ac95d00da0bbc8f056d38212054ab68d6cf12be2c0ca418fa8a38b42b48e252299e5655cc9144fb1ad9e3ec47d056cf95aa53ec56b5661979a2f7cb3056cd88ea21ac3a9505b8812416a91fc83d1f3a48fab65c8670ea55b26a6a8ca8ad8f259442784ab21d54aee1f794dd137a48d27c7cf8f2576132ab62c5fb0bfa3caab61c96521d6289c9044fb19f623e9ca578b02ad83259441e907aad7f204c41291a0ad7b0e848e2552592d207dca9256bb826a04cc7f1537b8d4e4deab53c0752d4d4ec616387f927615ae623b9082ad6f00ec01c8726ad6b2574071967aa9db103ca7656b383ee103ca7756b1857601d492156af92c61a0c8c956ada03e1d32b55c07d2d3d5aa67de8bf518115a9e1669242ad4b098479456a384c65a6ab50d5a71ab55a7e15389d105515a7677685d0ad373fdca4282ad00ea3cb2b01d16d2c05582608391fc9f7f045c9295053a4fa414c89093e71f2e49cc68e4fbda4fa3ef27bad27d25122f947ba8bf9251a30349498fbf20aa535494c8ca9254232fc9538cd32c12536a896d27d22595a6693e8fbea51749f49455697a4fa3dd27bbd27d1eed4b0e93e92c2a2b749f48ad569592ce0fbc8ee569383ee40d29f1c95d1c924f8ab48c25f054e0aac1828f58ad1f13a44228836a7634ec4796544b8766512ab46c1eb240d5a2e15682ab2202407c3a856898c4a18a48d356879ace25a4af88d7127664ab46ad94db1aae42d46c056858aea470c77285daad0725a40fb91491c8e48cab40c86721e159fe1f68f48a0133f24804567da03e07d40f794b312d159ee4ae803525b159e64b185a724a9426638190989e1b489c7868eef1e5d4ede4b5839b238d38de1588e37054d41be10b83bd20dd4a566488cab22264a3c669929519ce4a6467d92a11a1e4a9cae693b729b559de43384ff107a20baa4bcce319fa4a7c95092a7255e40bca4b904d24ee449c6c08d712aae573468792e12ceb4594677541597f245648b49414ace7509c8588f39218d59c676687970f2a53daaa3d54722623cb2b37c46f269159b649e84052449530ea618960acd715ec2f185d6acaf596c5149656ab871c1cae156698d325684795857f0c6d599e5e58bcd1786) (ReplayFast.packedGroup 6 0x605658c8b17302a4f52c31c30f3039618692981070686476a8ecc6c70ff25b028eed1dd12cd60267439808afc333bca94910f1a1e32ecae6974b2aae338cbf0974ea3bb47744d591d8ad435a84ba7585f9072216441a4e2192be01f4bdc84771c41617625487ff240550de86983ef217d3ef6949905517ae2f8c8b48bf91aae259c6b3896919de2f2cabe8c0f2d3253546548cbf2e8a339c67d929f25425f9c6048d791af63ef4472837d192254a46528d0f19765734a1b4e21854e388480f8f3d1fe21d327a4c3a507d60ba40d68f48a783259c07280e727823f4a7d6d6131f59604e4af89611af235ec87c88e506f20dec1be94e3302656d4af5898b00ea58b4979863f2a0648f2c2dc0e302de4732975c4bf25d5616636387550e4d615e86983ef2e614af695e9204b0ab4c6c9af8f2eb0a724ecc275851a2ae5f9ab06d60d12c1613e4b68271246d3abe7578ea30ba144b679e8f50b08732946878cbb2b9a610ac16cb7530594afe95f912ca21b35e46bd906306fa0dec886584d9e7e5892c25d54112bd5ee6bdc895eb0932bac4ae8b7512be2c04a5795aea5ef04b497b5329a65243bac23c3072a6561164b682712601550603e81b52a8152f674b8e911d2a52f2c21cf57286f5a1cba594372b4d61061bd91dca3cb38a48f2514d8d364532b7cd5f11ae14afebfb92beab7f17d4adf5751acc64b14ba8581f95d62dd4c0f90891e7e5be2ba8cd6719de3e5c9638f932d0e555c7d18d71284e4ab4b168d8129b5598e6588cb32cc65d42c1fc6dd296560f66b8983b9f26555a90bce9d242d3aa67549216b073407cb4f53c182124f02a7cd4f92e9560de017895cb06b3294c0b562fa9aa58bac03c307300d60ce6818d0530630b0ca3dc2cb12ed5f9664e91572fc95c5601c97149ec33d847d8947b15d560be79e8f2cb05b4224ad79245173160ae1a0833f06be537ac14cd0f19c6573467b8f572b524ecac13cc0d2d31551e6bc95471af560962f9868324214ec616693b0b0474c1c79454c988063ca47e494c8b0432e8cba3581f95d625745ba90892b5e4fbc88b581d84ee601ac0dc075059a0aa2c0cd15f173552562519494b02f32ecba558159e7a5892b5cd5fb2fea1a642c2895f0c5a4d2c04a94e320ae5ae2c09c95f284a3f4cbdf5811907a55147c3580f9efe4c4a820d26f21115b3e7d396cf20822c0ac06cc0929aa3ef4b17580b807600e4390580989da559aa4ac5f729293dee2fb8f7aaac3340c682977f05960b0cab0580780f20a9abb8c84f2ee160166048fbd1921600e76887aab0035f246bd57ff8afa235c2b7863d23d95f8e677910f2a5232fc94c97452542339c9538cfb2fc55ff68448bccaff73d5cad39686aff31a7cae557f7a11249aabfac3072bf6257aa69ccb11966534c3b98978a09b340c682942727615dde25d9776a2eb45d482657f3992632929d8c7ff27615fc693596e6afdf3294bf6ccf72fd732ecba58ce2afd32e645cd94f11e765de2940cb751f664a94ba48fb12c0e5d1c5e89703181a5a64a6a8ca925024a24b4b928d252641546778f7527d2509cbbe8ca529e2324493096a8afcf33bc5f19415181a5a64a6a8bdf17ea4a446548c09197e3ef4ba28c91252e5f9665293e8ae3b2f34b8e57e3aab6536aa07d40f12d15c765eb957d17be5c72bf0cd5b2fbf33dcad457dd98123ef2bedd089179a2f7aa6fc2b11c6e537abecc1ef054d5f5e67d929f25c24a84ae692a72aae35c46c0949fa24e527abeac1ef240d5f4e5ba8d0b2bee509cbbe92c529e24b04933d26722595f4693496e6af9f027403c91aaaf9b3e4cbe5d2a72aae4ed69da94daaf930dec1be8f2caee33fc4bb857c788ae1c8abe2cfdf277e3cbc7f88a1b0d8e487aa29c69928a55f0e6bc97231af55f0613a93069f2f339467b95f71f2e342aadfc5832b7d5efe03a95b4a5db010c04992eca1db584c79584711ed15d96918922f2bd65d9297bc18d25ed438e87190ecaf7b0f5c7e48e3f23f939ee4af807d2f6e3d7473d94e29e9b3d3479457bb9e6e5512bdbc95f20b25edcaa057b980fa5502bdbce7d29c5586e232961aaf6b434c94a91a9020e3f8abd9c4c125d55ec634f9151142646628b5d2c322b64b148b58c88a80b18fca0257afa5824b12bd6c6c12a395eae7828f0120f55ea617a8f48af4f1f7c90157a5aa82257abd1c96d04d24aea88ec961124e4472bd0cbeb0c862fb2bcfc6a123695e764af886b098a469abcdc27105ce4cfabc8d0552f215c9e8ee91db21a65c9a7e7c2711f9d5e668808ff2af2f258cb6296aeaf2b1b3487557878c025e1abc9c281051e5cd2bc8d29925415e3e2798962aeeb282cbba577b970e5deabc6c86710653aa67548feaaf1705848d5578989563dce4938f72af0f130cb07577ba9b25deabc2c4731ed14b8e36292e2ae8312acba0578388ba5e0642786cd0e415dfea138f2d2efb340c1638d04a81f504488d8f07281e18b2bbdd089292256ba868c86d23695dd67488e952ee951a6a3490d0a83332746499113194a5d14a7c8ce7283154a66818d05284e54a4858504189424102b74c9670d965ba2a45c4a729155de62f385ef1e5d5dde74a8e93219e468c4f49468aeeb25a4989922320e21b5c2be8f2ea83333ecba58d0f19c65062bb9cea31d5e174abb8d3a908ae4422a2eceeb28b95dbe78594031e5d))) (q (ReplayFast.packedGroup 6 0x61c4b005959a0aa5d24c4a5957a0564c82c38d01f0c5a415c1575099a0564c844b487012056426434c858512724d1cc385533881254ca7b9c4ab124e20f436684f109da3cac2b585f51ee648bc28591030e4d65564b485851ef6415ca9d82af31df634cc7759539e564c842b590bcaf1b13a4bc65951a1a65632ca7c15d268e650c0a8594d8be64eb491e593d8dc2217c81e993cb29705740a880ad0166620aca4c4ab0d0643a2ca3cfb930e96516a3293232bd640048a95939a68e64e47955943abd664b2ca0c57b243964fe0c68fe8b27b5964795593b831e3fa2c9cc4730d323e7ac7ac95f012263d2c9bc969310e24e42c287cb243964d628285032a8a4c84362951ca1970e848e490cb026a3f249838f28b26717cc9d6861a9f4b0a0414382acb0e33a94a0756d78be6580c8748f672eea540c9f393cf110a5b5ab31cbc108061a0c25589271b6633bc5eb957d0be645a4b4c94d519524a3ca35960329825cc493596630d9652a4131935724c632fc3d58d5519225d1415e8ca5056261c49f44fb79f6e3e92a5ec9690b0a63cabbac9692eea52f2c98d46b28d164be2bd9224b25b258c2f98699233564ae7e49307260164a67c99892ae1b257cb869586b24f642c67d59258ade438c87e592383564b62c90c63713ea4e52c8fcc91323b55f4bee56259632589458b591b8bc617944bc591992ba213c2298f4eb22f0d1c91b578992c217ec3419788b22b3e9c7d88b0315da644e3418fbab2230fb4c76590f9f4e49bac86cca9321732fcba4590584e26412c84cfe3227960a66548cbf2e8a4a64c14535396324d4c58b5907a9b6342cc1ed83d1b0164162019236b0533294ba4981719f660a2c81c961178245a4bf859019aaa4b3ac7fc2bd055963f664498e0b1f7635467d58f984c63d6415658e9a07a63a28b8d1e723c64b648009170b1ef217cb2a58f580f2420ac61d8c312cd63ce4b489390dc248727eace491fa963c615682af127663be80f921cafaf6354beb53afa75e259ac76c95d051e0a4c1f494e323c163ae2018cef16ea3e5c96292c12dce49945cc8b9b030255840c48d0b19ee338cb518cd8b1d34c3caa258e799fa343ac72d01f2145638e5cc8185173563868959157302d637e79a9544b1bb5b1422b96fc9fff038407280e31ffd636e41e96c131b327bc90558d782fa4702bc3c4eb2f0d6066c0c8b98a52f35e4a968d7aa93f4224956cb992ef22e6aa55d5f1295635c481c8d81255a527a7d5c56f23d95cbe4b286052e5d5ddebbb895eabff1c0474595feb0133a04c0455959d0a3a24aca528ba5163eaab4bd6971f554a36945928c9f5f5a5c946502fa05e3eba7dbd02f1f6d5d16ba29296b1ab5d146745749ae8a339a7b1cf632e914a969529748ad33303cb4c5747974a5d1ac69c411127625a2c46d88d12cd5c06b80895ca04b181481250b7a16e35e2c4fd89f12d93eb67d68962aed72114bb55765a2325d92b92d72512b95a2ea9d968ab147628c4b15877b0ee258ac2ed85d12c96096c128962a3b347644b257cfaf9e257a8a6d14d12c55ec6bd88962a5c71df49715761aec22572b21d64312d15d0eba1895ca5774aec4b65713a15a5c4a82dd05b12d9595eb2b8966acdf16a4b3753c9a79225aa828c3a1215a0e6c8289032a0df41bc4b555c19d265702a8cc4f32a3225729fbce1327ed63463848222b19f4fac0c858ad8d1e62b2c3cd87912c552563c29494ab7f21ecadf5759893e5d62ba0d74112c95bfeb7f895ca6df4dbc4b14f979f2e52b2c66d5572955632e01a80e302de00fc8e658c98cfa408a735ce6b1cda476ac63c95f10d611d4b669665318b43047f854a7907a529ac61c0e501ce538c9e093ed06ee4772c60c95f29c652e2815c60109861a64815553192be038ca98566b8d2a59aa9fcc95f061202540c7818d27f23ca4903824703d262fe9e09058b17b237c91058bb88d2465a76ec5832a694e5e2329396b09b2c6458b984d27a93b867708edcaecf5d9c6bd58b992ba213c7a784532d8954d62629534b16f257485d9313094e5bfac5ac1e9240d62ce88091aa9ee73dcc4b053a789864e9ac58c68b0cfe412ac00d8011af162be46e8d7ab15b214cadd572b92be568cb9558ab98025f72c43c9390d32621ac54c6990be619eac53c9332f3d629697b8fe2b1471a642f99132b1432fd493150b79af6418cb1a88dd216d626e79f989a9e9f3d3c4ae589f87de3f0cb9a589da1a64772c4dc8e306fd62661f7958cb12f1d6c2368752b12b4a6467d92a11a1e5734c49cd6712d2259c6aa90b52f954ed695393b4b11b25b41f79735311a47f2c48d0891f71623e42f9658b11b041c7e1588b88de173abfdd5cd2ff5622649c84c50d4e621e2c2949ca86b50d47c95885ad6a3fdac41c16702ca3d72c40c03d1e595c7ebb4971f22a961fe18f832330fb05544c58152ac0f581cba3574b997a5d2ac3dc9610ade46bc777922eb0570d04c1592411e72580c36387f90f5561e6273869b304961de27397b0b0d340048f053afa75e61a27ffc0e712ce4fb47ff5875a2d22fd2c39d057248561c61a48d68b0df33bc5ba93e9194a44ac8948c9d19122e645cd93ef048608f401c83a7030208d4bf182ef19b160ee685983ab0db07b4920586b9fe2562ac34d3ed23b9619eba089d72bad619658c80ed162d60b6844982d1735) (q (ReplayFast.packedGroup 6 0x4a4c82a818d1f7e53fc6aa92812fc63222c39cfc91fb6386c64497b92f6e4a040cc965f1aa964de8e490cb32b9601e7f8886712be440437e953329da476480f8f2f1e2b11b43a653df92c2249c4b583b30dfa20f4366914b10be258c9d0996727be25ac1d9986732d6258c8a5885f0dfa1b3441e8961124e4e84cb398f707620eac04a8f1504d217ccb9a83ed32ea63b278ad96b30ce25ac4b198f7012a217c4b086fd0d9a636c97587b904e25f049aa930108ee04d4a3a53df92be5ecc23a966526aa65a636d9346b2eb12ac3418ee6a5d70b749b2913cb2d725ac8a5896132d6258c975896112c617cc34c8927107a25ac8a583b30dfa65d44b5914b0d9a258449389630d3217cc1d99969080665ac13886fd07620eacc33883d012a0c1c9ef82e5290a52041c283832ed251ec3ce82bd264654f478a89610be6249c8b78683322248d278ad3252d6e40d43a68819102e11b497c8f2f1e2a4f8a9efd96b12d6452c3668961124e258c34c85f3076665a4183840304e21bf41d883ab30ce636c9bc93df026a26d409983852c4e5f0499f8f2905d201e4c0382ad203e0b2c71994e308ee11d4c7a53df907a25849c29001124e4de436698db2e8265ac4b5914b12c61a642f983b332d20c1cc33809504e21bf49ef82d723c2038cc9b98731fe164de04a8961124e5adc9eb9945213257ac40c9936a7bf249c9bc93330d9a636cba086fd107a5e6c8e490ad073641449ef905f301653dcb4e8e991f1a4eb42bc847508c24af431b597592be13fc23a88672b164304ae288371fe2197ca3252eb92d240f4975914b32ea09c4366883d124e25a42c2903d060e4c44c9c98f126654bae4af92eb2cc64c3c795597592d2161449c98870fa64872a3dc9270d9a1eacaeb90013222478415082b929c55da60d6967eb0e715e4c395937902e484284cc3b3289640d423697ab1e5d61ce3ad9103276261cc31b59698dfa20f442f9969324315e431e9920b2d725ac8a5883d12c265ac4b1909912d240f42c289270d9a64dc13193112caa64e488098f0b26f2584cb5896912c640f44b5914b26664c44c9c58f1894638ec3d59057057a63c284cd099326e42bacb8d0a5271242b41d093d929ed47ae7e491eab2d72584c33896b229665accb88349068e4c444b1903d2caa63dc8809939266638ec82b969eb2e7408c81a596b87661bf449386cd229604d44da8133070a589c4b186990be65954c7b96192202219caf5868312be100c7e497c11e52557c03c981d2486407c91b92351c520a34a6698db26f24ec42368e32b2e335a44b583b322ae32741d883ab12c245a45eb8b751f664a945e08bcf17c62fe493f928730ce2e1c5c789632caa63dc6c4910110ce257c58184031f4e49bcba38bcb2afa5a64945929332e20eccc7b84032caa219c4af8cef22961bf46c4869922ae327468b9169107a1b3485683a107361ca46448d550eaa1ccca6a8ca9197e5d14b4e8263290a5fa4844926b24c632446528db3246a4fa4146996b1af165c68e4997104c65214b5894f1211249ac93195ef195232fcba283b331ee4194677929922ae32fc5e08b752caa219c5818fa724de257c88082632d62100ca4294f1211249aca418d891ad2327468b896122d23004b738c93194a605cc6a8cfb1a1e57347ab997319de455c4b084ab0d06575c6d9924f29823554a9693e8b2e72bb496192c51f2e569c6d993b2b2e3455c8b48b751f664a945e78be317f249fc943969925164a4cb2a886712be520c58198f719de20f43668cd92e82636c9c290552862400493592632bde32a465f974919f64a7ccb88c8932da06ac0d68c012dce324ccb98d032ed251eacb9ccd91a2e36ccc145971ae822bb466c965510ce257ca418b0331ee33bc8ab8d1722d22e1c6488ca5302e338c9708cf72b9a5f4c7ab95a71b664ecacb7cca51aaa4fa2cb6c231045e454acb5c34124815a7641e86cd31b64e14b38856f0af25a74b2d5969b2ce4e863ef93a0b2cf3fc49df846d27e9659681e8f2ab2c7412c4bc88f52379598e34c85a908de3e7a9e9d34727a55c064a388692c0963be4fa8636a82711b47f05955826a4722b8ed34732bd65860179152b0cf257441e896309e625847a784572bae646434184ab124e619c4b5914b0be6580c9188f051e263c544b48585208e4894990861f1c75544e99095131e553c56aeb8f0f1e0a17cc27983b30dfa40d440b96aeb2534a8cc9450998e0642644b4586792ba258c2798b751f662e1c5c78aeb1f6249bcba3883d0dfa42bc88089612e82619c78a978d2c8265844af4f15907a42bc4ae95d71e2a13ccc8c98672e82545c4a289472202345c5ba8fb3254a49fc5e8928912d6452c5eb916917c62fe4b8e86990be644048a583b312d264dc81e858504c665547959321263e61c4a09571d993a5e34b20895f1606607c1318bcd2e3a5a6494598ef12ba5d0413185f31e9e115caeb918b1da212ac341974330ce249c4b58d892296490cb5880792362580c9188ee72e02598c78993cf191223d41d090cb1e8a0e148af9502b1df25a481e858526223cac71d9057055e63bc156596184c654caacad5951e5d657e2c28ea50bae646c79758b792ba62c4c5b595da15a1ca2cadc8792f5954b66bc8d7b0682606ca9656018af243542e88eed244d65064b48fdf0f6e1eecca05871b1a6) (ReplayFast.packedGroup 6 0x322401c815d329e5404a8184a321d1595ec748968b2df33bc6c481312dee4724644839b192265bacb5d65510ca21642f989270dfa04c441e86cd232212ac341946b128a48c4a6090e91fe24f3ccb594fd2d6e23d44688f4502e6054a7b9cd0b1f25575e4ae89610956249caeb896b30ce0ed44b493110dfa20f48a596671ee6258c34185f31e9e530477390e908ae3cbcbb888852ee95b5e49386fd12d220f4366885f0dc24e84b6b4f1191ea23448dc5667841e5bda9efc8f5213d5b5ec7987510afa3fc2aebc95d12d6619c37e83b512d204c441e86cd2296258449384ab2bae258c279965523221a0c8c58f4f2e86216443289451da242ec22b996b2dad461e70e9186b2d7249c85683a107364f64bb8595d82624724b7b995cb0cf20f44b5914b30ce65ac9ef896912c2249cb3389631e2225acc33996b2cce2734b2b82690606520404d914f2601595e4b5896127be25a4c33996b2cce249c41e86cd31b64ccc9c2937904e24004b2b910b026a04cc9b68f29031e42e2788c6fd31d23c44b3f89692622249c41e86cd327a217c2518e3b20f21eac2369940acff468c4af869f2b16219c23a875b21824cb441b970b0ade517432f866b21f93c4698886fd207a4ccc9bc93471e5664f4b0d84732dbe1024138966521ca257c89a8095060e38828d1c40904d20b94183933f2a664d948d1570b92be1a7c433970aa3470a341f2552d812a3d7ac45c69f3115599e4b0896b27be25a4cb5883d2296599ca96896b12c24f7c4b4996b234654b44b5986732d64f7c4b089cd07720eb44b4914b1e2204d44da81332c4e258c7e1903d2cfe5cd4bc998ed09e61a0caeb995b1e6638ec2fe8f2920ae466c9039135048e0914bd2595b92d220f484b995b215e3cac3d687af2c3661cac76c3ed12be0fa4a71828d052663b4aaf92070472091c12281e923e225dc0d581b122a65e9401a813f00e653fc7964f118d9a20f449393a112d24e2485290ad0742258c81e97931e2265c484b87bd1c753c4681e967f12be1b3449393d9107a4e84aeb95d32002128c84b995b215e64d482f980b0e5220b49a38f2f2626454c4a2876d1e2257ac30586032c321a54c9b8fe6a347098c8a791a3026a4c028d1c2630812249c41e86cd2712429485683a112c640f48d18927107a1b3425484a3212e417c9b993211e624c028d1c7ab057a554ca9d895f20ae13fc34f8e3b212e65c485787211da2521c8d1901f1d32544ab33c6fd2622599c4b190af207a604488088670812257c7ca82632a660a3491a4f9592d263a481e9311124e4ccc9bc93471e5611ccb0d96df0ade4394aba865b0cca3bac91e56df9fe25b7c7975873a43a15ec7ef54ff83464702c9bc92d250954b64b5996b27be25844938969107a1b34c6d9333270a4de4b2b813502663f248859300acaf249c41e86cd32e2595c2b59096acff20f4bd98863212e42bab2bd0a5271242b4b2b547b90ce52cac92d5ef19513e966868f92accf63dc4b1512da25a430a9efd96b30ce20f44b5914b07661bf44b0892727be258cb3385f31f4a64941728271060e4cfca999365051a511ac92c95f09fe1a7cac5847510ce20dc3aa875b218243c44a389451e5e197cc924fa5907a1bf44b182710be6249c20283b107561b348a5974131b64e149bc9001300e3a3c79e856f1f4a09c404a830700fa54cc72e82cb27623f4ca6691e103560b5cb104fa592be13fc34f847510ce599441b945d0cbe43f2b33c96b107a619ccb5896327be258420283b107565954880886712be01f4b3382631f4a5a7ca9981f5051a0af41f2818d2abe51ec0d6839f2cfd599ecb593df12d620f4c3389632caa219c4af807d220225849c290012cce04d4099909aaccf33644b583b322ae3274cb59867107a258cb2a886712be30045ba8fb3254a2e1c5c78b031f4e49bcba38bd1290625849c2966717ca4564c1397412862452c49393df17823ee4c3a97dd2bde32a465f974924fe4a24945929320aa33bc67d929f080a4de488086cd31b654b4576933300fa362468b993701260244a648f35031a3efc34c8db329fe3554950952b27ca4fbc93296e7192632949f48d6926224d1c795847321c964de4b583b332d6619c41e89632caa219c4af8961270a5d048a5892727be400403e840522021b34c6d909d266664dc79e8fd320b247848bf8477226a43949a38f3730e6386c11798d1044e3e547c485f32f6e5192c39d3df32d625ac4b0883d30ce1bf44b196552202219c4af97410d9a636c9c29001229664dc747856f00fa101484e8f3d1fa645fc89a905908ee5174c3982772392432c856839b2d3961ce2f99533247a5edc9d8580787661bf48a58ff1300e426284dcfc9299249460c79250aa574274a948d0f2b9a555c95494db1b0235c46b48349303654ac85957b7abd65332c9bc96b07663274cb59867107a1bf44b1965510ce257c6008b751f664a945c38b8f16063e9c937974717a2520c4b093852cce2f948ac98272e8250c48a583ab0762249c9ef8bc11f7261d4bee95ef195201f420291010d9a636c84e93792a5a2bb466c8d891a2e455c7f896b7300e09dcc9b83831faa06ac0d698310552407c1a4874d1ad211dcbdb909b04ee257c600807d29062c0c1d98c9d075636ccc398b751f664a945c78fa724de5d1c5e88be522b249fc94498272516))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe493f9289170e2e3cb2a886716063e9c9379747179655f4b4c928b2526336482a8cef214e54a494c92a112be219442c91010806452c6c4974d19f65d2465f8ca92bde3004bee574d9aae54a468795cd2aae3c2c4b390390be61a64ba6952b068a161482b9727280a38ecb1986852e3958be9318c892c5d5cbe4b085f312ba12ac34184f321d25cbcb26586184ea09dc9a189670736024caaf97bd30c160ae1d999832caa219c4af910108060ec41d595d712ce0e6c4b085f30d3220f4c15895d1ffe65fc7478e970c7a15e431b9057054e0d040fa91dd2d2a476c1f594fd020e48bcca6955f200257ac8f090832276479ca668e69005e0bdc95b8f88b2ff575c4b3839b07662584cc1965510ce257c88086fd08060ec41d5914b1ffe65fc1d999832caa219c4af94832bae259c1cd90a72a52455c64e896122d22dd47d992a517822f3c5eb8be317f249fc9448b87171e2c0c7d3926f2e8e2f2cabe969925164a4c68b8cef1aae0e1471284ab286249ac93195ef195232fcba2929925423fd49ab8cd89feb2bb46c4965510ce257c581910122ae25848b48cef2e9233ecaeb8d571a2e259c1cd90a72a52343cae6955729060ecc64e83b117823004b738db31fea324cba783eb194a356cc0b97e12b4e3224c75597fa60e65fc2548ff12132257cc7a981d08ee5ab284cd343239165fe1d9965510ce257c88086fd0806575c4b389610be620f48a5935732fd4ade95b82fab05725842f9896709561a0cc1597269c4b0eccb2a886712be440437e84032bae259c1cd89610be620f48a593571c49660e20195d712ce0e6c4b085f3107a09c4cc1827107620eacaeb8967073625842f9869922963d2484c8e93272a18f42bc863720ae66041d986fd2296219ca4a847526aa580416c935cb303257c04a98c3060e420c23b90e521aa4d1491782d733014266aeb89671e9209c41d986fd08060ec41d5839b12c217cc34c883d229665f4c61909922961a641d9997d04e21bf441e8961070a0b5c16c82df3302100caeb89670736429c1d989610be6452c71296952d365414c155099812a0c1c9839345290265fc25490991032205c899598392ba432c255868312be5c9c183982ab2ff259c1cd90a712c238947859203026a04ccb538f2932fe01e4c2e9242b303400425591e09c4b429c78592032d4e65fc769916d245e57aca7e8e24b2ff3fc47978f3908da3cb43a682c72a7965f637e895f09fe219cac58475318965eebd189669db310244b0895d0d0612ac2f997272c9a213c4b48967219646c4773895f29fa6504ae291fd07de50dc901931d2e5e1b0416694d12a42160476c9046b2f3258431f863d0d32257434184ab109e259c87494fd23fa0fbca1b8f0b2e5e1b0479784eb268e3a92cbbd0d32e6962fe03e8e5d2eba1d3471084771cfa62fac78d665268a087c1109844a57b1a642f999209f1b5b9cc705413af4e3fc4a09569d8e124722865c96112ba12ac42789670be61a0c27391b1271a462ca7e985723f9508ebbf956128453e568698ff4b01b3224c0653058ade46baae2c2712b8960c66818d05284e5df4c1881ab260a5092c9bc4bf23414e9643593a4b193249cbd356198dc221aca595971a2d2498acb4c4752181591634f85a7268e584cb2256d790d611d4b6b97b332d24052a7fd5c11fe15b5e34f886b08ea43c29a4c473269163b69a191c8b283407c3709638ab8b0c1ca995601ac02571477d9346b2d74e7ccb357a789525e9aa09d3f5107a504ac33d3fd29ee41ea84ccff12131580634c874b2b8a3fc49a2839b2c01575eaeb896b30ce1bf41da8969107a1b344b0892732d6258cca082710be663b4cae821f04424c02ca0c9632caa4404433895f036a059cbdc596b92c2249caeb896b30ce0ef437e83b512d220f4366914b32d6258c2f99941077a32748ab9667191245a45ba8fb3254a49fc5eb928717822f3c5f18bf9251a4a4ca14914b107a0ed437e86cd12d2249c4b1967f15da3ec47da9821179655f4b4c94d5195232fcba285f32dae09c46778d8907760ebc0988095060e53fc1c182d718025f746488ca5302e635467d929f25c265c42f98927107a4de4254863f32225da4ae99765246a3b1c0ad815912760fe431994e30d363d72cb8d97109fe219c34d88372e022514b0c875b0eaa3fc4c2a9465125e6322b0cd6b71fe66514235932cb2e30254a418aed1b6609c45ba8b032b5e49acb7392c1258a3e5c7c98f5731263d24b9c94e3310553fe37e948126f26572ca0c95f09fe219c34d883726365c044a2995d05ae0b7ccb7932328ca4d7caf5867d125e65049eb587390ce1a6ccadd31b32dd421e27f9086b1db249c37e883d0d9a4de425493a12346574c4af8ed11d8e3b4c27f8867234e48c432d8836b283408cb5b596f9fe265bc996567f8be6249c36684ab0d0651ac87494c12ee23fc444287272eea115cb01595d82624724cae90ad07364f647f8596f88d63fcacb5c96b2296619c1de83b512c25b5c677916916ea3ecc952927f17ae4a1c49395d71b1225a485a931122ae359c64e94290262345c5e08bcf17c62fe44b196551b66219c4af8b0329063e9c7da9821179655f4b4c928b252665ac57695af24d6498caf78ca9197e5d14cb783832cae3004b738c93194a605cc6a8cfb253e4b84ae68f572d0e569c7cb92c52582) (q (ReplayFast.packedGroup 6 0x3a4c9f79395208a5664c10893b20ae2f2cabe98cf12c245a45e08db31276452c138924f19b209c47498e8f2b324fbc6c4869907362dd48ab86fd2fea16ac9a293891f664a945e78be317f249fc944969925163274949905504e233bc5c3820f05b2322415394d51802407c65497dd197e3244ba48ca519f6605c94f8ce325c233dc95192a729b636046b895571f2657dc96292c12dce49ac844926f1f4e51ec58157f59e7a57ecbfa90e512be397423b94069e3b3c7413194049e3b3c74aeb914b12ce0e6ccc1896932f236245ba8d57280a0fbc8ee91fd29fa25a42c286992296595495c8c9d139a1d149a285cea57325848b48fb3254a2f045e78bd717c62fe493f9289170e2e3cb2a886716063e9c9379747179655f4b4c928b12be520c8ab8d1712d216142f9869925264ae480084a909562bb4a18924f24d6634c931949d223657bc82b8643195232fcba291832a42038415d923aa573455c4b091691f664a945e08bcf17c62fe493f92892d324a2c949965510ce2c0c68b89690b0a17cc91791b10c7e190431d86830d0a427c576943111ba49ac93195ef195232fcba29182a56b17cc34c839b139a4d148d98a0132594f864b4914b0dfa4f847f88e6d0d3265f41e3958b07960f241e692b5224a4ae4c4d839b1e920254a7196b93182420c9a292491c363e2470f82d725ce06ac71480c0b1372574803845731363cbac67cd1716ea3ecc9528bcf17c62fe493f92892d324a2c6d98d8919de455cb2a910110ce2c0c7d3926f211249ac93195ef252257f413a827704c64d0c66c938920aa327465493e9194a324c60096e6abfb36cc6c48cef249e0a9c66c824920aa327465493e9194a324c60096e6b20f4a8c67b92a7320d501e04a9406a30735ec6b3896919de2e1c6d9924f27d2634c652922519261b5c9569266a80b575c4b3839b12c2452ccc189691e3a1a642c2883d0be650148c184ab15da430c66c8d1732f236245eb8bc12caa219c6d9895f1606520ca18926b2bfa2f045eb8aed2186520ca18926b139a327460098ceabfb4d142e78c010e8a3274c6751838b0a25842f98699107a3c2c85f8f2f0d823a949a285a70e125514857882d08da216443289450cbe1744b2685ed279d633e6ab896122d22dd47d992a517822f3c5eb8be317f22e1c5c78fb124de5d1c5e5957d2d32498caf78ca9197e5d2493f928925164a4482a8cef19f64a7c9508d6712ce3ef4b738c8919263294c3797e11c2658b278ed5d72296259c1cd998312d265e4138998312d2575c4b3839b12c23d2478e8307012a633c17283ef290247748fe821f044239b408481071e5201e403582a12306493c152803501c639e406081ab2bf9633eaeb896712c2660c4b48f1d0b0a17cc34c916917ae20f45ba8fb3170e2e3c5e0914b1aae5014c67900109562bb47d8926f2e8e2f2cabe8b751f664a945e78be317f249fc944969925162bb48618cd929060c1c6c489690b0a359c34c8cef107a2e1c1cd914b0dfa3fc46d997ab16ea3ecc9528bcf17c62fe493f92892d324a2c5768095290633bc5c3914b041e273416b8c89193a562c8f094d525262c0c0708ca920aa50c4b168cbf24d65d249318cfb19224a7c652981719c64b8467b92a32fa65f32bd5d3452f3657ec7528c8918022c0c8588f2f29aa5f74a188f3f0d8e5eac8ec9291192249ac83d905522265b9c78992992e9263849128cfb25c224ec95182ad2ea201d4a788f76b19f161434c896707363c2c85f8f2f0d823a949a385ab268a3ccc973810708da47f4bab91dab2f325842f9895d32f258be25586832c995d5e2e885ef30fd3c762c285f30d3220f41cd914b12be65f427f97012636273485296270606442c9a881330bae3a948cd8827128a4db4797867d29020b8436382e720f6619c3fb87f11e3a25e2cc1d5d712ce0e6c4b0916916ea3ecc9528bc1179e2f5c5f18bf9170e2e3c93f92890766429c64e91573306434cbab92951f2a47746d997bd29fa041c13882632ca60d841ae81352caa3364880886716063e9c9379747179655f4b4c928b25264154b178d031a0a54a4bbf87f91d1e18f42bc802d329a47b42f39500ac5f259c1cd896122d22dd47d992a517822f3c5eb8be317f249fc9448b87171e2c0c7d3926f2e8e2f2cabe96992516098c66c82711a2e5ef409a8277207233bc6ab929925424a9cb17895f04c633641388d1704ee259c81c83b1076625848b48bd719de2f046ab98611802633cbee81932bde448ca0c96e724d64224c7194f1249253cab17d81f24d63624ae7962eb3071bf41d883ab2bae259c1cd89610be61a6441e914b33065954880886712be60ac131972f1ffe6184ba68e8f1d2e18f42bc863720ae420c23b90e521aa653432e865f10595d36aeb8d573306345c1d99157193a259c1cd896122d22dd47d992a517822f3c5eb8be317f249fc9448b87171e59544338b031f4e49bcba38bcb2afa5a6494592933056098c66c905519de429ca949299254209d413b934312be0ec41d594831ffe6184ba69001095650c48f0926b24c657bc6548cbf2e9233ec68795cd2aae47241d99157193a355c1178d8919123244652981719c633dc68595a71ab636ccba7574db056098c41e90bf0d82660c1d995d712ce0e6c4b08db32406355c68b9157193a45a45ba8fb3254a2f045e78bd717c6) (ReplayFast.packedGroup 6 0x659c7a49739075a0ee44e696272d713e564b3914b07663e5437e885f2826659c1f79479273d660e41e8b751f662e1c5c792a52bae259c1cd8bc1179e25846ab927f19de660c20498cf1d1e3a4c79e93ef27ca5664c108bcb1cd2434c94a99771fa247746d9810704e209d413b82632f7a594c68b934319b230046c491c92712573c3848e1b1c3a327464490af22ae3dd488088672efa5dfc82c895f01da3f4ca04918a9cd3575c4b3839b16ea633c4b0998319de20f4734827104ea09dc131934328da61846b38d8923924e243848c9d215e219c4af8b03290630042f98fb3254a2f045e78b87171e4fbcc108bcb17ca4564c138fa724de42247dc896130ea5f74af78ca904c633648ab927f25124a2c949905504e2345c74789671d2656649f28d5732ea2bb493296e7192632946d993e89cd3633ccc195d712ce355c73495fd12ce0e6c20489610be665d44ae8f3d1d26452c37e98f112be01f41839639012a39741248e211fa644d482c847721ca4d1410f8221308957f668b8d6716ea3ecc9528bc1179e2e1c5c793ef30422f2c5f2915924fe4a244b085f332ea2bb47d8926f21123ee4c3a9699251625747478e932b324f9420491572caa4404433895f160601f4a4182a71802499412497dd193a57bc94995fcb0c309c4b2a910110ce257c03e896704ea09dc9a18fbf1f920ec41d5839b229661847ff917f20b23c7489a8477268a4392a36c96112ba13cccba946d0d8262e2734c967073625842f9997512ba3cf4749840922960ecc1d583b10dfa39a44b3839b327e4baccaa992a9cd35954880886712be01f47ff953329da39741a081f523ba476c1f594fd020e557c7109059226a06c423b945d27da52c487e8e692d2b54147965975b2ea2582c67d983081233bc41e8b751f662e1c5c792a52bae259c1cd8bc1179e25848a58d5724fe633c8698925123e4a54cbb8fd123ba36cc084810704e209d413b82632f7a594ca948d172686336460096953306575c4b3839b12c2633c600997704c6336413a8277268609c468b9295021254a486991dd2ca6041c6d98cef16ea3ecc5c38b8f254a49fc5e08bcf2512452c6ab83b32072601cb2a886716063e9c937974717962f948ac98272516603443391010762259c1cd896132ee09d413b934321a6477473684091fa25ef47ff8f1d23916036c0f8fb91b12573cc3a980cad2b25a46c493892392573c64e98071c36387464491572caa01f48808867210646ac58181951f4e2fac937974717963dd46bd837b11ba3f4c84f895d0aba5e3c8c558cfb30620f4aeb8961319e5a5413198dd2bae259cc6799832d2a09d413b9343271209c4b2a88672202452cc03807d073647243848263081233bc41e89612eae17ec2fe8f87278261749fe82a90d82407cb629545268e11cc7b487110e995d5ecc1914b2bae259cc67969504ea09dc9a19389300e3004a4182712caa219c581910122ae327468b82631b12359c677883d170e355c6d9975717822dd47d98b8f1f4e49bcba38bcb19b225841cd8e8d1e763a542549403263a559491795eb0d0653f4a9394c715da3224c009280aeaf1a649e058dd92ba5e3c255868328da64647a7918b1e161b04c6e4f878cca198c7c353c19b66259c1cd827504ee4d0c8e48709271225a4204914b1fe24f0473e97b908ee386c3a68f292f7a1b5c083972924723cbc8ed85872ead4f061318cd912ce09d413b9343271232748ab8b751f664a941cd8bc1179e2e1c5c78b031f4e49bcba38bcb17ca456493f92891802609c945929320aa47241388d171b12359c6ab93c112ce0e6c8a58e03020e06348fe91db1cd639cc8fd83eb078e391ca7183cb07924acc89298d1045608bcb8a81ab12ee47c415f94b12a414f067e495cf005e3c7464480e301c25354c008ca9197e5d2467d929f25424a9ca6d8d811ae2555cae68d0f2efa54a49e081ad1c915486a90837ead2b259c1cd914b2d2a259c1cd8ed9214a442c09a93009db325a42048967073625848a598070dfa3b6418395c532823d2404a91a330ba3fc4c5f5695ad2a4294885813526015a56204896712c2601cb2a807d22020ab4153901f25761bf48ec985d1e5e3c567f88f14b19f660caeb8967073625848a583b307560ec4c0398cf04e209d413b82632caa4d0c88088671f7e3f24b4a883d1ffe2574bc784ab1e9e462c785845722295a5678e91c8b19f452c1d99807107a633c18394ed2d2a5712c67d655220254ccb4a94ec9e3b386c70e90589f7f06347df580792be1a7ccbe569586825a54c2e9806b307575c4b3839b1782258434c85f3330625a42c28f1d21a6249448f929523ba53f40848107319e3a3c74b93950c7a2394ca6893b220a47b433e82710bca427cb2a58cf92ce27bcc6790d32b1a25a42c285f30d3209c4b9c92351cf2634ca4e911b20ae3b1430492b527c1633e68b8db3124a36248b48b751f664a945e78bd717c62fe45c38b8f24fe4a248ab96552202219c42c886516063e9c9379747179655f4b4c928b319e09d413b82632686573c66c9389191232746008fbcb19f39b486989690b0a17cc34c914b2e7248d473c98d3293a446c82b8609279e4ad446e83c7244a0f2480f9125055e39941bf4f1db306359c4b495d712ce0e6c4b0916916ea3ecc5e08bd70be61a645c38b8f2296355ccbc8f1d1d1e))) (q (ReplayFast.packedGroup 6 0x338c97095fb19ee57344af8b032aae520cbe996a0b11b0a34a4659219df21d1aac0d1032b0264828c3d08932055e2e3fc96faa31b383caa355f9afba432e5e5957c9e0f640cbd7596b9fbe17b48a051b590c224dc35491b4b2436484cb54f9592d63e544b654d1a9a25ababebd8172fad486e90d8f0727263cbabe8d32d08da3fcaa1dc21f2391640e5eb9902afc74f6cac357ef99225fbab30cc9d1f662e1c5c78fb124de5d1c5eb92a517a22f8ca0a927f2512535cb30969925164a4c82a8cef2fba57bc65493e92fc63294a1d93ef2fa2324aab0d77f2ac25ed601a814caf1f083cb2e4fc1897618dac16c95f160260b2817d02f1f814a5603a9082ac43575c7ca9621252a258c4b392f7073625844ae84ab109e4c3438486832f1e259c97b839b12c20ed4986870912d2452c10f822126ca4b9cbda895d12c21a0c25585f3081201ec865964d12be190cafc81b5231a5e2c0d0578faf1a42bcbc7900712be44048c5845700fa461c7e4988d32ee17ccb985295a52a258a8accdb327d14a567ca83bd2bae259c1cd962112c2257425583b5261a1c248a586830be65934b93929522b263dcbc392e7220625a4370875122024fd423b893912ba213c255863d0c7e40843e797cf226a527487d86e112ba12ac49c884f293a18cc9cf88a522065f1490a874ca1f7160c87d97ad2ec64eb28acd5d72c424a547ca83bd12ce0e6c4b085f312ba12ac341964d220618ec31f86410c7a455c64e8b751f664a945e08bcf28522bac7d88fb530422f2c5f2915924fe4a24abe969925164a4c42783b5261a1c246c48d6712d2355c67797431a2e42bca8b84f3200e216443289452316115c6d98979216e3cbcc2b90b111b61b1c36b91fd243e53f4874879b19b2415494c92a1254e536c6c08d712aae57346878cfb2e9232fc65495ef18025f72ba1d14b077a0ed44b4870912ba213c4b3839b12c212ac34185f32c9a18f431f91032042257c098821f2bf24b9c8c680792b6a13cc803918b2e86115c07695a332f6457294ac967073625842f9895d09561a0cb26884f1e6a041c8fe929507de50dc78590e90d825344812502192ba408422b973eb187257c04a830712ce3d241dd83af02620e6c4af98c32b6a01e4973810723fa476cc3f815b02b23d72b10cf95077a455caeb896707360ed498687091b12359c4b48c9d28522dd47d992a524fe2f045e7928912c2355c0b2816712c658840b38165076a25a41de83bb075e259c1cd896131ee4e947a4895f012a630c8309057310e4bdc9fc562199de5884131827119b2345cb2a99832202219c7da97b92f4a257cc108bd720ae0a8c03a8bcb0b0a1a642f98be3208a18dc68191592afa36cc31f96992c5a4a2c949905525324a8495394db1b0235c4aab95cd1a1e33ecba48cbf195257bc60097dcac433e54aeb896707364c340b2896302ce058c0ae813112c217ccb1092f732ee5b3c2048961043e4d94973936d00f642e40d090012ec95b3eb2a910110ce5ee2b10d5d722963e541de83b51b12259c1cd930d02ba05940b3869912c217cc8b48b751f664a945e08bcf17ae2f8c5fc89690b0a455c3848d67193a0eec1d79429026249fc9448d571802609c9459621076a25a47d399152d9e2c0c2e0934710ce1b749b556219f6a60845e5957d2fba58848ab8c9d12ce0e6c4b0916916ea3ecc9528bc1179e2f5c5f18bf924fe4a2494592930d3217cc67787090262355c10782d905be3d2464494d5195232fcba2983b12c235e46bd981311ca656ac1dd83125323244652981731aa33ec68792a3254e33bc6ab8db330760b644b3839b12c217cc38483ef249e47f4c69810722364b9c881958b2f9d60eea6d8cd93075588668b96552202219c4af97a520ae01d403c9045293a18dc6d9893b0c7e48d4b16987f2fce476c64481072b9d4fe603b92e6aecb190cbb2583b9b02338c6b88cf73075656e433995ab08b258c34184f3325951b69538ce329b633f4aad5915b22a258acbdc9670212476c7278152af47063c0c695ceb3073e9c7d88b0315da2104bc64f959f2a258a8ecd1d930ba3cba7cacf952bae660c4b3839b31ee0b74b5d91c89f2b575ccc18f9512ce65dcbd1997b257651b2cbdd5d7330665ecbd18f3d1f2a259c1cd914b31ee61144e690a5268a59949fc584592d2217cc7b839b274a41e44af8477012a61148e48135060e4c0482c920703d63f4ac22c21f04426112bd1d5d712ce452c4b099831f2a65dccbd97a312d14fe64af830912ce0e6c7a483b9075a630c04a8135139a4fe482c945b048e588490381b1268601dca5c57a3907a1bf4c7b885f0dc2625cbd18fe0b2f73e54cbb840532f6504ccba895d1f2a1014a0983b331ee452c37e8967073625847ca997b1d265b5c1d883ab10be65dccba92eb23923ffc23b9355203e481cc9d93429fff257c04a89671e920e6c7ff896120b20b5417e91e1275e40040d581b11dce478c8309505028201cca215413a7d648da975d2eb31ed65ee1d998f70dfa2584cbb914b32f6504a7cac96707363e54c7b82dd2d7647227cac967073625842f98699257a3e544b498871272415c25e911b32f2434c4f792950c12477491a91a91ce2042408392b51cf24f84c7b597992ce0e6c4b085f3257a1a647ca8969229665e42f98969310e12f495e87cf12720e6c8a586fd31ee) (q (ReplayFast.packedGroup 6 0x452c4b5541192ba2bb4b6857a995da2c5cad754259c1e5092b63ca252d8d50967068e11284958f665f9744a2275b9c8b48960a4d3258493491692dcd63ee6449157192232fcba297e4aff733bc64497fb31c263ec94e57fb99126384c4698d51f2e33ec97097faa42f289c90b8f9cb0a332745eb8c8930a16016c0289630be625827cad0ad07424ece3668720b00b25acc0293b312d2242c4b18f9522260ee41d689610f0a1e0c9a38969308a65f4b1e895d07421a643c28783268e3e7c23b896d0f0e4e24b9c910b268657ecbd4563d92ce40f4c9c5113b00a4ecc4b4890b12c63e544b0916917ae2dd47d992a517822f3c5f18bf924fe4a1c5c38b8f12d21e143c193472bf62c0c7d3926f2e8e2f2cabe9699251664e481e89671aae5c2c64e83a11b12161434c85d71d4a36cc3bd8cef1ace30048c3984532fa5f7468b895d15da57bca4194d71952640c9478c9322265d14b1e86fd2fca50446bd880d11425f42a08d157197e3274bf28ca51af62284a08563d92c245a45eb8b751f664a945e08bcf17c62fe4b4c97dd2bde49fc943928b193a32a494791132e8a58f4a7e90dd221a5f92bd4c95f061e63d407380e529c64fb4bd458059f2a4ecc4b4890b12c630045c38b750f0a1e0c9a38961322a49bc34c91871a2e6014644916917ae3ecc9528bc1179e2f8c5fc982729aa2e3cba38bcb2afa5f74648911324fe4a1c9468cab251e5d14c228aed12ba36247cf84771d4a36cc3bd8a270f0e359cb30830f2906503c885959312c2322434c8969207a1b34a4f9321212e355474c97d6ab27259c6ab93892686564cafd98f51606038ca18910d320661baa07c96912161a647528585281e24ec6448d891b661a6418790a7139a25b41cd91c922164d0c1249862acc31e143c193472bf6257abebc8870e416016644896122d22f5c5ba8fb3254a2f045e78be317f2609ca6a8b87171e5d1c5e5957d2fba3244889927f250e4a34655928f2e8a36246d987850f061dec6778969327240f44b38d573009461e4118821226560166449805230d504675285850c5a18d4a088ec520c6430cbeb521b8c5a486c31a5187a2ae32fc64e8ca5302e635467d929f25c24a8c6448d6712d25734bf296871af235ecad388e306f63e5cbf4918731195f9ebb08f9cb11b32748ab97aea14f259c6aa949eafa31614316863526be3b1488197d0a93f25a485a896122d22f5c5f18bf9304e53545e0890b0b0a359cba38bcb2afa5f74648911319564a3cba2949f31a633bc4b0959304924fa41538e372256415cc818637214e4222a4fc96122d22f5c5f18bf9304e53545e08bcb2afa5f74648911319564a3cba28969216a33bc2c28d670c5a18d49af921d1d8a430c9f4912b0dae527cc8150a78c7e606290dcec524354ece4b193b30be62582be9c75f27cd5c2e34c895f09fe11d4870970d2e1565f634c95eb328628048d953b3a7660ecc4b553b39f2a1dec4b18f950d32243c9d9895f0f061e14cbe93472cc94ece9d9896312da5f4c4b383a7214e3e545ba896b1b1230041d883ab12ce100c5e0896122ae1e1c34c890f1f662e1c5c787830f0a4d1c6d9923526ae4484c8a984507d63364937895d15da4d4cba38bcb2afa5f74c4697e7193a25848b48bd71f664a945e08bcf17c62fe4c1395ef195232fcba4927f250e4a2c949905519de33ec94f8d5725424d1c4b390390d32243c5c38e830afe3ff423a8b0329ae5984c818d692ca6324c8ed8ca529fa5f849e988bb282162363c18785268e55147ce917d0e3a62329d9d1570d9a5f4c7ca896d12c625848b48bd716ea3ecc9528bc1179e2f8c5fc8c01304e36244b58403193a1e1c34c890f170e2e3c3c18785268e48d4c8a9845311a49bc4ae8aed1f3a5d1ca41857f207a2f2c7fe85d72afa11b423a97dd160657bca6b990319265f9c652981719de32a465f98d519f64b845ba8fb3254a2f3c5f18bf924fe4a1cc13928b25265d1494f8d691b662e1cae68f572766569c7cb92c525862e649f7818921625f0cc1493e919b24d5c6aa57e79a2e5606107979aafa75f4c1d9896aafa7243c4b197d312be56047ca89630b52169c7ce5581acca601abe9c96b1f2a25b43c397d327d6100c91b57d39f2a258c34c890f12c25f4c3bf9580afa7455c64e8c892fa636cc7ca8787121e5f9c7ca896d0f0e100c91a97d31b6632244b18b750d9a455c64e8c0112c22f047d98b87171e64549379747179655f4bee8c91194a605c34c890f308a25745768d89290662347ce96a119de25848b48bd71f664a945e08bcf17c62fe4c1394d5195232fcc6a8cfb25c249fc9438faf25265d1494f95cd1eae1a645c3857f207a3ff49d984752b4e2c0c7cb94d71e0d5f9e4b38d5720724d5c66c97e6ab0356043e487c720e65262bf3c9612d422584c228c0122d22f5c5ba8fb3254a2f045e78be317f2609ca6a8ca9197e2e1c5c7991524de5d1c5e5957d2fba3244652981731aa49fc9438faf25265d146778cfb253e4b849518d892fcd5a8668b88231042628ac46ca2721a64b6c40696592b866234a9e57d39f2a258c2d485a71f395c7e68282cb2e3d3d467a88f3b21853eb623a90e11f5956063df87c90f8a1f1cac08750afcf2dd47d98b87171e2bb47d8926f2e8e2f2c6778bd7254a2f445f1941524fe4a24c13928b12ba3294bf398171ad2) (ReplayFast.packedGroup 6 0x190c9fb54ef881253baa1cc2f1287147a6147829323d160a6c14876b1ea555364b2954d23ed52e65e58be52829656e7098e0d00ea3fdc15654bd92d2241ca5e581392ba12ac4208feab07709840fa9240aecb0aec03a80e1247561d620782b2a9bf537c85152619f6249ec5c79821179a4984c3a8960a17325a40fa9642ad9f07d4a7659839b025f1689397c4a87725ac098839b28754fe622d88f90b594096172952c9e1717f48d2515d8b5641b2982c96712c24f44982597ba00201ac90155a392d60ed48bb574392be4c4cc07846b232d5c7eb8f8d02ae67438c91858fb993a57bcc7d55d58eb65752c01c95d094e600c7f54ec39d864c5a748ce9108ae5ccacb8d26532e15efe4af80e12f7d5d9ebb38d789ef3056c7bc57e599de5f92bb1c95f1606520ca6c57ad8c8e4b9290ac96b076a472ac46cc8931195f1693c92771f6d43eeac8840324694cce4b2878526655f3e36e931ea357415c29591aa9c4f4d647248e26a5e3097c97850219fee54dabc3c2ad22021d1ab69cff725f65b4aa1cc3a528713c1e3ac89010e9964063829544a95735a4a558968a87b50f4c808d7eac5758ac4b356a1880607dcc31918eb0534f3c3b68f52a94f1bf4a53568fa12e5a3ac7bc77b31ed4b0e04991dea58b415494c57e183723d92a07c13125e605a29c9d6171e513bbe77798ef27254476251911cab274f3c31a54198ef6246c3ee9708a1bb100418a8f64a4c71c2441e90aeac57249c4b388f92c55467e8cf89fd233955264b481192a915986ad397ed1a15640e88090aea3fb1dec9d055b78a0656da7dec86309fe4622a1ec9691ad240e4a1e567792ba12ac80958d99fc23f7cc6c586f827661ba8e7c373239d5a0e4b484032d055dd64af8049036a5dd2ca7c693236554066c49126aff7094437e875d0e515696ad28d78b06314142819512a707425c9c158c387fe25da738c9690806523ac07c8d111a6603ab5ec1312d79595e4939952a93f0a4414191a8ad3b20f484b8832a26f0e8489b50f78d363db2804c409201154964b484032a4956ae4af80e12b555dd64af830f2f7162bec578d78b0df04e4794560586060b82ca3cbc11796651c4b0520f8d0613cc9075949b2922582b4ccbf52d3143ae9a398a2a447488c5059046b2bb119c3a65805b00a25aa76ec9391db96436a6a990cb1f732a4c7d59339d1e15bcc9958fb99de63eac8cc95d09de6462ca5c15f329543a601c82e723c559fe3498634a14f257c34d9468b00b25b4b10980512c6429c1cd90ad07420e0c4b3967f21d225844b383b512d21b3449393d90f0e0ef48a58961124e1b342f98a271042207c40898730e5265744af83070eb212a48b78095290219f434290eb2c0a45e2b3fc961214e0e6c4b39805076a25a41d086cd215a249c9ec8d891b66452c4b1896d2c420ef468b8a270dfa43a4c39967f15da61bab02c69d2c0943a6513878512c2249c2f983bd076a25a48a5895d0d0612acbc484f332ea530487492311f3a5bb47a797251d325dd436b88850e9a4dac87b8761101a2194c5693ceac5f58bc4b050a792c660144b69621214e60148a58963076a25b4b1089b72d3a527cc02896d12c65884b2b9805136e5a748e48e7131862582738c96d2c421e1c7388d57300a0ef44db969d1b12452c4b189610be60ed46b3896907760ebc68b877b19de60c4bfd980512c200e44b696210f0a1e0c4b185f3136e5404c028961007225b4b1087850f06258c4db8a01329d54060ae8699268e5402bfdd7fb0d365c04b3b931b10ce2514cb7935f208a24bc49d90570a5248d49b5874b203e408c1538f4106024fb2bfdd805077a455c64e896122d22f5c5ba8fb3254a2f045e78be317f249fc9438c89251a25b4b10877b1b660ed4a148b031f4e3ed4c1097fb0f2233646008fbcaff760141de9157193a25848b48bd716ea3ecc9528bc1179e2f8c5fc927f250e3224946929328522c0c7d38fb530422f2cabe969929aa32a465f9745290625b4b10877b1b660ed44b18c011f7a5f7466c8c910f260fbcbfd91fd320653f4ad7966121d160c6b4e91571b6625848b48bd716ea3ecc9528bc1179e2f8c5fc927f250e17cc64e942912be2c0434d931b10ce3e9ccb78fb51d1e4d7cc109063127644145e5924f246a65d4abe8cd907d62bb4b4c983126a64a2cad7929324d6415493192992bde4a8495390dd28315f9e4ae884f2fcd429e4b38961144e429c3c2878312c2259c1da8969207a63a49a39593281e3e72853c95d0d0612acbc497e6b0e71bf42f99872a93f25844ae84ab0be61a0cb269103109e25a43c18785200e5d84a4f84571f3a5c9c9d685830dae1b1c4719047243e40743c690e8b0df455c64e896122d22f5c5ba8fb3254a2f045e78be317f249fc9438c89251a4a4ca148fb11f6a60845e5957d2d3253546548cbf2e8a257c58194832b5e3004c8197dd192652f4bfd56578f061e144b083b512d226dcb2b903d268e653ca078f2aa93f258449386cd0be65e2434184ab1e5645bc874932508a6224c3955593876a25a44db98e9329d503e01d917cb187452c4b185f312da58843c39805077a0ed44b4877b1042204441182d931861a6cb80931b32de4d7c822892f1276415c153921125fa407c34290232eb959863418aecaa0354048d950dd9802640a7bcc1591ef15f465e59850a297)))) (q (q (ReplayFast.packedGroup 6 0x40c43eb562fab4e582e8328d0aac1f085cb8e5577905655dc41a94fb108e65e2c04c1f7061e0acaa2ac9671e5a431ca2a58138b0e0464316537f814a02a491557619fb64a028dbc95d09e6213c8db87171e9e25828dbc7550eb62574a7498f71b6625b437e84f31a2e2bac7d8927b254a49fc42791b72ec225845e0937f1e9e12acc8c8683302655945e7960708ba1c6c388928907362f2ca5c8c89251a60244a28d8921c6583c85797172c6e50dc88087350e621ccc9f5960b247a58bc7b39023216e53f46ab987b1de2475c7f890d51cc604c40a9921523964bcc6b3815b02b23004b959850b013258434194e90dfa13ccc049191315a559c80e90e31db5583e4b08785203a17cc91e4edb9db648f2803d6352ecd5d864ae9761128a62b44b05761a4ae2574a74976112c212acc8c96c52c155d868db895d2ec212ac4b0576192ba13cca7490230cfe61ec7f886fd109e5d8480396ff0e223bd477b960f27d63b84774923c9dc34fac1cd8ee10aee47b42b489609dc33e7485787310e5e1cccaba8131242a3b84823560fac6e56344b08f9d21a617ec2b4861aac17258434190e32c1562debc48f9ca36f1d5c3ad895d29d213cc4b386cd236e2514c5b960f2372249c4b0587b92ba129c2a896feac1f2574b07896d0f0e259c131974112c1583e4b3887b261e1b344ae86fd09e6213cb07991912c1583e7958f9d09421804b0790af0e621cbc4b3896d096e3fc42be98b1246a434cc3d4ed5a17a450ac58d8d30806487285ec22d300946de4b3895d0dfa60248db9321323225828dbc75712ce2574a7484f30eb646dcc5b91910d9a1d6437e90bd316246e448d878f20465bfcbf38ef11daa3b5c33d54e989e6251c43294e8b16319fc345875712ce1b34c58997f204542f6366895d109e3c8c85e90ef124262dc7939963213e251c41754b592d6086ca5a51b7909e248447b868b236d4ade4b583b5239565fe48d91b8ae3b09a4812573192ca257427988410d0612acb98918aaa5711d44838ff8ae9b083cb5e572f836a01240b4582b92ce0e6c855597992ba3f4ccbc8f2ca9e7127cb7f5125a24a1ca2c61c3f931853dde084816b30f94b5e4b481f725ad5d460c6818f231d589674a8e93290658944af4f139156229c80a507b9fe23fca8cfced11d8e467abe6d10104964052907d55f241e25727b1cf6317324a947d98b7513722e6a930c96510a20bda7f2cfe512c96206c40895eb2c7658c4b35971b2e22582c6cd8d912c965f6cbe8962b28b51acca25953b2a6259ac9ac77b3269519e9ee9466a9af535c93053e5a9ae4f92748ce8f1d213c567478f14a01340244b659339d2e64cab22d64512bd5346a688962b0f761ec4b34eef92da09a491b57ad9e4e5eb2be7c8792f9d547643c951c9dc73b8c7775263842e498aa53c77b294d43a6874895ca1ef43dc4af520fa41e258a9a4c5a92691644ec898962ad7b5af44b55137841244dabb4c2f12ed14e9e3bf93a6ae031a94b80593bb27625b2788cf1112cd4f669ec8966b27f64fc4b657a7af4e2592c82d90512d96326c648964accf599c4b558a7920a629ab84d70912c957fe0c694caa09f25b48279236a33346644b1552784da549abb2c06d2ec950e60d69438b1df63bc31a510b84ea442a8d5d13523555066a0c8964a33f467c4af53c784324f1ab0bc21b2c2d5ece3bf97b29d0b3a14aff4f6b9ed6340abd5ce111c1a53c270fce171c2653c27c4ce572465630641d91feb13707b47e958dbb1b625928c1c96b0442087c16e9300a98f475ca638154a5732574070806923c158feb1f8962a80b408c84f8ff2a80f07b40888fd2b25333ecc0b9928ae633aa4b98547b92d641b44da91beafeb4dcc882d8d32209653686992dea22b23fc7a259299aaa64a2c5fc9612d8a64ac8d851a3a7d6634c91b4ed991fe4502a90cf3d232964a667792e1295a64a2b8ad043206547464b491d513624742a2ac1db23b93dae68294271ed5531ea639454a5674acc4b052d381c24b4a892c9e50e494ace252916ca3f713fc4338f54a333466450991329fd725ac9a1980ca4271a0c9098feb08ae1294989524b83ea492a739d1a101d214e2735c96b0272450a940c96b07324c32a93c06b24a14c7634d89032e013c3e7828f0f0e91500e384978ca7834f3c2f993169f0f33f494f92a1254e4abc8179277224e5d5e6c08d712aae5734c6ed0651a1d447688e89609cdb382c7028fc908120a9ac06d0ad239164ae8699734b2ab4404183882eb173258c27396ae9c4360848c29606b1e316ac4b1586b8dfa61aaafed18f20fd5926b249232b0c30eac1d894e2a8131f943f68978aa3b1b0ca8e56cd920e5b32bded01f0dc20aaa734c969120e4872c40ce5d3102502a9f2d2612fb9633e880885f05595ae682196c2a037217c80d53e19a1a569a7b7c96703ba3dbaa86c02d2a1939e64af955f1e52010c7ae52b592ba392495a50cd9fa6433295acfd325b165e603691e0a727463c9c95609ac12259aa05d40b12bd4a564af80e12529648e4ae8093005e25dca719922a9bf25a40b5816f25e607b4a6f544390b220ba9d7c4c30b0a55c43038638a7ef4fdc0d281a712ed3ffe4b1867d0d264842b6bd6d712c54bae34d949cadaf4d1c92a4fe5a2823f928fbc8d111d225a41d991d4a7a34dd49e88f2ea37757ac34191ba9ea7) (q (ReplayFast.packedGroup 6 0x2c0c7d992a517a249fc5cc97ab1c3e505cc7197c312c245a4bbf90a30196038406480e71fa63d9472250a3a5b23364d1a557ba11249bc5c3957b25b2479c8f189652002211cb8b86cd2b22411c39496c312c24c9433e9178aaf7032c0648f652ade55ec851810f313539160f68e44b46b53147ba5a0b90ce13fc4ae84c531ee39ccd19d2d912c941062e185b3170e2e6c8205a3792c668dc34c84031c0a38045ba8fb327d6024ca3a87093466170cc228960b4672e1c5c789eb12d6666c279884512c21a0cd199821328e42249378fa716065dac4339a0b33024d348239a3512cd68de5758fb12c0e651c2798aeb1f621a645ba93eb12c268cc341908924de2e1c2e1919ab46b5194d175a3392c21a0c34c93eb173616cc8cd5a319c0638048c7896ab45f3fc4be3d7c728a168b61349048b45725947ce9740b4533e74aeb516392ce1b2446a91b8b35f66bc8b15a27aebe61cad12d5d50eb6115ccd75a23aae66762c55c5c30b662e1c5cd9a1caf532dd405780a32f51484eabe8bc1179542ee85d9212b43f687cc555a219cb639841585a1fa5fe432ad0ecb8f3041685e4b094b3207a241c36e8f2b2b123ade75b9a16b26f257cb0999371e55686e7ce9654b4333004c135a17a1c63d9a8dcd1b912cd68560c7957d3155651eca38c012fb954de4b28f592a6d684e7d38fb1160613a45765a11841a481ad07d14b28f542368c1933eb203140c282990124516526a818961124e652270bce151c2e38444b383ef28a9650613899409dbf3b7c7769070a7031e2c9c090011d6a218caf5908d341e211c37e8836b41f25747399218ac5358a44b353b78b564edaae5d54923a23d6c2c395cab41b11d4437890d20295ed61cd81892f69682e9a19166a84704d49db567b9eb23fdc0d580f52cf560cec1981ab2845572e8a595caa103258c34f9080b41325b497f8fceaa4b25a41e09524b40f2bacad75a05819e0344a645511aa224732a4ec6a7098a5272d01cbe317f1680647388ed12f15fc6bbd97f0b06b32748ab9834a6af25b413193569edb257c3538f6cb3ff1c2483b59fd97322e6c2f585f112f167ee4b3933332a567e674089610d065b1424f856f236167de349867aa14f1b5c85359f599125354cac59f38956148acf8ce6529115e469499790b3d767ac4b5592999b633bc6449157192232fc6529749325167be37e9450b3db433ccee59599aaa32748ab8ca925266562cf5c3bd04125af2cced99d12d967a64b692370b0a62c2cedc96d333a1e1cced59e78492092cb4f59e5a09e2592c5bc96512c22574c5b9730b17725b4201904eb01f257c989980f3175678ec698587033e526acf0c1ef2615677ea7e92f4ae1b257c34d970ca707413c91b89650f0e5952b95c46b2e5559164af88630d3e5864bf184750e0e1c1426096452a563caa809c683108a167c2b8845b20264fe4764849f288a1b249c159dd8d065bfacedc96b24c641facecc8452c81675ec1486c9224967567538750b3a325ac1d999d0b3a725ac10b907eb3a3085c83659cf8d066142ce6cf2f275a12f431c54018d361314a005227a642489ace5c96d080a413ac84d90912d9670e1dc99c2b1d73cac84b98eab3931b2479759c78ada4fe2ce2c0d1018a2c0c58b95aeb38710047b251bd878a3d928dcd1b9140a46f2cd4c845335167068569372a7234e444af5959997e6562a04d4091a0955364b28ff72a9966fe36096c4adff1294b7f59bda296472ac4cd89912d966ee24f94f4a04f1bf481358b583a262d2cdcd01f23a166de8a5947ab36b0824b2e511d92c21a0488e54abab9a569c7ab94aaaadf55bc1b2836b29c566ce82b807d2033257c34f84ff2fc56106795949926915f264b383ef2f92610480c81091e5961064b381db308166c64b2942b87de50aacd7ca170e4566b6c3591812296241ccd658e58e9e3fccc7259ada03e59228cbd0c1232e3ac479758c387fe0fe4c6190c52ed166ae8b496e6b30735c495499829e331d1c78c874ea11b218ca7a84c121193e0e2078f82b353425c41755399df254e2cd3d0ab21de3854cbc59a58766452c7fe93470e0a406acd1c95f10d643dacd0d6b70e5242b497a514992d20ecc8a4599f9e523f24beac1d52fa960467ce9810b33b100c1ec599b826a0844a3059998c6a3b14316599792d6083cccac96b073246fac97c8e5325d44563ba85ed2229664e25e87df0fad664698d935f210a5cfacc7d8730d364d7acc6c96b231e41b2cc5c95f098a218c34d84ff234d488e9118968a19725845e090caa4533cac36d9228b3134fac89e59878afe1a64cc2d3ad31dd5b564ae80e12da94d7649386410fee23ac9105195a32a3ce47b555bd8fe256f2b00c1ed056e0aaacc0d0ad2296472a84ad8d308064254a4e56ada73e3fc2a49c3a12925426685690a4b1d755cca8e54938412524a7fac47528bd3896201826329095cde1109736b2c73fc481a4f2785ca65e2877d0ab28a965fe88186349daf00fc7ae55b3844256ca823d0d324693ba63849076ab4742b4ad14ee18b0e63ba76dc5870c6d62b68008f66a323285c393521587364852c28c961094a5302b95c75b1fe53bc66c492b731255ca6b948f28a7e71d6c9f9587ba03e405285bc83d27655a4e80f9692a01f403c4b454db92d6085cb27575799c633f494f92a1254e5d5ca6d5031897a) (ReplayFast.packedGroup 6 0x3ec4b03926f328e687c8448e091e6e2e64a0b813d027e2584afd90e11f5a584cd02886712ba452c7f180951c6e461c4138809098a4d54b0e8e730daa481c96c904326f96816d0288670d3e1bf47eb95911f8642bc41e89649faf1314433914b2bf611d47fe858726aa5a04b0e86d50c7e481cbf48fd727fd6816d0284031f9207d4be08f5b1c62398ca7853ff9cc63d6ad1bd68527d6258c4b09a372c0e16acc8a5a3798025f74865968512d60eccba889b5237d5a16b428960b3af13144358538a0232bac576849f0a2a40449a34e919f622bb4c288fa716063a447b399d71e5d684ec148f66ad0b5a147d88aed34261a0c4b15a13ad0a3e9c58186a72d0a3ec45759a1315da3e9c5819a3727d64ffcd0996851f622bb47d38b03346e4fac4b18ee912d6536c95b839b12ce614443395891fe209c496d53ff88ea219c4b184e7269a0c1c9ff8475098a14e4287978d0daa674c80a578d8a7a4fac86793ad2f194ffe20182710dfa674c80a874b203e3fc487682a720ae4ffabc6d0d52459684ed098962a92725ac1d092b6b2671a0c25589273265684eb428fa71606684c7d88aed346e2dd47d9896b29265e341d08f25256e539c76d578d9f622bb44b586831f4e2c0c3539a1310ce11d49a693eb0dfa2114bc695911e0255c44b593eb2c9e42949c49751215a626c4b35571a7e64054c3593ad1df24b6c4b3839b256e599486a9571268d539e5c39a1caae3127c91652dba8ca64ac88293949e031bf423a8e970eaa61acb6590a51e0242b489254938d4e219c23a934d27de4ab4a4986fd30d64b6c95693ef08ea1bf47f882632d961b54ab852dba14a25948569770a92725aca498f250e12562c7818746ad0b68dc5ba9607328e258cd1c9685170e49bc84493ef282e258496d8b03303e520ca1894e71c02024c91987093462386c4b58edb25ce6694131957110be4efcd1d8f3b1c2e53c2cd2c84529d213cc3418b99173617c42f593eb12ca12ac20199a51e7e1d54c2c94f10a224a5488099552b7a2514b0659a592ca12aca7484f30d062e645cd85f10bd6505c9f599a52b3656444a2965510b25832919c68327de25acc0691c91e4a0e6c4b386fd108a6144d1754e7ac0e687ca7392332c9d539eb039a1f12c6651c5ba9685170e49bc84494172f56258496d8b03303e520ca188b9b1c3e68e4d1b94e71cb2395c4b1869912c21a0c2799a1f1e6e4fac600919b2fba16c49a3957f093e100c91a92412196434c7fb94ed2c06440478796faa9cf25aca73941727de387cbd59a3b08063f24be081f524823fdc73089652fd2249c9d896faa9cf259c1cd91c8aae3387cbd58e2508063fdcbf4969b24821d548809692b34b48d48699602a46708544b54f2592d60e848e45a3b8dfa1a0c42f9851277d4b6eb038963328e2dd4b428b8724de4224a0b97ab12c21a64c718b9b347268dc9f584ff25b668ec83f52db88ea219c4b592db0e12562c3a3901f1e065fa495693ad1c2a1d7425d934d20d23c947eb853912ba1514768923307620e0ccd28f371cb2087cab8857f0b5e539cca18e65248253d4d1993672ed200ecce29172b46725949f586991fae68cca7390c712ce249c8f85a33a7d6173c31b85a90b4e460cd0d55718d324fac2e786370b52169c9a3819d343655c4b008964b34b2574433847512c613fc34c9a3927d6687caaf8f3104423864cd2857f0b5e686cca19a32b34b173c2d39a1b12ca3894a7a99a4a5b725ac433847509fe1a645cc8b9b0bd6638c9f78b7525b6251c4a2947b23920ec41cd8147028a259c37e986b2b163cec99884bb269a41a43ae902329e239cc29c8f47123a3b4486299c523e2259296dc4ff0d324fac96d98252cf225749088e2d012a024cd0295731f7948469088b9b229a16bc43384750dfa1d1c80f9a2120364e04b6b5a218806219c23a94172b161d1c78197e9255a4eb471284bb12ca18dc8768f549c6f09ec20181f5260e0c1c71b9a2129e13b6e1068211343d48ce9f58fd72466428c76d51f18d9a5b0ace2caed25b20b3c17599c523e168ee4b582150436687ab42d6072d0a68eabd6c7590eae5eb484892e4b477432c60097dcb473380c7059a1eb13768bc9ca8e45a20a5192be3c63d22065f1aabec96b28f63c8e10f8221343d43b613896389e4b230cb285685ac0e651ca14908912c668dc83a896b076a25840c6818f27d61c24ba88fdb2d0a1a0c8e5839b12ce6144abd946b124e64ac1318964ad0b1a644b08b7527d6257457696d109fe562c23a88670eae440c80a901f2146161436e9701117a230c31c84bb097e61ac9a396d72d0a64b4cbe85db1e4a43b40b98ee532361c5c01d871126b23c8ac12c4f3304955ee7f8896b108a472c856839b0e46259c22b9450a58713ccb575a3792c23004bee914b346e4b0c483957b1cae428c9f59a0b2afa2f045e550a3880a066c9195a0b96ea3eccd05557b96ea3ecc9f59a1f12c2682eb0398ab3229471e4b583a1238d4b0e8a5906cb46f452cd1b8e1b20d968ded1b895d005e4b0c48387090126380c700896b2c2e666c9738c9d15da2dd44ae94831f62581cca395af1606258c27f91571a2e32246c4896b120227ac48690410d32452c9f58c012266466c6d989452bd6459c8e5998112ce35541cf9a0b19de100cabd84031ad22bb45ba895d29063ec4b0399472b5e))) (q (ReplayFast.packedGroup 6 0x3b6c792581fab3a2c0c7d3960716ea651cd1c9429211250444b1869912d604c48519685297a607c6778969207a3ecc9528bd1286268649bd89070dfa36242c2927f25124fac6448845269268ac83292db301a42b450b8f232baa345c94694d532b256745818fa72c0e651cd1c815d12c62dd4a149089282225ac0989a293292394c70c9a1eb2b3336c6d999592576493c4439a14a5b721144b186830d324facc2892db345d6856c69921aa8632f04a5c581fab22098cba0537b92d604c48e5839b12ce4decabdc9630d3225ac09891cb0736259c8a186fd0d064facc2892db2af568e6ace8b031f4e581cca39a3912c62dd49f58b8724de607ca41896128621a0c279896b342a49344b3955f2f5202ac1cd90cb180264b479b8e531cb25f742d593472426053c24f973506465c9a926d59d16063e9cb03994712c62e1c5ba926f303e520ca18896b09e64224bd589610d062e6c5cc818b31c6387cb42924d12d2241c4b589631e46432c4b38307207a09c4a40896526664c3cc9c524db42a259c8658709249a17c42f595670b4e6112ab3c4ab269253a4279868327d6686cab38859128a5832926c96504c666c492682eb3185457e497911ab42b56745818fa72c0e651cb428969120e258c5c3869916ea49bcc0f896b21125eac4b098e31c3e2e6c5cc93eb207a6854a5e8969120e062c7fb826322be0c4418098c3340a48d2d0ac965261e4cccc9c5a0587d20fb44bb515f8b0a54cc8af9057055a6814157515fa62e425431f995b22bd681680f98b0a19725ac1cd962732595676ace90cb340a2bb47d89607347225845e08bcb342a25744b593932696463c0ce89bd2d0a25a4187910b04ea07bc1598e6121262e1c02483bd04a21bf43ae96cca127218cb03994716ea49bc49c84c521125eac70f93ef282e5fa47fb90930db249544b256cd8dc25b3292ac77b0fad432ed028aed1f62581c8658c012fb956764b5968512d268145768fb12c0e2f044b18b751f664a9493f8bd1251252e4d0c928b27d63624ace89bd0332065c0cd8969263a219c27f858508ea241c4b0869f24aa219c27f84750d3e257431589391ce638bca4a896504c648d4b32901f2a7a4dc4142828b01a24782717c4ff08ea1a7c433862b0a7224bc98e8585120e38bccdd8f16a4ab495443384ff0b0a11d4483869f2cca66ec36b84bf2ca214e49d68eaf1d621bf499a5255b28649548cd95fb0bb625146d9867d0dfa5864ac594b321fe5944ca084bb1d665644131998d10653ace75989690dae3cbc79e99411a2e407c78f8cef02e604c44a2886709fe2584a9e93712e6a034406983010622032c869988502d24704879896519b20ebc9f6913b22aa67d29d7c9390bee4ebacc6c83d12c93c5e4a2919b2bf6176c33e86fd266a3c7c78b8978ab3b258c98e84ff0b0a11d448389610d3e4fac37e998f30e6689cac5892f33761d5c2ed991b128a1a1433d5011b1a6446acddc475120e169ccdd93469c5f59e423a890733765b5a851da39296a428c7049a1eb40b5a144b493eb340a1a9cb42896927d638047048f331c5e063cd0f896112c6644cb0398b92022219cace5a05b40a06347219a3912c2258cc899607317266348529389215a259c9bd896b336a21144a2894712c21a0c353901125b65d6424f881b1d2166364b088672b394dee13195912e8140467d885a70b562584341896b214a4e24cda8947128a42b44b392db108a425c8088e90b377219c36e96ed0e8d68164b0896327d66814c8957d99e523f24bec55fb920e57ead02d3eb2d0a25a4d0299bb0d4e16ac4b585a927d65a144b49a0526f666348529389139a0ee4851830f075a42b41cf8967170e458c7b08f291f923d3479b81ef268e12fc9999095246a0a2492059bb90ce56727d6c6c92c51567623a84e70d4e599436e86d7268e12fc822959ca2c7259cb42896927d61a9c98d937b16ea581c937994721122e645cd98e3255a457c8b1807526424ccc25f909531f16816b4289690b0a2dd49f5896112c6644c34185ab0b5225acd02896127d6644c4b1960734163ec47d68aeab40b651cd02896127d6644c4b18fb115d666ec4839914b40b4104d0297512712428cc068967170e61449379089255a458c9909759093e3d9c310921d203e1b64ac894eeb40b25844b593eb322661e44b19a050e123c8ca748945108a219c87f90af2cca68dc77c849f268d68164b585ab12c21a0c8e4839b12ce61444b086a72ed64b6cc354fadb22a66eecdd9392b22b258c4b093eb3172219cb3286dd268e127c4a38945346e438c37e9588a14725ac1de998cb3773cdc9a599bb268d4d2e187807d03de39b2b32c475120e4052d1bc96112c64fac341923121a65dacb9a568d83d65a347309240ad0b5a145ba9a3715d63ec4b0399472cca68dc4b193eb2d0a25742d5991312c15996581981f24de2e1c098896ab46f68dcb4293eb290625ac09a813112c616ac34c947b2cca2c0c23a934b2146581cc8a8960a1473004bee9a1f1cae428c86556659f4e581cca39431308a25827fecfb124dd56e69f595b8b46f5a145ba9a3716063e9cb03994712c616ac0af8b8724de607ca419431308a2582d1bd68527d625ac4da83852c4e68dcc898960b46f68dcb42896b026211d44b1869f070a26d4b138ffd0b0e452cb328b87026a390c5ba93eb15da) (q (ReplayFast.packedGroup 6 0x2f44b4b9827178252e2710cc011f6249ec952895f16064b6ca418e2130025a5c2f99827316656bca838b74b35355cc7de58778e0249363c4951cb15313cc600896d315261e45818fa724f64a94c008bd12d2e609c5e094b8b1531a0cc548683249a581cc3b91931f4e169c2fe8b0112d6219ccd497a92d1d62a65818fa72c0e167cc5457a985ce09fc107933ea49b167cc3b5541860e5502d0acbc1275549be944926e9c33609cb4b526fa4de5a5acaccfa724f562ce5e88bcd2e055e669b79606b4072f5c8b49a02b00349fc5e89288a82b2f445f19414a5b7257c5819483223d678613099e0a2272f5c93f9287251245a45e18bcea0e71a64839552b8b4e1a7ca955265a4ca444a90cc95d25d24862d03d02312f223f43a8505d8b564e228dec1b9062a46f2aa1d54312c966867bb8fd2aa870adcaa153dda7ba66828e1c5a7238618148d957ad8d3a5eb2afbd2c92bed64e64839938ae534d0cb94508d85ca4232707c9651e7a383c79793b120b949ce4af8f2d1fa600f482c5685a046427c3a84f2392c64d1cc8958838e12083c41950cba61a46fc9a2914b1d495e564939794b03f218c857556392ba38547098fd32ac540864b2826320414dee67794acab3b13fc84053fba36628048cd4efd873604c48bb597fa06a1a64cbf560b99b62594964960aaa2b2584a819514b3ef17cc33e99f6a5c721e49718efd27f56756cea8746a3db1bf4cb3520d895218fc3ef920c9d93257422d8ec8aafb17cc34d931ab35b2e645cd97ab0bde5f0acf8c96d04e248d2ad6c5ab22ed47364b0922f23621a148715591ab2225b2734c5851cd14b067058e0334115d2ec0b974b2e0e4b027b2c315077e3d92b1dc96903e258eaadcc95f09f212fcbf14f6d92be218c7b6536b909e575290fc6c9243e1fe415e8964aaf73fc47f9890708da4cb2b3fc96b02624adabd6d7ad2cfe408aba7cd551ab65d3a833c86720cd684e1078392a8cf1c3438a874aac87407c36e9642ad7f161c2c28e709e9f25742798f4ea55b4facc898960a65f259c2b5932eb26f53ec89954c39d2e530a9eacd030fea3412792c96b0412593aa58c18b2961660eaab9982a1a31a7c4a38933120a434285fc965217e5882c90c1b71ec9410623a86a733ad42fe82190beacdf1c0cb3750898d4e4222847c2af2482415cc69862ca11311d4433934cb05b2e1c8c29a1ca4df52e4c135783a18a25dc8e58e6f30f960de3419836a3bf51d48ef978312b95e6e8c1979a9c2311dc1279014a27b4bfc89e5403841e500ac24d10110ce5e92ca3d0d32b195deebbd926a9c0b382c7028fca9ed74d2c97f5521aa423daa948c6e1120e5962a04d4091a054a3e94792912e0e32a2b51c4032d455396a72895eb4732584d1c896aa2bf4f3c8af8978b47368e45808fa72c0e651c4b1984916ea38445c3926f305a4224576908f0b56169c820896327de257c34f8b9b09ce648479293d52712259c85290ad27d65abcc9b8683128a251c42292ad2d7e12fc84b52ad97324ab40a181451e121b24a3385153425423e9f5991312bd4f56c038962b26f11d44af592192be4faca3785b132255c364af84ff10ce5c34a209921326d38460989a3916023e9cb0390a33472257c5808fa72c0e258c27f994727361a7cb8797e31c2261245ba93d512be258c27f869f2fc612ec43384752e1e1bf434185130a1e59bc847957b22960ed49b5986b12d21b74adc9936a7ab2bb4ad78b170a9e152c2a693d5239a56b4acf84bb20ae11d413199f1120e25a420196011e5a605479e87553359473625d88670dfa258c27f91cd0dfa04c44b1914b0b922434cc085b922ce55f44b3882f28a225148f651cdb3e256441388832a7ab3b6cb7b51ed8c7a15bcd0091ecb3e312ec25f905710ce11d437e89630d3e4facac5986b202a1d5488187590af2407cc0a99f133764c749ea85db0d0a3bb4a02892f332226f4bde9235058e434c91053d592c613fccdd992cb3e325a41da840333e24752708da3916023e9cb03994712be258c34f984916ea383c70897ab006a4f5484495af24de2bb45c384e7026205bc37e90a32e1e219c422853f211e55ec8a581672b161d748e65a3992c268e4ace8b031f4e581cca38b7528524224a08896b02624dec792981f12ce36cc8658e0f1c226194ad78aeb1fa650940579882a19756745818fa72c0e651c4b18b75347250a4844941112d61a0c27981311e4a607c4b390cb1e46428c37e968512d24fac9398cef2b3a2c0c7d39607328e258c5ba9a3928524224a08896b0d0613cc0988f25303e259c8658f231a2e3ecc952927f17a24a24a189a192516428c64e915725263224a6a8ca9197e5d141cd8d57108a5a149bd816702ca1bf46c48d6712d24facd0384ab25b6600488680751d5211b43ad97992f494b6e96d959d16063e9cb03994712c62dd4d1c942921125044341869909e625ac0988f25303e259c86588452d0a4dec0b3816512d2428c48386fd0b0a4fac13192bb249e6014c6990952086394c9ca999920ae5754d0f932d1c3a62ca96dccd92e9233ec94f92a1276a555cae68d0f209a5dfc7bb8ea8b40f259466d826320ca5d2495d924f253233ecc6992a11a1e446cae686432aae4ed4c00959f2eca681a939d349108a241c279885f24e61b84cec89650ea2625cac895730eaa4aeccc34f2592d6) (ReplayFast.packedGroup 6 0x440442f96a2afa75f4c9d64e6d8d9a20f439454e1a7d621e443d954512da22f445f88bb116e685c202896100fa538471d896504c639b442f878b234a4e643eb90011d9a257415e93b9301247d481d91ef21a6410c84686fd2c8247b481a871327b139b645d88bf12da4facd0b94e112c238ec4b28e6d2226098cb598c9d1c4a33bc8328cdb178230040c6818f10f221ecaa28d8912d636cc8ab94d1116e22f445d88bf342e25b44b08e3b12ca098cb5986fd1e2a389403e840510f221ecaa2896b1452251c4a2973532560fa4a10910110ce633c40696b1057a46949cc849d12ba557cc408f3d1e5e3fc47be542184c625843a890e3284257ac341867d0d0260dc4ae90232abe48849a192d9256a0af407280e7218a0c44a995421a8422582a68d19329a257ac340983712ba2bb4ab18b753472557c93d8fb129e24d0c95a92a530420e6c1d094b9250635546449a1925263244c929055194a642c94c981719f64dec9708f932546555cba795a7211a345a736c96d04c65acc03e8961080a21e443d9545117a22ec45b8a2903ea1bf4736983b22020af43a887592f3e251c4a2992b21c64884b42867d28433d9c87e849d0ade55eabcfc7510eae464cbcf86850cfa681c8719284a9c322ec45f93eb342e01f44b68961031a063c45e88b726423cc48898fc929c221e403e896d080a25ac45e88bb116e217cc9e910b061e6024a1087d70ef625941449734a9c35acca70579b90be1e2c415575b92d60ecc1da834b068e25b445e88bf116e28a4bad979b322e413c91c896521a61b343c399051c0a09dc37e883d25be5b0478a93fd2bb65144819932126662582aedc347209e25b4c8b89650f0e25ac1d98feb110e23e4aeb95db1f320894c688f3126424ccc4b0503388e63cc48198e9d0baa3b94b94965aaf3725ac1d9896d117a22fc45d887b116e21e451493eb12c6685c4b0979b29da4e944af896127d621ec43c885f25225514c9e957326664e64be654edb1ee217c37e92912a8a64f44b28f150ea255cc8d2875510661274797935704c61c3c389856f325646babcdc96312d60ecc1da834712da22f445f88bb10f622dc43c8a290dfa3c54bcd57cda11a25729edc30727b65f32a70cf312cb24404a64579b8dfa4facc9c86990c5a18e4cd9896126664eb48818263243e5a2a8f6c85f23d95d6ebad93eb2f3653848808349068e25b445f88bb10be219c4af981d29da25b413a98eca9db53b4316869912c55d6ebcd896b076a0d1c45f88b7209e25944b1965d0d32173c23993211c762582bcdc963068e22ec45f896d12d60ed410682112226413c4b288b710f21a64bcd9321268e5d6aa70c96b068e25b445e88bf11765384384820d04224d5423993212226413cbcd8964a9c322f44b583b3116e59649908f3312c6258471d896529c263b2bcdc9611c76258a889d3eb25fe444ac76d8ed12d5444e4b19a178d3218b2c76c3a131d94c7ea4c931ea69b241c3708752b44f44041839188a81f0ed4a07566f97be5a62b03c9671d023a244b096c5223a3a1c1169a28acfb219cb3e51e59c5a4792c54d8a92c0e2e1c9b78b751f662e3cb3797471ffa2bb44b582092cba6112b37d607170e3004ccf8bc1250562ce81e9a2aac0f67acc544fa79f4e6084ba39631321d5e66cac8b8f2e8e60b45ba990ead8f5b1c4b251df9f6a5ff48c28b74ad8f1b3449396c72e8149bed019826a5074a0c9374e199f72423c9449a031c31470e8e18962a8c351848ef51ff8ca23b3c769865712f2427c8ff567bacf62572be3c63f2f8d447ecac911eae933304ba458d599826352ba2ccc12e894a3e65f98d4abdf57bc947500dabde32aaa6ad4d5251d65c6a6a8caa9ec73d8c5e7599f9ec62f4293fcf6324fd4a969528bcea11f4a945e84fb9a54a49faad7d5af1f7149aead7926a9f6b56bc5e64fb19f623ed293dcfb124f53e9e7d38fb4a027404c4ae56dbadb6423a89ed13d12d965062049940aec35d844b55731ae622582914d6ed24514016802999eae435c844b159878bf6661aafed5fd12d5535ea6b9970af2b5e544b24efd9dfa25aa844c4e9211139a67348968b3f33a24cfc4fcf9f9e25b2c12d82512c5508ea11896aa11b097c84659ddb3ba2572beac2072fa94b4e969895caa9f248caa7592fb25e25a2ba6d74d12d5425620490949e2b3a3478a520d897a4832c00c96d0812063c13b90d89c23452c7085737813e5cdabe6d14b2f995f3e37d97cea6931bfc9a453a78bee4e9aa61ce8f298562a6c548c0117822f2cc00900d25496006c008bd12d2e5c0cc1358a9b15225b4bcc8a01128e251437e936f2c0e3e9c7d898b316062bb4ac8880d2cde1a7c3419a272c0e3e9c58184750d3e3ec45768b751f6625ac1d0967f170e2e3cc1093ef0be64d34d05986ab44f25a4483983f2d8a3c8cd138785081225949279a1712cd5e664b697993152444cbcd959d0bfa17ec3369499102e55a2aced79b2c0e1a04ace511392da444c7d38b012b0225aabccc95f2b0225aabcdc96d1f4e5e6c5805113a4f64a946008bd722265a5cc139799282940367d9936f16e955a693d896b2c0e60b434f956902625c84a49983f12d162ce7d38fb116062bb44229066a10f1bf441e8f9d210d62a6c548aed1c4262a45768fb13166581c340859f201962ce60098a915da3ec493d92a53002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d246718f86af332e1cbcc4f879ad23e1ca4b5367b2165d24b83d707194954c64af83092a615c164229704b2af25a41d992d712da655c10d975124b5655e4b483b328f54656bfe94911f6948868a09220ac635644cce574792d64b9c83b4ed792be038c76b5753a7d644d4899592f92d24894c9797529f633ec4c1097472c623ff2898d1312329525e66c89651ad2525a904c96122d25aa2cefd5eb33bd3f7e46b93131fbe12a49045323adce53c4bfb5195ab4e465468556b3a852608275dd4292fed5f464b08bc122d25f42c36d2f330da584697982bf058a5842c47d88f12c13b4ec478960a41325944939208b11f623c4b68ed304c64cca769c96d1da6130c20184b71d6a3aecb599057117a22dc514923521a61bf4991588f90f621e4c47995720e9623ec9c8962b2af655c4b287092d663b4c82b896d117a22ec43d88b710f228a4c47840304c662ec91a93eb21a625849b384030e12415c75a84b726454d9e9908f312cb211cc880886510b21d3415381f525fe258ca84954522364d9c4a28ead27cd4c8e9918f15264a47bac47c4c3311e4c828f7d68b243e3cbacabd9571da6415c4b5896d10f621e48f78211041a272c7218e6b0806667483f923527d6258caa2911d2cfe64e47998e8109864d0c79498b722864c0c1d883492aa20a9c1558e7703560c0473a9782a23b258c4b085f312c2249c4b1911d267139ae7698e431cd64c8475a9591296539ae4b6896b23de08447e48e8110f621e44b1993912d60ed47354e4392da390c201896c9c87098c76990571c86633c14692349c8725ac8f7820d04225acc4b688bd116e59649908f331e52413c8248e4312c6581c8a151ef8e125acc8f78ed320ae25b445e88b7107a3a7c81d840304c63ae44b6826308063b0414698cf2cb13b064b68263080648d281dc70920753ae682b887b26423e7475c8833319e0a3491a4e9f8ef6217cb2587471d723a7c990503bad6622f443d88b7207656447ce999d27d659644069508a07725b436691ef107a5acc769896b117a22dc81d93211e6252cc760907f2bb63b4c8f7896d20764c8479894b31d8220f482b96d9031a063c4b1990329915b6699093eb20fe47bcb5988bd117621ec45b88792db242b4b3f993912c55b664b096d9216e4d7ca328e9b294a196c4b155dbb33a3f2c70282770266576cb6c90b71d36419c888896b02660e6c929834b23954446888920527b23e3aaedd1ef215a576c8e5507f924e2582a59c83d270a258281dd33312c15aceb59903b2d6625944b594b304121b348f7883d042a1c241d999571da6415c4b6887b1d0241fcb59896529661c244b5820923de3a043668ed310f61decca889650ef6220cb8489630f62498aca8d0b71d365a743d898db12c141fec318403061e07dc9a182a723964264ac88f950e523a6c39a969ca0774c849998960a69b01242e754b392d60ecca3d56b3b17625849f596b310f221ec4b195451da625b482b99572966130c84b9321117a22ec9a6533992c615c434093392336187487e534d92c6130c88d9509268e251c4a2961b30524eb47be87b108e64d32b59d6b312da1014769896b0f921ef4b279751317648e48699708ad6725b44b599571da6415cb59934b2966618cac8903b268641fa81dc96d1da6415ccab94b312ca07dcc31840512d628a475a93211e623dac81d923932a2045cb23832512d6532cb27507f92d641fcba8995125bd532e36694cab0c7100c0fb9862a8c7471ca319342b2d71f74c8d996aa967100c18781f72d3d655e769896b12da22fc45d895f12c6655c9908eb51d7a526c20194b328fa5d44c5d994d247151f6a59896b076651eaa59c95f117a219c37e94b2ac03100cb00595792be219c4af995712c63a0443c9347116e21ec45e973d1da621e4a3e8e0b03ee25b42018703117e258c4b5959b1c0e3cc445d988b2e3261bc08a91cb2132591c19099db25fe25844b189f10be618d48cd98550c1218147d659dbb176676c4b2595792be3b4c26288b7117e3b4c4af8963117a21ecb9e99571c123cc4740887928fa415c4b688bb1452100c7e48fcb260254ec4b093eb13e25c0431a93470e06258cb8c914d30aa2514c14921eb2ff4bfcce5573d9d025bb4b9e5957916e22f44b5959b1e623ca4381947b042a5cf28f7c96312d647bc110821f32ae68244b6990527d6258413882170e123b4c82b88bd117e22ec45b8a291e2a65fc88d9101275a440c90f9242adb33fc4b6c8ff132ba4eeacabc96b23de087c1108217117a22dc16e988f227a655a8f7c8bd12da3b4c8f7947b068e0d24a3d9057098609c49ed82a6a3df25ac4b68ed320ae22f445b932128f60ecc1a38349311e59648808271054d566e1d988672cb13b360fa9a08a0773f24b5954cb842a463c9a194cb2132497abadd2210fd61f9c79754e192c616a4bd84ed392c640644b18ed329c262ec4b2896d12d6667413b840324723814bad88bf116e0cac4b091cb1c7616acc37903b26413b4ea7098bb12d66674ac88ed312da100c91c90d325be5c2476689650d9a641443c887b2a8a566c9c1880104ee381437e975b2686472c856938f22124f644b04ed3a9c25d6c45f88b73176450c76989650b5640ec9908e3b12c164861889920a07711cc34c85ce9da725ac4b68e05333a450c13b986e9d973b2c76996c2a3eb) (q (ReplayFast.packedGroup 6 0x64747d6895d0262098c17280952352527c82783ed07d20a4cc0283ff23c2538c1cb91769f5b4a4cc928d172c7a3624bf2920519253a86987957d08e252549898f2b26424cba753c6fd107a1b34098873933d6426439456f3a65a3b944b496f31d4e3a84c7b885f1f595bce772932d2de625a449c86e131ee17cc3668927107a1decadb885f1fbe3f848a68f9b0afa494c838873726425d3674c8facade725a4c7b885f2de63a9c7508fad8dc21b3441e86fd0e4e3eb4ba656f3b1ee217c4b486e10d9a249c41e877b2b6e1bf49d096f3262660dcc9a95130262529c74c8945128e4144c7991caa6a704c489b86fd213242da996d32d12ca102482759c98812413aafcc5c127f54cb699695f91a2e3b94ce4896504c60ef41dd83af229625a485a94dd1aaa36cc4b29429193a17cc8b48cdb1ace25a4576927b12ba413cac698d307f20fb4cc7935317822c0c96d92a53042680c60093111796465470c96e7323a57bc649992520aa3624bf259c99dca52f2996c46d0be625947728969265a2dd434088f90ae26722996d32d328e25948328cef15da49ec7d8908f34063ee48b48bd7250e57e468b8cdb1dca25746d99899209e35545e08bcb17be5a64945936731a604c42f9896908e255f434d985526261b246c4914320da472ccfa90ad3382497c9908f3333c64cdc8c7536792be2c0ca41926b18026284b7395ef192641549b3929919f64a8468795cd1b12624a996cee52979672613198992352434cb14946526ea6722988cbd724d64dbc5ba55f99dca25a4afc88212622205c50086fd12ca09a44ae847512be40942db85cd08da6594bff95df265963ce1de914b0be625a4370893931e63eb4cea857d0eb24efc9cf8693206157e64ae84772bf211d4aa055f992ba57e41de8c9d22962594c82906519de36248ab8cdb1dca25a4576927b29da257c96d95812d6632246008e21211e4a4cd019055232a4a64b6489652de664a2a76c5f330a6663aafcc965320a41946778d8922ae257466d8ee515da49ecba68c892996327423a92db2d663004710908f1dfa4a4cd019055232a4a64b6499299b6664a45e095f8a64f4c9caa7904ab3bb55cccee5905a97a3b964b58ee5320a20f436681310dfa645cb1896550e664514394565b8ef6607a772c96504c66672bcdc5032f3540ce7d8936f16e9645e85692b6af3f20ec857583b9d3220f47ca4e439d4e390a995ce672655409610b9024b42704c4d09530984424c22ab1c403215a21142f9868304c641244b396d921a6614495ad46b345d4b66821936aa0df25ac098906eb06f259c43d932eaa8355044af588189e66202b02d7592a254db6172936d042e5812761c5f31d856776aef8f2a9d8718fc76199dcb103172c2f986830b82466aa10d89124115d2eba58ce2a9a32e3cb5953dba5ee4b9ca2b595d911e2244892514d92724d7acf6ce9533d938269e798ee9f5b452c1de8750b3b71e24be7586fb3024efab8cc945128e211427990bab117549c9c953739d1e3a4c9b9559bab224aea705d4292ff965962399964a40b4814b7356bdad7a25aabb0d2812ec2083410882772601653631f84b7262d4e1e10b9386a8fb5b9cc468ce4a5bf1294cee8ecf1ecd532e10b92589f9b3f3436098d8ac8f605cc6a4edbad92649476d8c88acaf259c3669656afc30ff418597e0a9476494a51595199224d9a7c8d7fd31213a8e7518f90ad7b0ef4b5e52ef92ca041c8f992ef1fed3e3e2019234a6cf40349b359f3909e67caaadd2a72ab548165e097f6aeaf259466d9756af6f4a0411797b6a4a7189c311921ca28b45144b55111a5fe496aa2bd45712d55296ac8883304e225b274dc72d0e6620bac81d4b526015b664b6840324693e467508fdca45b3f6cb7b5503aa0648b28bad1751b123e428f9c96503ba0fbc8f955db9fb638a4a6e59df893e3d9abdbc96503ba0fbc9154e6192d20d7c08884051eb541864af807301c2418272dce5b1cc25edaaddc6852b7544664b089271ece4464cef922eabaf08b4aeb91429d831a7ca72503bb1721a7c57692dd16ea3ec2922cb871602257457594af29b2491274fd8492af55d2668b95ccac6b58d4acc85592ecd528ec8594a32e915f1647f85d6aab7556cbe2598399f64a6c68792a12b9a660ab03c77b1fc15e5e3c19796a967217c9dc533987fa0fdc4bb4e77a03e40d2bdcc95f060e5ee2afbd2c92bee34447c99551a546660a981d101060e5952740d16519de33da88ed8d3209d5ec64b184ff2f614ece644912b31c25d24bab4e5d92d604cc9c4527392be024c9394f7787363ddaa97d10110ce217ca978e5ca273257489c91e7243200ec9d954b197322e6cc7194b129e141fed018bc3297149664b583bd28f565c66489970b3e71a0ccf9534d88ee4d32ce7d9cf12c15ede15489d5055d56163358669105550ae4b2839b1eee50aa8d9d1b32b0a5edaa29c59f28a5380e70192ff24b167b6cf6895ca1173b248454e6b992644aa721cea10e494ace4b092b30d06258a8f7c787246d57deafb960aad4b0994b5254738d3651caacfd26b2fee567cc0c51cf82fe473a8cacc01304d4916bfe8b9b1732257c580924523294f9e6bc88ef1af5684e1d09a12a92f58f4b839744a0235cd48d4923527d64042c16cfb1305a2dd2b55c1f7081e0c3cb55580980fa60227c3d12b31c2) (ReplayFast.packedGroup 6 0x257417280952f7e36ccb6c95f707d24a5ca719869298146ae8a691ab1f35661664e932d15da257493d92db2d66423cd019a193472649477891571c86336cc858fb925124a2caf7963d0dfa345c6d99985249a4dea721d32d12ba3bc44af8927107a1decc7b86cd2742390ca5e4ef1aea632749968b0315da257493d92db2d66423cd019a19347264947dc9289251657bc5ba916917ae257ca418d8912d64fac67791572c7a3bc404a958119123244652981731aa33ec94f92e125de4cb4ba9896b12be25747789581060e0254753930f0d9a170423998e9207a650c9ee4ea7924e25749f5896922de390a977c96519b652b48328f931eae2f04600926b2dce62349638fa325de11dc75391352bf14bbe6d996869de332749968aed12ba49ec96d96b3211e680cd0c9a39324a3ee4944928b2bde455cb1e8cef1b12345c7788d17193a4cb4576895d24f64b6cb59908f34066864d1c99251f724a2494595ef22ae58f437e896b0262362441e985b216a36ccb698d6725de32745818aed12ba49ec96d96b3211e680cd0c9a39324a3ee4944928b2bde455cb1e896b02622dd48b48bd712be520c6c48bc124d63004b738c932fca355476a9456a5df63ec6aa839b23966014199815d30f93bc64b28cdb20ca642c94c8cfb1a1e57347ab8ef11912324465298171c155edec4692c69de32594131896b02620e841778db31de2515c7bb97b725de576ab69c6cd124e25ac09892b7322e5b4c1cd856b2c51616e4b58131265a68e464e89691ad2451495b991719123244652985aaea71bf4ba99309249a4dea984cc9d265a2c0c576895d24f64b6cb59908f34066864d1c99252bd6455c4af97532612442466d990b1f724a2494595ef2c7a599c6448c91194a605c6718cfd253e02544b296b505ca4b4caa3896b02622dd48b48bd7290636244b48d69256e0e6c5e08d55180249acb73988d1b6657da884c85f0dfa25ac9f589270d9a20f43bd95b72742390c4b4924d221256fcaa294a70cb645347f8974d1e55442632f865d106d390e41e896b0d9a1bf409893eb228a41dcc8b82d71c86602cca29108a6135d4c64e932d15da257493d92db2d66423cd019a19347264947dc9289251657bc8ab963d0dfa345cc7b8db319b6642ccc2924d26f740accb2598592d604c4d1c8c9d1b124fac4b48d69228a4adc644839b1922355465298172eae35e46bd88f10b96171c2369984aea732749968b0315da257493d92db2d66423cd019a19347264947dc9289251657bcaf591572c7a25ac0988b7522d22f5c4af94831b1233bcba980952b0209c46448c91194a605cc6a8cfb253e4b849bd932d2bd625ac4af895d2ea6560418380952f7e11dc98486fd0d9a537c98785c12b7e11cc9ee537b92ca336c9bd906505ca5ad47c9942b1eae35545e09557180249acb73988d258e3e8c6d9974ea7bb551441e892704e21bf49f58f9d1e564ccc79984a32bbe52049738e3f264a4f72a6fc83d12d625743668271026225a483b8403322e0b5c10f94df30164794a278f28aea733bc64e932d15da257493d92db2d66423cd019a19347264947dc9289251657bcaf591572c7a25ac0988d891a2e5d4c239895d265a57ac33e91590b824c9c4a386fd2b7e20f4b69930f0d0a686c795873b10b21d049998e3b2096098c9118eb931a639a2ba9c96519b64194c85929919f6343cae68f572ea636cc7059893302e47cca50575392d604c4d1c8c9d1b1245146448c91194a605c70553278dfa56fc41e930f2a8a1b344b58477264e5d4c7aa8e9b1d3260ecc2496b70e4e4bd47158e3f1fb65bdab69c6cd12d604c48a292b7322e60ec394873334354c9e37e896b02624c3c7aa98110e7621643a0886510f64c9cc1b92152445456668b8cef193a4cb4576895d24f64b6cb59908f34066864d1c99251f724a2494595ef22ae58f44b581311b1225a46b49145256e645c644839b19223554652981731aa33ec94f92e125425734705985b92d60e6c6aa8d1719de455c37e895f1b12257423b883d0d9a4e3cc0587290eba616cbe19158adc3259466d90652dc15fbe64497eeaa9f210caa74e0b9b6625949bd95a72be2382cb4351f392ca098c1778039074e47cca1296d29e1712e424e8f0a9c174d5cba758cd9b66336c4b28cef20ca4d5c9638d551f466332b15d08f286268628ffd4a90b8e3f02788cd791af65694a5488ef28b151b682a995125364a84a365689924e1a6c6bc8d7b2b4a52a4477916f27463f04a2c86612d113fbe1318ff72a753f0631f8fc0af9757346d997ca9d4f257c7128f5d01c23f4c087940eac7758ec97f56bd92d60824b5e56eb9f6a541c5ba52f3852268a29e5d3cb25e551cea39895eade7387cc265a35a0ca36246d99a349dcb0ed40988168b4270ed4d09532d92d611b49968ee512d24c3c4ae96f32dd64ccccb256eba61e11dcb7582631d4e10247774ea79d4e1bf4987883d0d9a249cb8b847123f61e4c3c28fef1f3a5b144a289471e2215acc1b91cd245e47fc9894ea7b0964404b2a878532c944de09886cd124e42649ec8131107a1b3492391370dfa4264c3356f388da3b944b4932d261e5bcc9999964ade73b9499696f31d4e32744b48db322ae2bb493d8fb917ae45a494390b51ace098ca6e8d552c562dd4a148fb1211e680c750895f2822382c8ca8c012516))) (q (ReplayFast.packedGroup 6 0x609cb64963d0e123de44b38927107a17cc8b48d551b12520c4b48db319de419494c8bc117966474648983525c24a8cc498f931f2e6234b73931115da1a0cc4092b328d6689491685c3325967ee66c990b19f64a74cfd85f32e822084b5759fb95da3ed4c8e8c91306a338cafb988d2dce2f04988548192d6257c7a79581107a0254183827102625204c068967261e1bf449386cd0be64f64cfd986710425422812c96519b640948329481193a455ca628f74b0a3199cccc4f7992be0c1c04a896d04e204c41cd8f4928ae3bf4b9c83af0776538cada8f7900f261f408392e6ab2b5f1c7b35329920e35a2b74c967124e5ba49899328aac7362470557e792d2259c85a8d551912359c6778c9d22ae68d27a7cf4f2fce259c4b4896d12d604c4a49895d0dfa59fc9a498450b4e558cd1557e792d604c47a7921512d13d3e4b6936f1e9e259c81e97e7120e257427986830be661148c985a90b8216d4bff959512ce16d4bff85c1120e25742798683108a1bf47549851245956564ae84a5093e3cacb7686dd0e8e1d34406880126ee56527a7c96b073604c4bf3890712ba13cc34185f3308a464c2e085b5128e251437e91cb02ba3d3c4b58131073625748e5816702ca1bf434c85f3120e098c1f7924f25764044c6990950c7e18f482b9829331e55ec3a691010dae46b490093ac9e9f259442084ab1e9e3aa422e9503275a5f4cb6e5761a5ee5d827baccef2e064a24c13928b25264154b64990b19f64a74c838f75302e345c6529183323d5c665e09420a40b3e8c963920531195f9e4ae97e712d604c49c489672e3213ccc4083bd308a1a642e185b52ffe51bc4b6895d0d0625ac0989389306e098c853934b3205429e4b581312712259c2da97ff0d322574cf58845077a13cc761915d0e124264d17546f92be51bc836870910ce3fc485396caafcf257427985f32d5d60de4b3895d12ca5d0425598372fcd612eac89740b07b3e5cc1e54d390b620ec41759ed92ba139c74999eca5c333bc970537f865648d2becc409031e0674bec52e1a5c25c1c67d58d599de4a7494c8cfb20ca3364ca84ebb9f523aeab83d28f2e0e635274bce9726fe534c49798549e4f38547098e0d12ba025479353afa2ae5ebaaf6d0df27aa57b2c9ed5a527ce25e2cc1d5ef25b64154cc159dba0465a2aaadcd5512ce5f0caad55219eaa1414d0d56d3af1268aacd5d9ab311948b67f896dd1e5d5e1e6b38cef19c64b8467b95cd2aae5a1c9da95a71af235ec68588e506fa54a2c83ccef19c64b84c83559396322c5cc32855b209962be6bd98af20c61d6c9f9975d10ba22ac4579592abdb646caf6555ba09a556a96dcc9d324a4b6abded7bd2f0d60e67f9874d220260e2bfed2f71f915bce5ef8fb52de65ff2a7ccc93194a53e2bb6d1572ed9653e33e994ead37097c183969aad674994c4654c397da530c5f5537f9d1a3a3c8614e979d2a3a5c86151f9a3f24dfc0539358a5b7455cc85532d807666baa5ed9d312d94736ce9896ca89b25ac1da8efca1f7481464958959aaa33bc8329894b08768e47bb98331922610a743da1b2caa4c3c74390fb0656595a8fdc927343647ec41e8e6d0d9a4d842b58947289a4732aa0c9272afa1a6c9f59457120e1c2477e999132de634ca3293690d026012ce9c47533a55a2692799bd31a6663a9f4cd1723f64fa44a289472d11674e4ae99d32eea5504a5e9541193a4cb4576895d24f64b6cb59908f33a62f04a5c9a1912be063c0c6922d1912455cb698cdb18024a0ca6a896b026206d46c493eb08ee0464b3f97471dca17342e585c108da0e6c68b816f02924fec6aa95212f8668e46488ca5302e36cca368d6933b640f4c9e9545275d55069968aed12ba49ec96d96b3211e674c5e094b93432257c0c7818d245a5b4c66d896518024a0c4de847719de5504c25826320ca345c180831133ea098c0da896b023259fca428ee5073e0e5ca07931527ed67d66c48db3249e67d29fbc06d27ed5b4eb698969261e2574ce984772a82612c88096550f0a6592916d22d12d55b4e4b58131193a4cb4576895d24f64b6cb59908f33a62f04a5c9a1918024a0c4af81b5031a063c23b9145023241dcb3f974719123b9437e8edb22ae20f4c7b94d5029258f4b69985ab3a7674ccc289691272171c2e698870fa64872cc2d98519124cb4576895d24f64b6cb59908f340668648958cdb1de225ac098895f214665447dc92892516535482a896533a64e246aa8d8919de098c832929919f640946878d172b9a4a8c6d99892a2573bc44b599d312d2532c81e874508e6686ace9cef112d604c49c48d5512ba257c576927b16064b6cb59908f34063ee4944932d34324a2ccc28c8929aa45a4a418d8927d6674cc8b8d17214632445e0900d292e300498896e731fa44acc6a924d12ca336c6718cfd31ba4a7cae692a31c1636cc6aa85cb0b8e1704c7793fb0c7e1814304846d29523c34bab988f1ad1493637e883d0d9a1ce43945985b3d63bc69b78ef10dfa6614926937ab30b25744b59985193a4cb45818aed24f64b6cb59908f34066864d1c99252ea6455c7218cdb321625947dc9289251657bcb1e813116ea45a45eb895f290636244b4914520ee4adc64482d907360e7c1cb8c91178235546528c0124d6605cb738ce3311a33f494f895f12d20ed4bf08d6904d2) (q (ReplayFast.packedGroup 6 0x2dd47d8903d30822bb27aad1611ef24a044b4987912ce4c3c41e886709fe1bf441b87851eaa460ca52896d08121b34493896b02625cd491b930d301a52ec82893d92c52654ccb7856b1e625cf474c84a925fe407cca09207233e0a44bca516192d625b4c3c8409250225a489bc3bd12ce25b4a3d9751209e44dac3cd28112ce1b344938f7912d225ac098957d0d365254c3c8f79292a4a044b386cd124e25a44b58131077a458438487010e064714ca9516192d60ef47bc94950d3625a4abe9281026241b48b08947128a3e548525161a92a13fc8b0878321d561e637e931d30f225147ca99bd2b8161e698e86fd10ce1a6c2f9957d12ce553cc3c91cd1fe64ceca7f55c1a63a1bf4433869b0be6259c366892730e64fccae08ea126753e562f9883d12ce1b3449390ad1f2a39b49ec938f28e23cbc990876d0ed63a749fd867d12f224bc9ae5281a50225ac0988f7912d225b44b28263257617cc1cd93892d114a064b592810be625ac0988f4f1eee0e6c4b68f791ace25a45ba8fb31f7236cc6008cef191261ec68b84ff292a20f46c4998f12d604c49c4598f993a455cb8b90272b221e0c4a291cb337a0ebc1dd998f25765cd49238bc119b20facd1c92a530664a247d7929320aa4a64c218cfb25b658ac8198f2315d9663e37e931d19121a6c2f9916916ea3ecc7dc8db312da2f5cabe980530e6663cc57928731a644147d7936932ea2f046ab8aed254a3ec4be8587b92d625b4098987b2dea4d94a2b587b96ea3eccc3d8b011f4e423c7bc89692afa25ac4b6938722ae241c64e8f4f1e9209c464485f322d204c47bb839b1ace3ee46d98c012d1261cc433998f19b23a3cc298d8922ee4c34acc9541075e0eec5e08d5730662f2c7ba587b92d625b49c38969120e09c47bc83070d3617ccc398867331e4114c6990570a5261ec15359a192ca098c4af813107363ddc1f79543334239e40eb9021284a05bc76b80ad23f13de67bc8d1716ea3ecc5818fa7211e359c4b48fb91b6625b47a78c0119de45a4a9b896519b64194a1c89671aaa42d46c497e71b122dd47d98b031f4e423c6d999eb2eea322470c9a03304e535482a989532a264745e08bcaafcf5f9cc548bc1179652e4c139983323a68e4ce4543992da54dc4b2826320ca336c7bc8d1716ea2c0c7d3895f1f6625ac0988f4f180233bc7bb98992872493c95d9a392c560ffc70c95ef23e6415464492991922654467d8d0f2b9a3d5c6c49389306a382aa9bc9692a6e62444b592812ec16246c748966aec354dc4b4976131d2259abb0cf4f1ef254dc50084f315da38846008b751f662c0c7d3908f12be520c7da9703304e3224a6a941122d2345c4b494292ec232748ab96c92c7a3624c749890ad7b25b4131924eaec325ac098839b214954de6008b751f662c0c7d3908f1e9e25ac4af95371ef22f04a5c982717963624bb0896712d25af464e8927216a355401c98a922d2345ca418d671b66455c9499551074204c4ca4815d2285554657695af2aa21bf44b5813112be0e844b380390be606d403e914302ba652c0b39515328a3a7aaa8d6a926226494b738c932aa15d86a9b896b250325b4098928122865d8485e55379ef2345c5ba8fb31f722c0c7d3908f25123d3c4af94831ace25a4a148db31802322441e8faf2a6e32748ab92933452259c6aa90b51b125c644b4903d120e4c3c37e9881326668949a49841245a3e74aef571995da50447da9703304e5c64c7d5a29aa6e32746008b751f663ee45818fa7211e4a246448faf22ae4a4c8b48f791a2e25a44b58131285225b47a7839b337a36248e5815d30fa53f45e08bcb2972609cb64963d34521bf42f989690d066204c229349247a169c31f863d1f3a48b496c9620b4535044c48903d06620cccd1498051e625ff4b9a5891993a3224b64915712d236cc4b68cef1aae2f04c4896a919226354c1a92a1251e4b8467d95cd2f0e5a1c66c95a704c63e5c95d988d17ae4afaa9bcb7516063e9c7a78c012eea54dc812894526d664745e08bcaa04b54dc6aa8c0116ea3ecc7dc8b031f4e423c9448c891f5e3d3cbba9a03304e53544af85f31ef2345ca418db3204a6474648900d292e63549508d893126573497098fd2d5e2bb4cd8536b9b12259c3668d5518022dd47d98fb916063e9c847928919123ebc7a797753406609ca6a895f107a17cc8b48f791a2e520c4b48db319224034a4b98d52542624cae692e131fa5b9c81e8bc126222bb434184ab3266673cc228f670b52190431d86fd26d6686c9ef9450aa6f25ac0989388aaa3455cc1a8cef2c7a4a3c9708cfb2b9a4a74aa859b1980245a4b738bc1262147ce4b283ef04c647cc17781dd035666c4a9b825b319540967d38fb52d5e2bb27bcc96912d63d3c7bc8967216a35546c4895f12da56046448307012a09c45ba8fb316063e9c8478d671f7236cc6009169204a25ac7a78f7912ce249c4b686cd0be625a4a408709042e460ccfd84f30a06141440c930f297a4c847958ff32b824cbcadf85831fe23c4cc2859fb92d63d3c7bc896712be25b4ac0916912d242d46aa8d8918022dd47d98fb916063e9c847928919123ebca418d671b6633bc10b9183193a680c8ab9293304e5b24b1e99fb12d6257c4b68f4f2b02085c8ab8c0116ea3ecc7dc8b031f4e423c9448c891f5e327494991833406) (ReplayFast.packedGroup 6 0x35e46bd837112d65da4131869b0be6100c1da97e12d6255bcb4d92971e7254148ff906922d951a6580946915da3ea29b9c967322e3ba4abe8ed331f64dcc83d555bb196556a8b0d5eb27ad5eb69408d552f5a25948328cef26a6455c6448c9d18022dd47d98b031f4e423cd0198272d92336cc858cfb1a1e45846489835295a3e4c7dc8bd722d24a1c7d792932c7a4a64951926f25023554bd6896520ca33bc9a99157191232746008b751f662c0c7d3908f3406609cb648cdb321633ec6879161192260d4a568f932aae3ee45eb9169250e3ebc949963d25324a8c4af8967285236cc7a78095060e5efc9da896b12be3d3cbd6896512da098c7bc92811aaa4194677935322ae322464e8c0116ea3ecc5818fa7211e680cc1396c919b6642c67d8d0f22c23244c1a94ad1f26555c7dc8bd722d24a1c7d792932c7a4a649518bc12db2434ca41813112ce645ca148db31da64dcc34c8d89319a5d3c5009205324e1bf441088172f9e55ecaef9346b24f6114a0853b59ad236249da974f252e4814ce79410a4df345c6c48e0aaf5b4d4c8ab8c0119122dd47d98fb917ae45a49438faf193a4a4c5818fa7211e680cc1396c92c7a33bc94089671ef225b44b581311dd2645c4af883d271e3d3c36687290eba632c82692991aaa36ccaa797ad1ad23624937827104c6345c66c92a1324e556a937c96b02623de44b692b7072e41dc6c493532502259cc8b8ee912be20f49c786cd0e52553cbd68d691e9e1d74c65904d2f86602c4938b751f662c0c7d3908f1aaa455c64e85f322d2322420183b51f7236cc60096d924de2f0468b8bcb2fc2025416b8f75328a33647f899cf32215eb64b386cd0be63b4cb7491b9115a22cc46997ad33314a067bc896b026248529a9d35312ca25ac7a78f79250246f44b6840304c6257c34d84ff12ce07dcc7d958720ae0a9c1209074b19b45a45eb8c01304a2bb493596e72f5e3624c66535392d63d3c7bc9281237a257c34d896d0262259cc8b86fd0be6100c41e9353124e1b349c794952656257c34d896d09fe07dc20182632db20a34a439489234e468428891cca65761b4a4791490b0e4d847e098671cce53dc99591af2f2a40743068e9d27f561b64b3957d1da65ba28dec96d0262645c20180492c2e0c3c8de986330da0c3c024896703ee100c1da883d0d9a5fecb5081152a4a0d5c769931cb0db2594c5d82632ed23894b5896d92aaa61b41f482b505123d3408a8e3f218a503a98ec8d923714a064b58f7902624852c54c70f0e2646e2b91c75d0eb6632cb9159a192be06d4cd05161b23a2f045e55879ab4a4f9c84f50c5b0fa06cc8624f7992da3de42048b751f6625acc3c916112ca3d3c5e092a5315225a4940896720ca336c85a8d551ace36cc6008cef263a447468b8d8925da2c047d394b9304e660cd1c904ea5db25b413192ed2dee0834980511dacce458298ed9eb22c13de64b689691ef24a04c3c916133d630045ba8fb312ca3d3c5e092a53406609c2f998a920ca336c4b390b51aaa359c6d98cef263a345c6c49983323a68e45e58fb10b0a2bb4c8999bb223a526a98ec96b041e5bda8b0c96b02624a044b398fb30f23de47a79161263a259466d8c8912da10241318d6712d2219c37e8ff3346a25944b3908d23064cf2d1acd170eb61d54ab286fd10ce2dd47d98bc1254a455c64e8967216a35547dc8c0119de17cc8819a351f6260fc57690510d06677a98ed1611ef21a6c2f989692afa4a044b398fb10ce1bf498e8ff30eb61d5c3aa8ff130aa5ffc497954f32354cf64b484ff0dfa219c7f987572a9e4cf43aa87590d364c7488194eb2682465cac397ff0c563bdca02928529760af4bde554f928a553a8b0d87919b630046448b751f663ee44b5896512da45845e092a525123ebc7a7955316023e9ca5c982729aa415420492811b664f1c68b8d89312a6544d1c904eaed30e7cbb455538812098caa9934b25f6622a9e3c96d06064f1c96097d91f9d458692c987912ca25ac600928119b632246c494cb1a2e2dd47d98fb922d22f5c9438faf1b6645844b58c011e9e4a04c3c896519b632244b682630be63de434d89692afa3624a658d17048208fc11b86fd12ce04c45ba98cb2e5e3ec42c28aed2db62114d128ff71e7a4264a28516196023e9c8479a03304e535482a989532a264745e08bcaae5f2dd47d98fb922d22f5c9438faf1b66423cd01982729aa4154c4a9951323a2f045e5588b877a04c4c4581132e5d61e694089671ef225a44b58f4f30f20e848b098fb1eaa259c987886709fe00e449386cd107a1bf4b2a90271fe61e144a389450e321d6c38d87552cae438c9ec8f2f1ed212a433591189eab25acc3c820f2ded4586cf59878b1f76204a5e526fa2ae32746448b751f663ee48b48bd7250e3ebc9498db312da48dc5e09a39254a49bcc7d5879a50225a47bc8f4f30f245847aa930d1b1220f48b086fd1ef213fc43394a52502259c4b4930f12da61e420490b51aaa359c60091831a2e5c5c3c2905132a54c364a28947107a1bf427f8867294a25b420489670d9a249c4b5813128f617cc986980d29760eec1cf8e6d27b2602cb14996f21c653f479d84a91ece57ac341865b02ae52f49a096112f79654e8ab8c9d19122dd47d98fb9211e4a247d792931b6625b491b8bc1347252e4c1398faa0a3)))) (q (q (ReplayFast.packedGroup 6 0x3d0cab781b302da470477286431dc1632e644916917ae2c0ccac8fb9250e30047d7936f16ea3e9c8479a03304e53547bc896d12be25a47b2804929061a642f994292a9e63dc11b824112ca336cc6590551c6a16a42df85a731de688cab98aed282259047da883b323a4f3c87d95a5201a4eca71acc8922d22f5c58199591f724a1c6008faf26de2dd47d3908f3406609ca6a905512be520c34c85f31ef225a4a14954f32fa466cc22867d15da50447da991d21f640349d98f4303665e946bc95471e8655bc71a973aa76735a4a1493b2a92725a41da8f7910be63dc37e8965292613fca7d895f12da3d3c08c8405228e3fec0da95271cbe407c81a875d2e46632c83086fd1ef2217c4b483b51ff6407c81a8119080a397c4af81b5228e04c4aa785c90b7224348718fab1fe23ceca078f2d0086392caff90b91e5141863a3847720c13d3e7bc98f719b632748ab9493140213fc2798aed1c424a4c82a8b0332b250a44af9483223e60848478d891802259468b8bd7340645a42f996eb2a0e609c6d9991d16ea4b6c7a790fb306a338c67e98dd253e52acb05963512d204c48a25635b11a5b9c5e097f6a9273de4a4986fd2f3658d4c5154939ef263dc4b286fd10be455c64e8969076a35a4098954f1a2e251cacd896d1b66362490a949320ee3554644925d0d3e675cce58ffb17824fac60095e7203e2dd4d1c9035202a3ecc64885c334164a94c1a919b250658ac76d97070cfa4a4cb1e975727ce408a92ec96912da04c483b8f7931ee25941da895f24ba0464ce58405036a063472f8f892abe4bfc0219060a4bb1bf47bc959b24ba251caa792bd0be61a64a36878b2bbe59048f6883b0b923822a36cf7912d204c4a498c89242a35546c48db32b36251c37e8d692c6a51b2cebc69f0dfa3de492e885f257a17ccceb949d12623dfca2c9002a93b52749cf85c923d94186830940ea8db17cc4af948316061bf47bc925d31ee336c42f954f1a2e64b4a36867d1af235ec9f3972312f240d49fa883b0b925904cf2c7c10f86685aa36d16932b23ee45eb928722ae3274600936f325a61147d78b750cfa2bb49498fa71f6a502484797032cde6474a365139abd644e27b2c3fd03723d92c09c9691ce21f1cc09513792d644dccf25549908a68bab1dcc013239596e41e965aab37566c4b64f43ab4a4f9c7a1956aa76736cc68b8bc12fee5b9c9d98cdb0ef6592a83dc85f0dfa41eaa36cc91306a51b2a5ac96d12d2672ca5a963aa16f24c49cf564390c643dac3fc56b245d58d69a385c10b86406aacdd88133a543de4af84ff21ed676627998f733b2566c4b2566f97ae45a4b375007a00e154cb1a558fa2ae3274b64963d1ad2259c81c8d571b663244c1a97072eae4594a36935719b142b685691caaeeb5dd4ac752b5b39e4ad29e5c395075e472acc8c69b3321511e098811925fe511cb9493cb30fd5d1ec4094bcaee31b5c3aa8f7ca2a34d1c8a859a1908e0b9481352f792be4bdca9399a09e2356949f38f7f1e2164366448c9d22ae6432bbbc69b09ce64ccbbb9770aeeb09c43c397169ef34dbc7bc57ad992260d27bcc96b1ef25eb41da896b0262450a7a7d41109e65ababd6c96b12da3de45ba8fb31f7230046778c892f5a3d3cbba89671aaa5d1c68b86fd2a9e590c7a7974709fe25ac4b68f790dfa04c4bd6977512ce645c2018e6d216e20f475692b72a9225ac4b68f792f5a5dd4201913721ad55264339383294a5cd49f5954910ce3b4c74397131d0622c4454973caa9342e4aa492ff1e6247eab21c96519b64194c5d826327d668e40c6818f32562f0464892a525123ebcb21896b026257f2b21cc9d306a455c433929320aa4a649508d891c16573497096c9304e52e4d058fb1207611d4ac4901515da251cb2186831e46127cb99574792da3de44b581312f5a09c4960993b2e8d5dd64b5813124293d3ebd68c8912d625b47bc8b751f663ee47a78c0119de257c58197751f4e3274847915725123ebc94993531aaa52b468b986d12d63d3c7bc97ad12be52b468b896d02624d4c4b399171aaa5dd45ba8b031f4e67fc2018c01107a39b49c7875d0eb21d54ab298cb2f8641346c4907717822f2cca98d690be6259c36689272a9e645c76998fb2dd246e48b788b11152234c33e909f2029654e8ab8b751f66423c64e8c891f7236cc4b699532b2e3dd2c36c96519b64194c5d905534722f0494c8c9129724a84c1a98272d924b84ae68d891c1552b64b6840321da56cc766535382624852940d9332ee15eb6bd6869b12da3de44b581312502259c6aa8c0119122dd47d98fb917ae45a49438faf26a632748ab9293285236cc7a78cef09fe219ca5693532f5a219c27f896d1ef225ac098928112ce645c6aa8c0119122dd47d98fb917ae45a49438faf193a455c9498ee90be636cc7a78cef0d9a20f4736905f1b1241dca52875d30da66746b49a39178232449529835194a680cc1396c92c7a4b84b8398d5254633ecaad883d0d9a417cc058e6d124e17cc4b582d904420b7c16b93251e76673c8b795eb29bd4c96a28932522c25192aadcd172ab64fa2a56c96519b64194c5d826320aa4a64d1c96d91922434c5e09835254a52b4d0198272d9265449708cfb25463e4caab8d891c165d3c90293731ad2641c6bc8d7b285a23c41b8984d28d2345c04a830705ca) (q (ReplayFast.packedGroup 6 0x653e2f9994ea42b04c490a503ba076258ad16da2d12d93e3e7c7896c9d833b044af4e219c42258a9fdd3fb12c54916922895eb2431034c9051cf8746473aad7cfb12b5d678610399e0a947528c96d4fb19f623ed28d5c939235556d64af83072b695cae435972b0be624e4cc85493a92625aa88fd11f3041532e82a929aaf5b3224bd65493a926532c7bc90f712be4e94b09949312d2460c83a5881a6ca683a87bc96d1ef243dcc40966702621b84a5d86fd10be49643a350f7acce41d44b45667a9263de410b966731021b8442f8907202945fe058917eaccf524c10b821f2c264d94384966721ee1b34ad98131124e02547bc8969076a046420295a3227e3fec8a38e5f203e39b494098c9297a62947bc90f72926599c7f69612b14b62949b098671fe2200c3a758a5b14a511ab33d66729253fb64938969076a451c202811911f21b3438493650442087c7f6913f1fd209a47f198c91c06399ca19925e9fd33fa44b450f7ac26524c84689649cdb524c8469613a926584c10b83bd026241b2b09cf792c2625b42f98e6d12be43dcc408edd25c543de7bc90f72c2625b4736895f10d61a6c26289270be6524c4b483b502621b34d0990ad1dd25ddca5e919d27864e8c098895f0d3617cc7bc856f1dc648548d753a3a0064e8c2a08fc131a624dc49885872a96407c3a78f192046441cadd4e6dac2643dc7bc8e6d31021b34ca289270ef620f49d089392b6e529c83d85052ffe4c8476f594582621b84774890710be1d1a736cf792c2639b4ca287df095220f4bca594592d2524c7bc85f32c26249c3668e6d2d8e04c4ad194bd328a1a149d487570cfa0ed47f8856f25d23bf48d752e99dc61a74d0053a9abd604c44b49a131dd202549d4872900764ba48bd91e3256e039409889691dd20ed4bf08397073e55bc99c880331c96516b0989270be66514b0989270be65192ca2d16f2926584c4b486cd342604c477495a31fe220f43944e6d8dfa584c4b48f7929261b34d0981312b460b9449385f30ef620f473693a1301665147f85613a9263de44b296132e3a257cba39642ae3b085cb8e896cac273de4b09885f12da620483c8f78ac2725b4b09895f12d2524c4b2813134263ba4ad184ff292609a47bc895f10d61a6c2f999a328e65e74a5e853b0a221a0c72293baac27336cb09949312da300434c90f7304a2bb493d9033211e680cc13990d22ae327470c929320aa25947939769191225a41da97e1012a520c6b482e50be645a46c4944d2cfe35549a784ff16065bac6d9991d1782324498898352dce338cc468cfd253e57dc75d954716ea052cb5a534f92d225b434c90f7304a2bb4819896518025da4b0983b50be64d3c5ba8969292651346aa8d8919b62bb493d908f3406609cc869157193a386494990552a9e32247bc896d2fc202544b282e51b662f045e5963b192260d46718cfd253e3aec58199d7126e3d2ab09d4932b0225b2971c95f33464b8cb09514d92724534b5653c39d624f0a9d1c95f098a21ac9d1908520064f0e9e193a8a5034a04bc08511241943dea4990f733a2085c1de813120d967467bc896d3102546a87bd49312d243dc09899d0a1ef3de44b689692926209c40488170be6599c09895a321ee524c4b483b51ef225b4a3d82dd0262568cb338827128a20844048947105217ccb8a949305ae3de409895a30be6249c3668e6d2742602cca28ff0ae2b5c54262869b33ae5f1c95a91050c655c568ab8c9d12da25a4a49966719120ed4a3d8c0122d22f5c58199591f724a1c7d792932fc259fc1cf82df05ae0b74a268d550262568c6c48db3104e20242f9896519b641545e092a53406609cc86936f16ea3e9c5e5963b192260d46718cfd253e3aec34197c7256a3d9c86990010a2a5c5491550f7a1ee662cce9850f0d065652cebd4bd33ad3aeecac8bc1254a680cc13990d19fa520c6b489690be645a45eb949315da3c9c75d96e7311a57dc6bc92972a8e55bc31f9505315a4782722ce4528016206c4099d2a927524c4b54e098be63822a49cf79292625b4b6f959b0262546c9c492592ea2102489b56df9ef2524cc3b903d2a8a04c495e902b310e17cc34c8939268e3cac25e911b2c365b7c79786c9233618243029099271258a2a49d493226625a41da81311ef225b4cf5921520ee645ca5a870912ca451c49386cd0ef620f49b09866a2673de42f9913309fe3ef47bc913312d21a642f994930262553c4a399170dfa644c2d485bf0b4e170c2da957331de54d4c0f982931a620ec9e78f4503ee47dac89d13312d225b4a49959b026241dc2f9991332fa3de42f98215098a13fc43186991ce63db4c09906724325494aaf5219b1ee259490c806b2a4a463a7decfbd0f121e2c8a851338d3217cc7bc954f2266280428195070b7e17042d385c3268e63bc84b91b53052217c36d8752acdf23d4c335507a26628047bc98cb1606656489984f315da40cc847895f290617cc500950716ea3ed4b81966f180264747bc896d292667ac64498f719b665f44b28e212bde324480694972c7e1a64b68954f1a2e36cccf58c891b1201244b4916917ae04c4a148f65242a5da46aa8f431f0e5b9c5e097f6b19724348da5133a266524c4b48131128e4adc6c499eb242a41dc1cf8d55319544ce2f986991ef2542489985a72ae6217c8c44f439af2) (ReplayFast.packedGroup 6 0x2574341937727d613cc8c988212c9e25a44b3903d061e3004c2285a931c23daca778199013e011480f960528396386644937712ce257427989612c9e25a481e901334723244c7091692dce2e1c5758b751ffa2f5cb3385a931e25afc34c895d12c21a0c2798967207a40a49bb93eb2eb24c8498d566796062f049355245a6ee25b49f5896112c63de44ae868312be139c8409a391912336c6008aeb24f660b484792452e06609cca889651f723ebca6a90552cce3eecc7893891aaa523c9518c91108a62e48328d89271a593ca6d97511782345c5eb94af2b9a45a47c68e0aa71b257c4ae84e712c24e34cf6896729523224575927b1ef260b48478fb91f5e4914b81982729aa41546aa995119de25a46b397cb1a2e20844b085a70b522574bac93470dba544a98dc96726364c4c84c97f52c453906720918ea91f33bc83293cc9c833904a47552b8d32257cadc952aa24f449c77e56e199de5b829dbc3b3276d416e2d88f44a6ef4ddc4b6508b9606257cbd5908aa1b7455cc8558719f622f7ac4cc56f28ba43f2c25c40f231e045ca47537792c2258c9bb984b12ba5634c4c90d312ca17cccba584b92c24ddc4b3896312ba612c4b4987121b617cca3550db84c6434c86d905b31a617cc34c9394a6ef258c9bb89612c6e3c129edd3db12d564664ae88450d062594255991923161dec754938b1f9a63641cd8ecf20865932b1bca0112ba1a0cac690d32c6e2804ad756378dfa58dcb18880d0be625a4af9957aac6f62644b299192b1a434c4ae9637337e5cc2b69d6d312c940a64ae884508ae40a48644f0592c2258c4b3895d26ee612c4b49871108a1a0c50086fd2192098cac690d31e095a2e4838ff12af648b4797968b0e76487ac38c95d12ca6464c5955afa0ba64b2af9c95d1d1a3a54af950bba1762572bd0c827102e55ea814d029212d461648e991ab0976674c5d984aafe32f04bf85421a8424614bd08b752b5d486e4838d7b2b32228c78a507192d241c490d98711e720aecbe456ff897a18fcac150cf92ba1d547f890cf2dfd673649c85850d3267327e6c9650bf63f34b6256139aaa584c4b359e9978252e2782c969120e17cca3599cf1e5e5dc478299e8a86b33bc8329434a19343244ae537792c260944ae52f1850a4bc2864c45721924ddc8c8582592c61a64c125623ac4641b2814c95d093e40a292cd5b11aa958be964962ea9774194c735667a0ca4a6aa45d48b12c95c064829700ac274f347b99612a22b23d488a5075a61e64e29fcc5dd0ada167c9fc5613a5464f2ac7cc30131f1568679595a10afe63ba97bccf722ae5faa938d27124da33648328fa2a3575734cc85993a54a3ee2a5bd4b705654f6e9a19388a95f2baca57895ca22f2e1c5758b751ffa49aa7c0d0b12bda3e02784d4271e114f2e4b48d6727955c2e4af970b2b7266ea935d7f7292249aaa57c95f160252bcbbd59c7af1e25aaac9ccef170e338c67b95932b525116af68b9aaa5754acc9c4ec19e2264f442e8ec0a9f353e46714f09aefa53c2ac9cb0312be2bac4ae93e12b524b1cc46959324c9422ec329264a4d72bac4ae926b2fed3b264ae86890b3e116c47c8ec921163c24a2299c6a4d74fbc935959f1d2a445ac10cd5d30413ac67588fdcaedb3274bb6571bae36257ab88d557255642d46b457d791165f5aad8d0392b614226844986ab05b49ecc164f299e525a94b885215b24a4852b95cd031a0a509c16994f122d24afac98c86709d264c2a1fd29b2b524a846ad92ab1ada360ca1f57e38d4e5f8aad7d5af2d51563e64e96c922ae58f44b489672072355c6b4958f2af150ee3bd98d89eff3dfc797544da25e3bf693c95b4ac33338c9e692a12c314ef6be993bca7975bbc85a93caaaf3649464898d5194a4a84c0b92a725c255e2837d88d25915866ae68cf72c3148568ab963cac3356a4cc853cba54e4f2acc8cd5733214c8e66d89652b524f846818d05284e4b1c16993233119524ea49896712d60e6c09896191ef2485437e965b20de3bf4a26943b2392452c4b4822134125caab0cc96d1ef24854a4989672c324f6cc7b561992d6524c4b38f792c321b8442f895f242a1dec2f98939332604c437e98f7012a41bc4838efd28ae1d4470882d923563fc2b0cc969292651344b3553192be0254a985215a42a524c4b3896b02624e2290ac6fd242a3de4b0c936f2926259c4b286fd12d625b497b92151ef21b8442f90351ef217cc90a86992299384e7098e151e4e55da90ac96912d6524c90a8966aab3345caac506b9aae4a7496392a127c26642a14d4293439516e93b902ea87f4abca1f55b5a4ee3eda88fd429223d66466ad9990af974a649e692a12f954f2e9578d81287f50fc7db53db92d6257c04a813127b63d2477e93cb00ee09f40c795b50776516ca715579a55e5734abc8fb6a87f449c93b5579aaf249dacc8cd5712ce6644a1f912724ee3edc83590f7a556555c81c8d66a553356ccc85053993a455c9495271a4e234348294fa39a163e8a967d2cf1afd57c6af892a8b04357c46b95557aaae4aa2cc8d5571ae54a2667e8d10a53b33ec94e528799f6344293fd27f250d3ee67dc92889f6b49fc94452af9b664aba93ccdb324f149de6d99276a34b40048d25783af0625aac1cd3f530715ef6a9d97bca3d738048f5531f9d124c7acb5c7d932d5))) (q (ReplayFast.packedGroup 6 0x5f3cc20849f0c7a3d9aab1cd172ac553a64b38d5729d2259c9f582712cee26f4b5e567792ca65d48699734a9d3345ca7484f32e5a25146c496bd12ca3364cba9677321a65dc5ba9a39253a5dac64897ad25424b84ac95707924e65d2893c2712d92324497098d5285a26f49f58d692092355495192a7285a3624893992b1b0265d4b778cdb19c650d2a29d24522ae3224575927b12c2258c7bc982d211e3ee44b69377287e50c4946962b29aa3274b64963d27de3cf45c38cef27d625745eb94530d322dd4d1c939519225eb4c6a970725c264cc4b38d57254658e44b28cd919c633dc8828907236e25844ae937712c625b4a1f93eb0d324e54c9989671d1e58e44b284ab109e634c34184f3231667c48c9882130ad46de68b86fd2b9a25ac6c491b731fa6644ac595a912be2c0cbbf9865180249a2882c96509564fac34c93950d06441468b99eca20b09c48828ee6ac73634cb5e5933b266259413193eb0d324e54882946aa87f25b4575927b12c2258c7bc982d211e3ee4677895d0d0649148ab8c9d26ee3224a1f96391a2e53a442284f30dfa41fc4de99b32e5a30048678bc1128a3ebca5c8d8925266864b64963d2782491437e895d12c613cc422896126921a0c9bb93eb316642ec864826325be5a2a9e0c9671aae5af44b28cd9095659dcc868ea916ea68e494e90b12f5a4a849e69592a0ff25744b1963909e6211492294e91a2e50fc4b68aeb24f625847bc982d211e3ee4677868322ae32749bb8c8920fe4a34d0c8d8925265b24b1e93c11aae58644ae896112c63de4b1c896b12da50fc92294e92782259c1cd8d570dfa13cc34c8ec32af644048ab8c9d19122bac93d982d211e3ee483f928d25264ddcd0c96c92c7a36242c28d17120e33bc9f5826320ca5af49ab98d31ace41c490d97cb2af26434d1c967719b558664b28cd9095659dcc868ea934724a7485897ad2c31564eac991aaa78349144b089630dfa257427986991d8655ec42c8ff10b0a211448393490d0662ccaa790bb2192600c1318f2f11ea1b5c9e098b1243e415cc675639ac7225844ae96d31d92258ab1cc9672c725b4c4b5896112ba2594255937712da26f413889630d064fac9b297350736434c9a2923123624ab44af98472f165c92b69c96d2c7209c4b69943f12ba25844b18683248a4ddc9f584f323264b7cbd056d3a576259ab1cd43f12c61a64922896112ba13cc76197a1304950fe4b68aeb24f625844b18f79305a423c7dc924512ba4d248ab8c9d26ee3224a1f89652c72345cb3b9a3918022f04b698faf297236249499a192b1d67b69a49157193a41fc9469a191b124a4cb69958eac7325b4138943f12c2258c4ae896926ee4facb6c90d32e622084c124ec9a6925b4aa1fd24522ae3274575927b12c2258c7bc982d211e3ee4644937712da50fc6008faf25262f04a5c9a192d9258f44ae82631ad225a434193eb26ae259c6aa8ec912d225b49bb943f04c6100cb1c896926ae259c4b0896326ee25b4a1f895d0d064faccf68fbb0b5625ac9b2980d300558e64af9639308e07d4978896a9d93345c42284f30dfa68947649a391b1255e4c9595f329514bc60c6936525e25b62a1fd065248a258c4b48d6915d649ec4b08f79305a423c7dc8b8722ae32749bb8c8917ae41fc8b4928d34324d5c94996c912ce3554b1e8c01287e33bc832924522ae32746448aeb24f625844b18f79305a423c7dc907f251a4a4cd0c96c92c7a4a644b493571aaa259c1318d69297e25749bb896112c61a0c92293eb33da3eec2d5980333024222a5fc95f16060c1cb588c01248a32746448aeb12c2258c7bc982d2d922f5c4ae868326ee4fac5e094bf17964a5cc8e8c912f5a4b8495192a71802258c4b08f7922d233bc922936f222e3624b739127311a60f2a1fcd1726de2dd4d1c8d891ffa2f04a1f50cf92c625742739245120e25744b089630d064ddc9f599ed1f76433cbae973f0dba14f4a799346b13b410cc4e5549908a217caa49a2530dd52fe25294bea8fb4fbc844543f99123274b6497ad19224b84ae6970719de455cabc96ef335a50fcbfb947d19ed395e72b8e512c4251ea9d7d3af07623d62b59d6b32dc14ebe1a48347248167bea1395a8b0071bf4aa45217b1e26112922c96112c6257434184f32b5e49144b386cd12c2249c4ae84ab12c61a0c279884f1d526114c9998f10b4e485cc01909933dd63f66778c8931fa4b8467195cd19ee4ebc835524592d649144b6896526ee54740c79a1f257609ac9ed5a1fa6ee25b4922951d12ba2584ba8964f12d2259cc3b912592c66114abf9346aa3b258c4ae84f312c21a0c9bb93eb2326251c4a28845257a611434c957f31e216a42d39347271255cc84b89672a3a432436189690766536c85699cf215e449479788570eda5afc704524598023224575927b12c2258c7bc982d211e3ee47d7896d12ca098c8328cef1b1225743418cdb26ee211427999e9304e535482a92992b5e259c6aa92450e12085c10d82152192345cd0f92a132a26114ce7948f31e252a4ae697cb279635a4b6c988f214a434cce0524592da25844b18f7912ba4ddc279964f1ace25a44b2906519de336c6008c8915d649ecc16908f1f723ebc13199e9304e535482a9299248a36244b38d55216a40f48099a3932a2584cbe58cf71a2e338c4b089631ef2) (q (ReplayFast.packedGroup 6 0x60b4cba8bd727562e1c5ba8ffd2ad625944b19865160649acc50896b2f12259c6ab85f312ba210434184ab09e63aa48c5970b19b249ec95294b92d324ddc1d09731304a61144a289470b5616a42d393452f1e401c8e58f9d0422345cc2b8ed1246a594c7e48e3f23ad5cc6ac691ef30ad530e4b291cb23de42facbac95d12d625849bb83a1081265d44b19845209e06340c78fdb268965d6204895d12c22594420896332ea09dc13a878729854ebe4b5956b07564ebabc4c9610be62594ab5895d2f12249cbaa97310f0a64e2c32d495337657eab85c699120e5c2aa61c96b26862574255937731da450c10890bf25fe3f42768d27b254a60b4a5c99932516414c5ba8b8719de4b6c82a92a1254e4abc7db9277253a5bbcae693cd250e3414a1390b1209a33dc76898192986619493394f8b2eb25744b084ab26ee1a0c42084f31d5266cc8c5840912d60e84ab59977282665d49188ecf246e06340c7972d2e6a3f6c8df8fdd2ad6257442084f312c2462c34184ab1d525bf436b92311d9e65d448397892d86633cb2c92f3316d3f764b39857101a206cabd56c3851a5b0aadad2a12b9a56d292cd2591aad3ed6a148fb4a4133d8c7da5429a852667acacd959333d3aae75585d0ab6b5bbcaab95b4acc34994a7c4f919f2250ba887d10f2cc13e467c892089d6333bc83291deb14f2184c534f099f463c249384ead9782535a751cea30e923ab47584eab9d563f72948c85f2521477e8ab9298ae073274bf99702b3bf17dccef5745b02e33daba5ce6b2e954a6e94d96752e8953e664e94f8aebf17dcbaf531fa072359ca0f5131adde4aac957902f24ee4a74a808d7b285a44c4a0f51c78412471aa2dd29d24f2516aadad29d24f256d2709d2d71f915086735974b19ed5c0e8ab9646a9a3455cc0b5129a0ca4a6ac98d4d72fd53c0e93b9355a83e5402ab5c95d12d655ac9bb8963336a61144b0512f9afa44bab61c9651e5e1b2cb614f23a53a49daab5d56b12be219c791896912da25ac9bb895d12c61a6c4b085f30d064fecc789143229611d4b2e870908065af4a01958b26aa259c8698f033261500e13196d8a49709d49254f2392ba55ac4af896b12ca1a9cadc884126ee258c4b085f3308a3c8cb2e8783280567be94b99ef283d535ea6b9265192644a2a14d27b285260b2cacd79932b25342a80cd832a0144be6c1912ea4f3360493c529d9b025402968cd5b25a14036649900ca55f362495752759b1249d2b1ed63d25395d16ba2929ca0ab415494e5299ac7a4a6294dd74525353ec67d89702b02f605c672516ba2d65db288fd11f284164c6c98895eb13362644b04ec19d82257ace6c5f3339938367068e12ae0f5c1c4b0584bb09625a2bf1d7e312bd47ae70391ea9d173a2c98f594fb29e258a88fd11f23bd48569459052aa474a0c829508f85225882c7cd57331f155aeab5936f12c155ae4b1956b12da25a49bb8f2512c217cc34c8aeb24f660b4847952312d636246b4895d18026094c228945128e671c2d485a70b56597468b91430e120844106914b178252e4941982720a6485442f91250db6406c81a99d50b765f4ccbf98eea42b33bc201826320ca4d5cc5d923512ce3554d1c99cf242a4bcc66d92db2f9635e494b834105764902aa4d343238d55ae9bb896b12d225741da8961228663c4c2258f990be5bb4415544d9736387c2d8944ca1eb100c87a98f92ad5513620191f52d463fdc187953d0e8d50f66b48d5d1ada360ca1e944caa47258c4b085f30d322574a9184f32bcd548e4ae89610d062594a91896d26ee25ac1d085ab2c4e16a42d391431f3a08b4b10552389e664b2a45c7430b9d5d564b289270f065d52b61c96510825b0ca459522af4725ac0c7818d1fb6259cbd1813525fe3f2492550e797322e6cc7190e69f7325ac1d093432391447e88f982ca42b327490a537792d625749bb89631f725524a1f896d137a4fac92299d9345a0e6c9b2896523926464cba524592da25749bb89611f725524a1f93eb12ce5b1c131992b28d56466b5d9976a87f25749bb896112c63ee44b5896d2a9250fc4b298f726ca5b1c4b3945707365aecaf49977323150fea1f93772a9225b44de895d248a258c1318fb92092259c91a90d312c21a0c9f58709108a13cc42f9919344a57cc9f8543fa6ee55244b689bd04c648d4869947b229664667dc895d12c2258c341924526ee4fac27995f323d955267dc896112c64af44b58fb912ba2584aa496c712ce258c2799918aa9325ac37e896312ba1a644b0868326ee4facaa4839b287e452cad693faa87f49144b0937727d6258c7dc896d2a92098c1f794792dfe4af48f6554992c6257434c89610d064ddc9f589672a9263c49fd554992ba258492289631f72673c95e95489f732bac93d896112c63de4c16908f1f7233bc4ae8683248a455c64e937727d632244b6943f286258ac94694d52d9258f4a2989bd18022f04a74937712da49148ab8c8915d649ec4b089631ef260b48478fb9287e50c4946962b29aa3274b64963d12ba1a0c9f593f934723244bd698d525c25c1c4b28cdb19c650d47ab956312ba4ddc9f5896112c650fcb83896512da4ddca29895d27d6258492289631ef250fc6448c9d22ae2bac93d982d2c56423c7dc9431251a5354b64963d0d064fe4d1c97ad224e40f4279972d1042) (ReplayFast.packedGroup 6 0x5facae68cf72d71443e9e695cd1ad2443cb778d792e2168be4b48d6920725bb2927d46528b14d3681c934d2aae33dc95795a9249e3eda9a6cb7517824a22b0fc96309e62104c2298832cb95c46b88961e9f7325ac13b82751f724d0c9a656b9ab525ae2b24d2a319ee57269538f7321c1443e6b48969279a5734b7792ab255e3edc93b929d2a0235eca16941f06e2443aaaed2c7254e3e8c9f2d2af2df24f92c7ac96b33963ee410892fea69b3efc7ed57d592d65f541878209332a5ce4cdb98ed075a0ee49a698f501ca039ca7193ed2aba57228bbd95f209a24147525981a552587ac11d1572fd53c0e7818fb6a77b241c2c286990be663bc9de98a7928e629ab5ccf572df245e6af8961e9e3f4a84ae696eda54e4386b77961fa55e4f92a4ac965292a4dbc23a89630d3217cc493961f128a251c8e498f127f646fc33e914b0ba64384b76958b2d023c7cc0284a922f25ae2b0fc96309fe17ccb0f91c8af7765f47e3572dae5a5eec97f59b3b366092c12482a6a7cb4a74a22d2771f6d42064b184ff0d0217cc8405653a55243dc9578fb724ee4a74a808d792ca6507a944d90f223e50bc94450dbb2b233bc66c8fb1304e5354b6490db20aa4a8495392af1f6e49dc94e96ef2b9a4bdc9e6944527c94b5e4b492d73045512ec9f993b1fb65626c9d98eca5ef50bc97b5559aab24a72860c96d00fa1024a9d828d21b156d6c8597eb225252ecada545bb1e24fea914c96333765ec2990d291264248a2898d1312dde35e4b88945aa343258cac0895f2f1e5ec28bfd25100ee45fab40c4752d015c6e4af869f2e3553964b5976904d225a44af939b08ea219ca7291a12182100c7f886fd2b12415ca259693330245dcb24969f05560e5c1829a2f2cf556264af847510ce6314ac45a2f8a2668baa06c47708ea50344af53e1afee4f84b3a95a8a80f1bf448087592b153dfe4b3989933024c12cd5ce1128e94f869f099ab258d59164af84ff2c893d6ea7c97deaa3f25a4088951f1eb6393c0a65459a8b23dfa9ded3bd2759519e4339467204d4f8e11981d927c546068219436a50f5b8c67b5607ac0e259297bccef19b24bdc9435355afd649dcbef9354a4970834925543ba8762592cdcd58b08ea452ccdc91809dab3b548e4500f92d2431c807940723a15ebe7c090b1126a4e52a45c74529154b366b48cef191242c4ad496f9287a4b34963988d2f5e39c48a48e471ea142dec0c90b733f961c6c168b8729b261c2c03c907300d52c6712840304c65eaca5897e923ea49043aa9692a9232c0cbcc8b872ec661c6c3894912fb558965c3990f2ef65894acf4fa79f4e4fbcbed50f99af235ec87c944906f201b415d989d247603bc4bb591ba61e604288ac9070dfa553c2c285f30d32634cc58911b33324e5436b86410c763cbcabd909f11a244529afc95f0dfa241ca95886708ea3fc4a9c8752afff5ffcbaf935f212e24bca69991aa47f5c042f99495212e534c91f85a92cc667dc47f915eb13b01b4168989cb2d3257c4339968a39f473ca714f8f92da100c7c7937f0662053a9ecc96b271242649ec9361229141d681e9074a8435fdca10580f90b6603a83ec96912d6612c83e5323aae63c2cc755607907a581ab79c83d09461eaa7b8c6a71ee147f6493883d0d9a47f2b39cd6912d233bc4b6896b19125d2c67b92872b9a3d5c95392af1f6e49dc94e96f92b524f84b3992c722926232c4ec0f12475482e905989d24055c16c1697052f3151f65c3982d2f326874576947d16054226576908916055f7e67790652fbd4a268ab97eaae0b2bb4b828b029d03639c74092889f4f2c047d396f312bd5fb68ab8cdb2fda4c8ab52c9071e6211ccb5297bcb3ab65d442f956b0dc22574cea8ea3093e5bb2cbad97512d95086b739420b2bf340c68290df27aa45543ff87f911fe657a933d3cd250e509cbbe8cf729e2499a7bccb8716ea3de27b7cc9d324a477ab71d1572fd53aaeb73974a9f2333dc94495cd1eae56a4af896f928b540be67796c93216415495092a7255e40bc93b929d2dde57349e69287284e5df467b94f11f225faa933d7eb24ce5fcabbfce492efd493e93b92a925393de6ad493e11a063414a1392c70ffe60648b5597592c265d47bc8962b2eb25849b79974af13523c93b95cd2dde4a72cbad37712d665d4104895d12c20e84b139844b2eb55ac2c2895d12d625849bb83a1120e65d4bc4826312c613cc34c85f3249e634c201911b33323aac4b383ef03ba5b8c7b79609308a16ac2d393452396573cc0295db1e665534c9c8f390dba64ba927d78904c6493cab589632e1625844ae978915d649ec5e092a5305a52e4cc9916932ea2f5c9d596992516414c64e8b8716ea3ff481e8c01308a5aa4c928eb112d65af46aa85a90b5655ac85a906504c64ddc1d08cef239648d4bc783ed25e6345c66d92a125b6523cae69557255e3edc93b929d2dde4aa46b395a9275e33dcc7192bea49f493c4b34eab8d322574341956b120e161481e98b10dba1b5cc9c93ad093e11b47578eaaa57f4afca7c578992c245a4575927b17824a94c1694b932ea2f5c9d596992ad616144ae896b170e2dd47fe937712ca336442084ab12c613cc34186990be65c2cbc4986523163aa46ab8b0324d66284b9898d3080666646b390631da2345cbc79844ae6325848b48bc115d6))))) (q (q (q (ReplayFast.packedGroup 6 0x5f7ab59d50124ea3edc8ba8d7d259e66b4b5954cf92c6533cc64896720ba4b5c4b298c912ce258ca6785ab0b3e581c1cd877b274a546cc7b8477012a56b47f291c92c425cd416c9365065a416491b987d01ca039c2008e6f27d9581e4b18969321263daa67c9632926676c96b98c912ce533cb0398a7073625943bd883d31be28044a28e5d1ebe1c243818701237e5b14b9093fb2c4219f4bd38581212e3ccc2519393217e3954cbb4f5f92c6524cced92d73192259ca67960712ca3d7cb0b877b107a42bc8809180ab335664803845733e5637e4b1949333b64b5cc648967299e581cc5389652332140c28298df0e02425cb628f350b024fecb1f86852f8a585c96b89650ef6670abd3c9650ef666dca3d85d72f4e5882c6fd2d712ca3d7c4b1949333b64664a67883d0ef663244b39607215e585c96b89650ef6258c3d998db20861b04c6f910aa30301f48c057c5a28265acbe259c3b1b6410c8854f5f92c6524cced92d73192259ca679607314e25943bd883d012a085c1848f491fca3974cdb947b1ebe670ccbb83ad05c645fc4a288272e6a0f9c9f694e31e8206ac0d890dd210242fcb1090010956410c8f398db30165adc78d9140a2ff258ca4999db25ae63244b394cf2c0e670c8cc97b10a061414b9a83e727da538c0d8905922fe11dc9c98ff92739581e37086fd10be241c3a887590eae258c4b298f72a3611b4c538fe532ee581c2bd966b1f0a3bb477596bb12c624b48d190230d0a4feab5dd2252d7625149109a06ad771b8437e885f120e1d443ac896312ca63dca8d846d314e6424b5d998932ee4fecb1f96070d0a408c8a090e3125a62f2a67d957299d5e9e821996b31b5533e4b484053192259c1cd92d712ca1decced896329261bf442f98f7012a533c7a4807d2606460c13895e9331265dc9fd97a70d0243c48f6968108ee3cf4bdc9295210606c40718fd3201e07b41d594b72c41632696b89650ef620f44b193330d9a636c3dc87b331924b5c4b2877b0d9a636c3d987b900fa10243f0883d270a40049998963207a63acb149831212e3cc4187969d294a4b0492896f105656326c6485ab0b4e4d1c84b8f37215e68248c1809528ea38448ae58c988124b5c4b2877b0d9a636c3f089693192585cc0483b31c25632696b89650ef61b34c6d87b30f7201f420487e1107a4e1480098c92d8e676c4b186fd31ee4c0c81a9183012a09c4c3a8ff124a2504c0fa81ed1e7a3fac9fd8fd322714c865c38c0124ca4dbc5ba59099f7e515c1109365321158a694898ea9fcb0b747f252d7a5ae258ca499629211a098c03e840926420c3cb0b914ea64340f4c3b95452a9e629c94886fd10be1b84ab99035215e1c3c87196bd26424c8a96bc4092d7a259ab14c2632c5225a413184092a4e585cc2583b330124b5c1449734ac5358a44b1954f29262e1c4b48bc11ec635a48468d1720ca1024a939483180232748ab86fd10be63dc66d8fab0b52169c2cf957316ea5c1485794b92a462114c138aed2b0a28044a396bd317655b46aa9a3919126434c92942f29965facada92a1297666b4ae696ef25564abc7db92772a02507cb17988d24ca2c0c7889040ab0b258c37e885f292616a42d39573215e21145768c01170e2f047b197052972609ca9195852772167c5ba98f719b6327468b906504c6520ccd4979b23122c0c9a3865d1e461b0c36d8c89321a640481a9289299652ecae68f57226235541f78889111a550c8d8937520023fc4a8c8f3d2aed3eae4b19493170e2f047b182630812676c6008fab15da60b4a5c982715da30044b19493170e25a45e092092d2e414cced8409211a63dc66d885f0dfa455c64e954f1ad2345c83282632a4e520cb5e98bb282655b46aa93fb19126434340867d2d92532c5ba9a39254250bcada97eb335a52ecae696ef25564abc7db92772a02507cb17988d24ca2c0cbd884ff128e3d12b14c96707de5cd27d5c9630d06504c9fd4f238a0a217c37e95452ae61b6c8578715206944c664e8c89251252ecae696ef22624aac96492af311a3edc93299ad1e45423e847962105065cd2990d51b08da16c42dd86e110be1bf42d385a92ae64c84c188f0b1f5655eace1c1b733855a763bd969ca6471bf442f86e1206a1d5c4839291314e259c81e93232ae655ecb20966b0ade1c4c3879a07123a58a2ab6d56d04d663d27d5d3131f5540264b398eba07a63aa885d10b25fe3f24804997b1e99460620489650ef639747e49301221607bc82182b30fc2636acbdd25121a665ea8ebc96723ae46048ed50dda1ba085c18480952a623d247f2947b2b5654b4b9a83ad05c645fc1f393ed27b6538c0d598b51e5a068cc6b55c9a54657228a7d7352602453c0f782892bb1627e72e989ea1bb0ee486e546387660824a3154a1a9425faabcbc6fd12c64d2427997972a2d510e37e883b2885659e64496b8b3b71a644b159239a2e4b1cac0988ca13701f484d4f47826a01f47a3992123960e5cc914f47a2960eac1d899231e8e0ae4ced59cb8766672cba8947a9e8b1bf442f93e7327a408c41d90350f8a20ca7f2d6bb28ad5b06366877b0dfa217ca0c96c120463f943ec996b120223d47a29a0132cd55b6ce5818d00720e8417798f51fb655b4985875d1ced5dce4af84692ee64e42850d0a11fa549e693c912f28895ae6ca8942f279a) (q (ReplayFast.packedGroup 6 0x4e14b849343200242747df94572136557c70d8f1d005e4a5471356cf92d240e41cd984b193a35a42048cef2e6a48dc7c7833107d668e4b6781f524964b6cc92830706223984644963d1a2e5582c9dc9630be6533cced914f2f2e5434c2593fb12c6524c5c3868315da3ed4a1499db1402579c5ba867d1aaa259c4a38945299e1bf46b4883d2906300464e993b2b2209dc13a8271294a5dd49a18d1730f22c0c7d898272516436c64495d731d964ee64e896329262e1c3418aed285260b4ced8a012bce2dd4af58967124e1b346aa94cf22ae25a46b48cd9107a01f42048cef29063004b9a999d327664fc5e09a392972548cc1392db324a58f489e80950126557c68b94c903ea4a84188830101a20aac581948d1cea67bca7c928924ca3224873981900720bd471c9152a27b676c4b18a012bce533c4b4999d347264fcc9d86832bd6259c49386cd1aaa455c6b48cd9107a01f42048cef227a1bf403e840921da460c18388171f06407c0fa947b1fd604d47089460a27b345c950913d03ea0aaca4699ef2fd650bc644803907420834d088e312a3e5a341198fd32d2944f64b389270d9a355466c913d28963cc4644942f2fd667bc25493791d9661fc7ce584b92d2618cc25964eaa1b258c2f994cf22ae258ca4997b133b646642798aed1c425434cab8c9d252625a481c9483229e5e5c1cd94fb1d9a345c5c38b0329b26564bcc8d6919b230049fd92dd2bd62dd47d8982720fa676c9fd95eb12c64b74a67914f2f2e54341cd919929f625a441e807d0812249c9f1959104ee09d498193852e124d0c84e90011f7e426c0178fd4a7c73004a41896329265ec45818b8732b2676c8cc84f315da4b745ba8fb1304e4fecaf594cf22ae3884a869957193a4a4c4b48cef2f2e53ec7668d1729b233645e0911f25b66494b1e9957193a25a481c839b1ad233bcb6c833107d63e3cb6781f524960c447308c892ac141f66ab907d2b2209dc13a93431f7e3f240178bc1205e32247ed93e32c42508a83ed9591f62609ccab8c9d12d240e4a6c8d69178240bc644924b28955586ab096b89f1f64ec89e9343005e3e3aa86c9630be65432cf7ce8119ee5734b7792ab255e3edc93b929d33de5402a86d4cf12d254349a59863268641f2a86c9632926676c96e8b7527f657acb1f89672a9e3554a6789692906453cbcb919929f63b3468b97b109e62bb47108b031ad220f45c38c01193a5434ac8827704ea4e14b2a900110ca61e486d8c8932da63b2a86c96329262e1cced919909e62bb47da94832f622c0ccac92dd16ea3ec46009827242a32749fd95eb2c7e453c4b389270d9a3554a6789692f2e53ec7668d1729b25e6437e91571ad2336441e840932766674c9f9a39178254344078f0717823274af58d5512ce4664a7d91571ad225a466c807d180207d4155948d260e083464499ab205d4c1e4b481f517823274af58d5512ce258c8cc94fb22ae35a4a498c0128f64c1cb46914b21e211b4a54902f191200e41d082332a3e4332783d13d005e3c1ca46944b191240bca1692971fe25032783cd5522ae65647d89827193a64947da921519de4b6cb1e92a112ce35a44b48d032a7a49049e6903503da57343aa875b2dde5fa4955926529f25fcc67b8f91221e50b4966550d924e553c37e883d00fa102498193852e1259541539533299240043fe901f2a1a3c1aa06d6931c6166aea1692971fe25adc7184f07a13e4ec42368f069d9b102487688192306407c766947b026a66aa707d4cf32ae258ca4999db229e5e5c1cd86fd107a01f420490ed2b8a3f948c1901f30ba57a478a8e331c1e5032bcbd14f299e01f420499db12c6098c8468f292f2e4aec4b3903d0dfa098c2049735209e0a340c698cf2d4a686a794c9632a9e1a144b393fb27d640fabcbc96933b6533c8a786fd2ed2098ca93807d0812258cbcb89472e6a504cc9f83e9051a4feca998f290d0619f41808f46af2f453c84686fd04c601f420489632f2e4fac2fd952121b15e5eced94cf211a5e5c4b482632a4e10249fd95eb00fa5cd4c9f9793051a0a4ccb08f28aa430a34c679520a29f1bf44b28409229e5af4b558967216a258c6aa99db299e25948468d172a4e336ca49915725ae28045c3826308122f047b18c9d20ca33bc60089632826413c9fd95e7031a1a0cd1c8aed305a52e4c13952329464b14a4792a12b9a555c9578fb724ee4a74b7792a91ace5f7cbf5942f19123f6caf19588a5af258ca4996ab22ae32744b390b5207a3554ced94cf12ca423468b906519b633bca418b8718024664bd884f32a8a2c0c57697cf0dba5e64cac94d91c422f0440794b9223e4a4c81a982729464b143aa948f25425734aab92af1f6e49dc94e96ef2552359cbef8e2529f25fa4990514f84c601f42049617061e453ab55c96504c65aac1f79734ad57258ca4999db299e10244b28263211a345c4b496ab22ae2f045c38f63193a35a4832952719b633bca418c0112ce3554aa792d71402504cc5d95e727f668e4341867d15da60b4a5c98272a46528c962948f25425734b7792ab255e3edc93b929d2a0261e4c64941ea5af258ca498b871ec632748328cef18024664bd884f316062bb4bcc8e2129b2447ca5c9293304e4b14a5192a1291e5734b7792ab255e3edc93b929d2a0266b4a0f97df264253e2c64d56d2942) (ReplayFast.packedGroup 6 0x2f047b1908d1a2e419466d9157193a2dd46779483180253ec27984ff0cba55144078aed16063884b968ef91f624a4c80a9827258a11dc2d892db2542666c5cd9321291e53e4c4695cd2fbe5b84aab92a925a15abeb578aed305a52e4c13952325b63dbca4792a12b9a555c9578fb724ee4a74b7792a91ace5f7cbf5942f2bc63222bc8c96329262e1ca67896521662f047b1908d1a2e4194a938cdb1aaa1bf48ab8c9d0b3e2dd46779483180225a46b498bb34725e44b578aed305a52e4c13952325b63dbca4792a12b9a5f0cb778867255655b49578c891f6e50bc9aa511f9ffa098c581911f25b6523cae69557255e3edc93b929d2dde4aa46b397df29f2422ca269264a4f33ff4581911f2f854b469689278af2325948328cdb1aaa455c64e8cef12c6524c5c38c0109e613fc5768e212f225f0aa8bcbc1299e25948468d171aaa41946778cdb193a455c37e89632882545c5768e2125264b149508c012906524c859859f16ea2e1ca148b031f62609ca08826312ce169c204911f25b6523cae69289216a5f3caab95452312689ca97995b29e24994a7c97df25524a7493a92771f6d4a26a678965211a345c600948312c6524c859859f16ea2e1c37e951715da50a4a208b031f62609c66d9411223e4b6ca4795cd1aaa41946778c9d22ae388494992c52542549c4b48d692dde4aacaf19288af872594a148b031f62609c66d92db291e57348328d5512ce32746778d692dde4aac94492af221e3edcbf992772116499494e94172f85578eaf198f4a513336c4b28d5512ce327464492892fbe507cb5950b3a99e42ccc9d934b2c2e3974888593b92c617cc4b194933276241c8ab8c9d170e5d8ca6790b317823d8c4a3894514025e5c66c914f107a01f42048cef33b630049fd95e72bd61a0c576982d2972548cc13984f2b22461c4068785208e47bcb9a97391a2e68e496d905525fe517c48386fd22fa11ccae18ff32f7a1c44a46545f9f3a517c81e858108da355c7c28f81254244349e695cd2aae4abc7db9277253a5bbc9548d672b52492cbf752ff831e06344b1949325fe557c7988ff526b1613e85999db12c65d8c50095e707364fec34195eb2f2e453c41e94cf00fa1024981984f12c6533c8a793032166676cbb18a012bce0e6c9fd95eb00fa06340c7985d04ea5dd47e49343005e515c8e58e491e3a588472d8fd2b0bb258ca67914f2606524cc9d89070dfa5e5c03e840933b665dc153953330ba407cb408e331e2a11dca058e572abd613ec278fd1247248dc13b82752686530ca2b91cb200265b4b108e5b065a506c0a78f99005e0894c685763a99e5d8c9a58963292664ecced91992166453c204961725fe47bcd0492ff29f620f4b2a948b0b0e1604b949545300247ac3609001286d5d8e4b185f312c6524cced94cf19de10248a7979732762e1cbd8919909e62bb4bb198e922ae388464e92930dfa355c581995919b2520c60093fb25ba58fc3428b751f62609c7fc90d3123e67c45e08d17223e4b6cc92963d25423804ac8965530be2194bb399fd24ca53e47408cf72b9a555c9578fb724ee4a74954995f2b513806cbb8ff99ff23804703818f24b53fe68ab8c012906258ca4997b116062e1ccac99db233213cc57692dd16ea3ec4c138c9d2ec6533c677914f2f2e64ec85998e91c424a4c5e0911f324a336496d963d27f61a14af5963f07361bf46ab979929f620f403e8ff92b2209d413893032686345cb2a985f28ae472c95088652c4242fcbb38e5b045a506c8008c891f3246cc97b902f044a57346b398d1269a00bcbbf4ff9a2ae3004a41896329265ec45818b8732b2676c8cc84f315da4b745ba8fb1304e3274bb194cf19de10248a79797327642ccc748e2125262f0488f992519b24b6cb1e93fb2bd6241c37e8d572f3253ec91b97352e724d6479b95450b023fe42eb847708da502c411880f1a2e4a84d088c0129062c0c4b19493170e65645ba8fb1304e3364bb1911f25b632746ab8cef2f46322497b95cd269a066c0cc81972efa42847ae5a119ace443481792a719124abc0ea820d1f6e6844b469277203e4a7481a96ef0eaa5734bf496611d0144366bc910d06465ed2a05c07d0812258c981953328163cf48ec535987d60e6c03e840925fe4d0c017945723964d647248e1b1cde502c73d8311060206c49f658e992c6676c8cc993b31d2453a859d14f3276258ca498967207a5e5ca6799db2166280487250b3b3b6453cc9d896312ce63a48cc50e592ce4ccc84b89270d9a20f403e8409120e4c3c795939708e643948599379291a5644bde50b3a45a3cbc18797712166092411f947ab27710244b1896932760e6ca8693eb33123f3c702958d2706597c13b977526860fac8808fbf28ae472c7e498611e3954364b19493170e25a4a8694cf140264ec5e08f632072520cced914f2f2e612c64e8947128a35a460093fb2bce57ac3418b7515da60b4a5c95232506609cb678d571c1e09c4bba8fb91a2e2c0c64490da9c1f453cbcb89632926676ca678cef2a1a64ec50095e727f657ac5c3896917823d8c3418aed305a52e4c258c012a46609cb678d57193a455c66c8409246e65dcd1c97a325b66494644963d25ee4a8cd1795cd1a2e02548c38e0ead9f0e6ca67915712d2336441e807d0812258c49396cf2b2209dc13a97752606))) (q (ReplayFast.packedGroup 6 0x68e4c1392db20aa65dccb4970f22ae501c64e89691ad240e4bd1896912c6251c4a297350d3e13fcaf386fd064a66e47f890e30ade43f4af5865f1f1e07d4ae557a39aae5e8c644942f25ee5fac9518cf7345e5724ae693d521be345c779945b321153864b184ff29c259e484356458736257c34f84ff32d21bf4b22965b12d23f94c848405246e63c49b295e52d015b06c7c896507de42cc4af89632eea5cd2c7cc9630be6258ca4990b312be1a7c27f95e72eea1024c7c8967124e355480c905732d25c3c43386fd22ae32745c38b0132b25e6460096c1246e33bc0c6818f34722f04a5c9523304e460c4b1973529261a7c4b389270d9a11d443386fd2f260a3414982ab203e59f481a874726024d0c7f89037005e3874b8396e51efd460e66c933325b64154c3591831fb6574468b8c890f064a84a1793472fd65a0499499eeb0d7257c34f84ff32d211d443386fd28f6452cb8d986b202a16ac9a38efb301a51fab60c96309fe529c4a3877b0dfa596c49386cd2a9e501c34f95e72d82413c847936528f55b06c6d96c128321f6c33e8ef528b215bc87e58f9b1f2258c859895f2eea1024a0958f992ca258ca4990b312be1a7c27f95e72ed2259cc7c97750812336caa78d5532d211d4b8788670dfa2c04bcc92c3128e64ac8278f11031e68e4c648d17230651ec8a5971b313261aa961c96312be1a7c27f89672a9e406482b996908ea219c37e919925864bf4a209775081211d44339183341e4d14c359015072e3cf480f96912d3e0aac73f82db2cf55106a20902728863afcb6b8ef91dfe683481a98a934023fc2c4cc65f313163e64af89632eea1024aa7869f09fe65a4b87901910ce1bf4a0384c10f7a1f543e99a0d206a17ccc95875721c63fc4c7c856f21fa19f47799a01250963e623a86fd12c613fca7096792dae63e480d98811ddd42ce4b185f312c642cc2d5908d27124234a6789632166585c2d385a912ce679c41e8f9d1ed64ccc9c293472002426c36e9512a1370c3c4b48e71022e426acf3c965299e102403e908d061e679cb4f4f6b9ed6098c86059e7b3ce08fca3d508d92c642cc2cf85a70b5216aca67807d081242341cd95171f3a4c0c98794572396460cb1097172086394c72d822d31b6506c7cc822531a2024c0178e1b1e3a4a54bd280e501ce3f4c71381b7021206b4c3e97831c9a393c1f3900aa61f098c1f79734aa2f545c84652c3a586258aa8bc4092d7a259281dd79920762c0a846c9632166169c2d494cf12ce42347ce86cd124e4c0ca8b930f268e4cccb798263057a54caa8bc963299e4234a4990b30b4e16a47ce930312ce249c366883d2a9e355464e859f16ea16ac2049483170e30046b49517266668ac9c298db27fa4d1c57690011e6e50a47da8e21128e197c876981b1a2e5c5c5818fb1304e4a2c86d4e2192c6524c85985a70b52259c846951734562bb48438e2116064ccc9a38f371f3a20f49c290010d9a249c9fe98db1ad2533c981954f1aaa1bf464e859f16ea16ac2049483170e30048768d17343620b4432865d3036436e86d8c892bae5972c0dcd7b252e0b34c0d8f53203e43f44408e8aa1db1bf420490ed2b8a460cd049737203e683c78a93b0aa2f258ca6790b30b4e16a47ce930304c654cc1469734a11b258c4b3954f0dfa42cca679483292630044b28cdb211a545c50089470cbe4824483911f2a4e66ec75b958aaa4f545c4b18c012926520ca6790b312ca336c8468a01128e197c904911f101a259c85a8d172a4e355437e859f08122c0cbcc98c93472413ac64d06519de258ca498b8717823d8c60094b92a464b14950982722ae327496d948f2b9a555c9578fb724ee4a74b7792a93192359a88fc90712ce42d45c38bc11ec6345c832954f1aaa1bf42cf8b7500fa33bcbe79347223e5f3c9a3890704c6553c37e8409108a4e6424f90af1ece633c76290e3057a60e4bb8846d1e5e64accfc511f95da60b4a5c98272a464b14950911f10ce419c23a93f32b16577441d902d245a1c3c98291852ae948264b19493170e533c4b29517178248247b190b30cbe251c500908d1a2e167cbb4906504c6549c66d89672a9e1bf48ab8c9d16ea3ecc03e8cef33b6520c60089691ad262ecc959a39324264fc40688052ada32247d79293258a49e48c696b9304e67a4c559a1d2f56513293ccd5512ca41946778cdb193a455c5c38bc1241232247d79293258a4a846b489691ec6259c03e8b0324f25e6457694b9344a609cb5c8d791af64f9c87a88f127a23d04811995cb27f533c4b4992112c6524c859859f12ca62ecd1c8263327e35a45c38bc12412423468b976920ca549c66d89672a9e1bf48ab8c9d16ea3ecc03e8cef1802440443390672ada20ec4228c8915da3ebcc1692932c564b14b5c993d1e8243d2880c96512d238946b4896329262e1c7b18d1720ca098ca938cdb1aaa259c37e807d081233bca418c0116065e64a5c98272a464b6c7b7948f2542573493c96ef15da4aac42292af215e3edc880927732b649cca64518d88ea4f9c78890f50a723d0475e9023268e3be43a7592187626482939d273231a4a72a8bc9652a2e35544b384092f2242d4827896329262e1ca67896521662f047b1908d1a2e4194a938cdb22ae32742cf8cef180268e4b578963292642cc2cf9a39120e2e1ca6789650b4e) (q (ReplayFast.packedGroup 6 0x64dca84997d1ad225a4a2a8d17257a259c6aa98cb0ef620743c488072ae6259466d95a12b8e518c31f8c8921862f04b1296e7225235eca54887d10fe417aa5dd6bf0f9a1f3cd0b58cba166258c2f994930d32259c6aa936f16ea3ecc600984515da60b470c8b872852680cc1391692f62257ca418bd7160661c4b5495ef329e64dc9fd868532fa35a44b494551a2e455c37e885f31ee20d44b28cdb10765ad4706954728c632248949269319642da894d00d321639acba5912929763c7aa31c0391f8e518aa2ac96b12c6524c85994553112257c34c85f30b0a63bc815994f042e583cbd385ab0b524e2480457a78c7616144b198a726de1a642f993fb0d0a5e9aa2ac96929b6653e4b190b30d3217cc37e885f12d6653ca2a914d0dc240d2a2ac96910be42cc4b192bd0d32515427f84c508ea4e6c73980951d2a258c27f939b012a553c874901b2afe0b9499950e992c6553c27f939b012a217c23a8699098a39cc37e92bd0be65ec4c22997d27f6461c4a3880921d245c433e803b335e408c49890849d2b259c74a85ab0b52169c80d91672ae63c2c8f64e9592ce0e6c4b184ff27361a642f997b1308a65f49fd9187128a251c404867d1d2a459caf4813305ae4b9c8f0950523c64ae48008141218e475aa2ac9691ad2217c8ab8c9d2166258ca4992bd26de2dd47d986990be645a45eb8b871802257c5819483012a5e64cac8e1934064a4cc139455314620f48b2877b274e529c80d8945128e6114cbe93fb15da19f4c388e952d52452c480992528f6450416b988323fa32244b38d57285e40e4b23929b17825894b73988d302e3a04ae492c919b2100cb5e58a3a8aa2c0c4af89691ad2217c37e90b312c64af434c85f312ca0b9413498a307360fbca3c96ff23da3fc48a589eb22ce57a4ad69997200604d40999351043e6114cbe8f391f8a202499690aab1472594172809512c6259caa7957f12c6259caa78d5519b625946009493170e6564d01982722ae32749b78b751f665e6470c9293012a520c42f86990be645a45eb9845314665f49fd918715da3c9c4a388092d6a19f4c3895472d524b6c74a914b120251eca04988329963224a178bc130465894a5d96e720de5722ca7c6fd12c64af434c994f2b0616a42d3901b2ae63c2cbcd964123da25144a3883b120216f47045583b29e217c37e8963257a1a642f993fb314619f434289471d2a27ac48095831d2a24044f5885f0dfa4af42f99963272e400cb7f89310f8265cacb1c78b10be1bf42f999632ae61d5c2bf99e4ab07590441d93cf12f224c4b7f95832006130cb0d9962b3cb679481a594f90be1bf44b186990be6280428185052036653c9fd8685236a2434480996310761d5c41a90352ae61f0c3e09072b2c74af434c85f3279e25e4ad089310db65bfccb1557f90be1bf44b192bd0d3217cc2d485a7203655cc785957f098647b47f891a5121a24042de903523c23824d0b87b501d2630274ac85f0dfa4af42f991ed1d1a3a54b7f99871262408c9fa903508e61b6ccee545592be02544b490b312c64af434c85f3140213cc28185051046202c80d997d329e4fec34291b522962434480947b28aa0b5c10f91412a1647f44b3839b22ce4d0c95c90c72156636c90586c10c0e5682a2ac95f012a25944b184f3216617cc281901b32fa5ad413482e51402653c34c93fb0d0a46d48a5880b12d21bf495e945507360fbccd3947922ce57a4b7f9997026a04cc10f8ff1265a3f12a2ac96312ce553c60090b329262e1c58199593406609c8b4895f29062f5c2798aed30e25aa466d92db26de25947938a0122ae32745ba8fb32f32386494980950be665f4ca796b5236a452c486890128f6502410794cb191250bcc1194bb12ce551c6aa896309e62bb46b49493180257249648bc1311a5894b7350ab92ce42ac1f79454a3fb1bf436691fd2ba63fc4b5b93d6a037217c37e86990be64d1c36d9035220663bc2de85bb203546d628285031402217c37e92bd0be647b48da96ff097a18fc498966920463e82859d0b312d551567939454a167258c2f98963292642ccb6099cb2f66579c2048e5d271204d47e4925b2ea266cca3d55e792be258c34f84ff2bce0e6c41e88630ef6498ca2b964f28f64d14c4f935112d2452cb1093fb2ee625144a390430cfa50ec2bd97a6af67258c4b396c133965ecc8688f4d207a4ccc84b89270d9a20f4798959104ee09d4c6d93fd2686429484c93d9074253da798c409246e5d44cd9947a9e9b258c4b390b312be5b04ce590d1207a1a7c27f95e704c610248279235031a063cba8829128f63d3479892f2a1a325a473881172c9e086cba88fcaaf67672c4b386cd12c6553ca4990b312be1a7c27f95e72d825ecc431877b24c6593c4b490d130ee63ac9a3846f27f63f6433e996b31b6423ca3d59cbad822594c4f896312ca672c13184092d82413cba899b328f5627e9c48135313d672e4b1949321665b044b2896712c6257c34f84ff0dfa406426099cb12d2241cc7586e10b52631ab60c9632166257cb60997727d6491cb7a9716b2ef258c859895f2d82524c23a88670dfa13fc34f977532ee5384c7c9807120e5c6ca2e90d50cbe43f2c7cc963292642cc4af96c129c2251cc7c869f09fe579cb2284092d7a33645c38b0132b25e645e094b91802548c6779775246e) (ReplayFast.packedGroup 6 0x5b544d093e71e725eac01a97f723d25b9c66d97f31eb656d4581987929523c4423a84bb0a714f9e37e92bd12d2100c6b48263216645a45eb8c0129625fdcb739703291e5734b7792ab255e3edc93b929d27ce61e4aa390232eca38f4b499240adab4af46779065193a3004859896329262e1cc228aed2852680cc13992522d22f5c93f921523be4a849b78b751ffa17cccbe8d6912d25ad4a5897f72dce5c0cbf9948f2b9a5bbc95592af1f6e49dc94e95012a8e507c07096d528ee5fb2bc4cb011d82589495396e7255e5c0cbc48fb6b0e332746b4896920ca33bc04a8e252b023c9cb5a8c8929e2551ca1797f72c8e5b9ca47988d2e8a57228ccd15712c6524c5c390b322d22f5c93f984515da50a4d018c01304e485464e85f326de65f46b48969257a4194bb48cef16ea1a64bd8919912be2c0ca7d948330e25ad4b54992523be4b2c68b94b124d245acb8197f3302e523ca1a97df1eae5be49558f91255e496478154b18dfa387ca5883112d453d6e96d948f2b9a5bbc95592af1f6e49dc94e9501335a507c9348f5aa5974af46779065193a3004859896329262e1c57694293406609c8b4948317ae61c4b54992524fe48548ef89691c4a455c6b4936f16ea56047938c8929e2551ca17964722d6523c5e09817259649b4a1a8fa31eae5be4af8929d24ea49dc7db52bd92c6524c85986990be64af4a2a964b0b0a621c81598ef314e25ac4b190b32c96653cc44987720ba259ac53c96312ca20f43bd98a70b4e4d1c84b86c1215e1ec4c6d58a792ca1dec41e863b12c6629c34c85f327f61a1430386092ede480c76c8ea4b113258c859964b30ee259c1f7839b3112257cca796170be624e4b7f85850d3251240488e5d27b63f0c8c781d7278a593c86599b7325e4772a24c96328aa5124c7b8cdaa893258c859964b3112257c2f9997d308a5ad434c858531de61dc4b383ef0736190ca24976521dd51264b194932166592cc44895f0be64dbccbe98452d6a45a46008aed16ea2c0c5eb86990b0a63bc5e096252dce3eccbcc8e19170e6564d01982729065244b5495ef257a61dc4b3839b1aae24e4b7f90c30c86621ca2a8d17329e359caf087d32eca5124be49129244a32248a5803904123f1caa458778d3217cc2c298ef2056621cc5392bd2a9e40f4c3b98eb3052425c9a39545272e673436c87bd1ef9592e4b59455329e42cc4b185f32c9616a42d395732b6e258cca7964b225a258ca4990b3329e592c4b483b30b52169cab994550be651ec37e9705335242cc8b48bd7180262eacd4d9a919b652ec93159a992c642ccca7964b28aa16a42d3957333521bf450085f3238e2bb442294bb1065471e4b1949321664dbcca7964b12d20ecc2d591c7191230045c394550b52169cab999a90dfa5c14ccf9a03304e65448b48bd724fe3ebca6a93891aaa251caa78d691a2e2dd434c85f31ffa509ca6592a131ce515485989632a9e653c34c85f32b4a5afca5d979f1c11639e95392af1f6e49dc94e96ef2b9a639cba596bf29765b9cc7790af1782190441d99fd2fed44b682e8966ab6f259441e95b7212e52ec85754279ad2340c68294270fde4a5c896912917825caacd4c9632166653cb2585a90b4e55cca2a85f33352336c41e95b7212e52ec85759a992c642ccb2585f30b5251542d3994f12d20ecc2d59573335235541cd93b707de42a4201903f2292098ca5d8e41064e20d4035950eb353258ca49964b0b5251542d399a9160630048598b8726de17cc81d999f3406609cca78969076616ac8e38c8922d26094576895f29062f5cc3896a916ea49fc7d794d51ad2345c95e86992d7e5a0cc778f510c7e190cbb29297303249a4894516b95da2f048b5564b92d2653c1d9947b042a086cb25877b22262592c5dd6a917824eaa889d6bf0f921f1c88998baac9742cc4b1994f12d20ecca3d85f32c9625a4ca783b312c642cca3d87091e4a17cc34c93fb0d0a19f495e993712ca506441e86cd124e498cb378fe6ac97592c4b4935712cd592e4b294bb24c564de4b1949321664dbcbb48c01170e611457694293406609c5ba8fb3305a3864ca78969326e3c9464494d5076651ec10a894714023ff42f9869927f61a1433e997d1ad2515468b92bd22d22f5c8ab885f2c964ee49cd9641046e336c41d993d282e5f6cb5490b72dce44a46aa93db07de09b4048806b246a4484a9f96b523c20ff48e79978a16f258ca4990b326de2dd45c3984515da3ff45eb8bc12fed505ea0b90b733fa38544988641123a5d6c47597e8b26f3004859896329262e1cc228aed2852680cc13936f16ea3eccc168e190be61a64cbe89691ad2515468b994f257a45a45eb97b12a124664c9b895f1606140ca4198712d5257bcc659157207238343bd881d0f12201cab9896519b656842bf91c328c618fc6448bc12c4a5b9c8948d571116221c82f4e0d92c6515470697a712d2258c2f98699308a5ec44af993732fa5ad470b982b296665e2706d8f712c9417e82f9450af4f258c85986990be64fecca797a712c617cc34c98cb308a5ec44af994f326e65f4b5a89690dfa217c70690c722915e9e4b2883d270a181cb5f98ee9e3f605c7c858cb92c6524c859936f16ea3ecc600984515da60b470c8b872852680cc1391692f62257ca418bd7160661c4b5495ef0d32466428185f3329e)))) (q (q (ReplayFast.packedGroup 6 0x60945768bd724525244b549925257a419493f921519de3dbc58191572ed22dd4a58903924d245acb8197f3302e523ca1a92a32aae49d44b383ef080667c293acd172fbe4aa494e927524ee3eda78fcc012166258ca498b8726de17cc81d999f3406609c64e91691e525c2ca41982515da2f5c91494912d52649495e906524fe48546778f6f1606241c37e91570b0a098c5ba954f216a445478f8963292642cc794903d216a30045c3936f0be640ecccf9a03304e32748b4970b290660945768bd724525244b549925257a419493f921519de3dbc58195092ed22dd4c479257180242cc4b19493170e4dbc2f9903b333e680cc138c9d17ae45a495e8f291dde6494832927f242a33bc7b7970b1c4a40f485a948322ae2dd4c128aed1ffa54248d08f2719124d5c5e094f1285e3554bfb96472dce523cc4692a3302e50d467b95572a76660292bd4b11a2e495c934916b19b65c0ca7c96e12c5e523ca1a98209e3f359c78f915712c6524c79490b32e16327495e906519de4dbc5ba916917ae3004ac096bd19123554a1796471782523cb1295c92dce45e467b4f1f9a2e3c7c5cc8b9b2f56387c2f885eb1fee54f490e892f126a5a128bcd88d29a16086c108f5722f148a648389630d3248a4baf9872a9635eaca585257a4ae6042794d2bd12d2100c13197691e5239c48a481f71c8e593ccce8e4130c6258c4af84ff257a098c34c90192e1e415ca448fef2d3e00d407b830d049a08eca884f2992c6524c79485a70b5216ac95e89691ad2098c8328cef21664dbc5ba8b8722d22f5c93f86990be63004c5d8a010cbe66749ab940334722f044b38d5521a63d8ca329a03304e48547b7914b21a6519437e883d0d9a45bc9798ff1215a450c394514b99b64b6ca47914b1a2e671cadc8c9d12c6524c859936f317625a495e8263333a68e46008b8708062f047b19a03304e6494832916917ae49fc90a8cef1ede3ca432f85f326ae259ca0190d328ca355437e91571ad20b9440b83072b020254b588c89285e591ca4795472b9233dcbf58cdb22de0a347f8953d206956e6adc986b05be53928a5d157193a4a84ae696ef25564abc7db9277253a5404cd6941f2fbe5faca7c942f2dce3224bfb91431ffa643c8a59088aa8f4a5caa399cf22da038cc3458bba2ae32744b194931e52169c2d492bd12d2100c8328cef21664dbc5ba8fb30be645a45eb8b87180240ecccf8e1934064a4cc138eef1ede62ec4af908719b64b6ca47933f12c6524c85985f33176257c27f91930d0a3ca42d385a9210e336c7ff86992b724d1c23a8867257a41948ab8c9d26de2dd47d98c01207638649498b87333e680cc138cef17ae45a47778f6f0dfa35a4b8692bd04c625a44b194933176406482b96010d32257c27f970f334217cc97c95b9304a3ca42d58403234267c4d1690d330d60b7ca7292d526b660bab86cd172e1a409ca9c890d206a3b0438a9966a67f259c6ab83ef2e934a8ccf89749345d62ee4b498bb12d24af4a418c9d180242cc4b19493170e4dbc2f9903b333e680cc138bd722d23bbc8ab8b751f6638649498f290b4e16a4bb4933f29f64cfc68b896312d23ca42d397692bd64d5c6aa55eba9063004859896329262e1c9b785f32076667cd01982722ae32745ba8fb31c324a4cc128aed1ad24af48328cef0d3245a45eb95eb25f22f0427f954527562c0cb5496251ede6494b7392a12e065fcc7ad8cdb124e1e0c8b7917533de5eacbb654fba9f64d5c6aa54fb9a2e258caa798250dfa455c64e8d6920ca33bc9b78b750be645a46008f6f254253ec58184ff210e11d4a698fff19b64b6ca4795cd2dde4aac9578fb724ee4a74a80993d283e2434bef9467294153ee64e99251a2e2bb437e8d691eb6336c41e8f9d105a45d4a7d96b4b1774d5c4b34f1f95da3274934916b2e065fcc78f4eefb42a5aa2bb6d76d302d4cfe4b492bd1c4a3004859896329262e1c9b785f32076667cd01982722ae32745ba8fb31c324a4cc128aed1ffa100c6b4826320ca33bc34c916917ae46841728f27267e3bbcd168c89317653c45e08edb1aaa50bc7b798712fee591caf592f92dce523c27f988d1606605c9658cf71e725464ae49001298252a28bacaed22ae32744b484031ad2098ca58926922d65c0cbf99817291e50d4bef96ef283e4aaca8092751f6e45d46be92cf2a8e5b84981995aaa77455c64e8fa324e24b1c581908719b53ca695e89690806098c4b185f3308a65f47948e71229207dc723964f333a500c720806b1c5638b4b00953b050a388a794c9690806098c794896707de48d2794c96329262e1c859916917ae49fcc228aed2852680c6009827242a3274c1685f30d324fec33e92bd12d2100c7948d6904c641949b7976919de2dd48cc8a01128e48d49ab98bb17823554c9291df2f124af46779065193a3004859896329262e1cc228aed2852680cc138bd722d24dbc4b4982d2332098cc5d992524fe48548ef93571aaa100c5e0923521a6280437e915716ea3ff42f9997d0d320b9440b987112be5f8cb8795b930d611d482b82df05b2490cb4f935b1fee5a4c79e98c4af13345c9509789257a33bc8328c9d180242cc4b19493170e611457694293406609c5eb916926de25a4c1698bb324a49fc90a91df26ae3554950915716ea3ff42f9869927f619f4cbe8d692906) (q (ReplayFast.packedGroup 6 0x523cae690e0ab1757ec4af57a1a186258ca4990b326de68e495e896726ae359c6ab906519de2dd47d9916917ae2e1c6008c9d2e165e8437e89072eca345cac5947d30322c0c70c962b321e4a4cc928f6f25424a9c9578fb724ee4a74b7795cd291e5c0cb738bc12fed55f64af957d2e161a64a9595fb10ce5d0c43c86c30b5642648dc50b59e5242d44b190b32926161495e826320ca33bc9b78b751f661a642f9916917ae2e1c600976d26ae5af4a6e8d6731a668e488d93953332190c86197653032687470c962b2bde44549c4960f2bc2397490b8d1727b667845768bc11e6632247fe99712fee4a64b738e6b2c8e523cae68f57254e4abc7db9277253a5be4bef97eb20ea336abb6c9632166524c7948585257a098c9b78b751f661a642f9916917ae2e1c6008d552eda0c3ccad8f7b34725aa491b8bc131a64eacccc981934393dee6aa976d2c1e258c7949493207a48a44a38945140242cc2c286990be61bf44838f7b31a64254c58911b0dae1cfc39e86dd275a1744c9c85ed1d7a4f3c41d88329ef7258cbb682630be648d48698f7b15da611490b946b339e66d484c98029ef74af41318963245248d48698c012166524c5c3936f2eda2f047b19a03304e45a45eb927f251657bc7948a011ef6336c48386fd22ae0c3ccad960f1a2e42d42c2976916ea17cc7fe92c5160655f4bfc84753032197ccda97f728ca3224b738ff122525b2c6b388c32c2a4baacf0c963007217cccf099b52726557cc2297baa58b4af46779065180242cc4b19493170e3d8cd01982722d22f5c93f928b2bde4b14950915729064dbc5ba96252dce4034c85948f2b9a555c9578fb724ee4a74b7792a91ace5f7ca589930aedb258c794949321664dbc5ba8fb322d22f5c600890728fa5db4d0a96a8aedb5db44b1949321663ca488a86fd207a48a413186990be6208440b97cf32726534abd9235208a15bc31e90d31d6a48babb6cd171e5248a4bb492bd20ca455c64e8963292642cc9b78b751f663004483947d1c324a4c5c3999f3406609c6778f6f2542649488a86fd216a40f44a389451402098c2f9923521a62f04bb689070dfa1a642f9957d30e65a0423a9898aedb2c0cbb68aed0d066114a3599cf1fe255ec40688592f9e64e49cc99df20ae18ec9e79839209623d482d576da2ae3274a4192bd12c6524c859936f16ea45a45eb8b8718025894b7397032fe6523cae69557255e3edc93b929d2dde4aa46b397df29625db27bdc83d20ea1b344938f7b09461e143d59057260663fa914c96324523e7c4af97b13236258c9148f9f12be5ec482e896321661a647948f9f12be13fcabe97010be63ffc8c98685301e3a5ca8485851aaa59e4c69911b1ee218143049226acf3258c8598f290be6524c7cf895f2cf213fc8c986850d325c04abe97ff12c642cc79485f3292654247cf895f2cf242d49b78b751f66300481d8e19170e667cd01982722d260945768bd71ffa3e9cb5495ef2f622c0491492bd20ca33bc10b94db1ace67c4bc7947b17823224979962532e2336cb73929932165d2ca479648afff5ffc9af591ba0ba259ac07c95f301e412a7cfd2292166258ca49982515da3ca495e826322d22f5c60094832c1e0c3c7cf896707de5784cad991b12c6524c9b789670736609434c85f309fe59e48c992f926a21a1491f9543298e042408396b51e59646e58194912d52455c79492291f3e259c6ab960f1a2e5da4c8d8963292642cc9b78b751f6630042f9903b1c322e1cccf9a03304e57bca41982515da161495e906519de1a648b48bd731a6100c84a83ff223666646b390570c865d9487c981924d2403494c92a1254e4abc7db9277253a5bbcae6948f2c8e2f04a6b591b9f3e5af44b356b5aabe5ad2cadc9630be6656cbb298d30c86446a7cfc963292642cc2f9903b22d22f5c6008f9f2d522f049d54f9f92c63ca4a49903d2a9e48a4b0790b30b0a098c34c85f30dfa241c7cf991b160613fcabe970110ce11d4bff8ff10ea61b5cb0a8f2f1d5e14e2c8dc963292642cc95e8f292452583c7cf8cef20ca4dbc5ba8fb3180217cc81d8e19170e667cd0198272bde542481e991b19b64b148ab9825290655546b390b51a2e0c3c576826322d22f5cbf8948f1f225734bf58f57254e4abc7db9277253a5bbc6aa83ef2a8653c2bf8caed32165fc48064f9f920e40f42c28699212a62c439f873d0dba3e7c9a395451d7a4622a78c26332b653c47565555aa9e0c3c2c282630d3217cc20181f72aaa0a9c82b9317342e58cc31d88c3118222b449a9829243e4eb437e846d312e17442f6909ea4533004859896329262e1c9b785f32076667cd019827193a45a4794970b290660945768bd724525244b549925257a419493f921519de3dbc5818b751e3e259c6ab98171ace5decc0b8d671e3e355c4b38c012166258ca498b8726de17cc81d999f3406609c64e91691e525c2ca41982515da2f5c91494912d52649495e906524fe48546778f6f1606455c2c28b750d323c9cac08c89285e591ca4796bd31a64e54ccc962d303257248b59744aef7345c950977b291e5734b7792ab255e3edc93b929d2a0235e46bd941f11c60decbef97e924d245acbf994d0aef75c0cb738bc12ef5605e78f8d5712ce3004859896329262e1c9b785f32076667cd019827193a45a4794970b2906) (ReplayFast.packedGroup 6 0x100c6b48c9d26de0e6c6ab89650d3217cc7ab8b03280e5384bba8945128e48d41f5971f31e24fec33e9155279a57249518cf7345e5b8cae69755285d5c7e66c92db193a259467791cb1daa0eac1d88c892e3e50bc97b92872b913d5ebb48cd9180242cc4b19493170e3d8cd01982722d22f5c93f928b2bde4af467792db20aa4ccc4b38969207235a48ab8c9d2906355c9b78b752c4a499c7ab96e72546345ca7c9a2f2b0233dcbdb8fa4aeab345cac08c88a6675da44b19493216645a45eb8c0126665d54576982d1e225aa45e093aa9e233c444b194932ed254241cd89652666429472e81351f9241d44b49149064a5b62a84c9632a12257c27f9493160242cc9b78b751f663004bb493332eaa2bb4c168e19170e50a4d0198272bde3c441cd95b112ca1b3466c92bd19de1a642f9916917ae4b6cb8594070dfa5384bba88672e1e41544b48d69128e5b64201832f064a2f04c0291cb23aa63c40f6969327f61d543ab910326c63bccc0a8f211eae636c8c38d169eaf455c64e8cd912ca2dd44b19493170e3004b1292672dce5734a7c8f5719ee4a9c7bc93e4aa13258ca499509257a5da4999896520ea593aa84cbc112c6524cbb48965266642cc83a896908061bf49b78f1107365d5441e86990be6542458184ff2eea219ca4a999d2db24da41928331300a47548e991cb203e59f4b49858731e24d0c3aa875b1f0a3f04cbe8e292ef23cbccb6814d0ade00ecbc297d71d0a4f4aa84c96329265da44b29333216641d4a418f112eaa2bb466c92bd26de2dd42f9916917ae3004b1296e72a1233bca7c8cf718022e1c57694293406609c96d936f16ea455c8b48bd7193a499c4b484031ad23eccc168e192bde41541cd95b112c6553c34c85f3128e59ccc788135026665f47e58fc92db24da4192980523aa474c8df81f50b0e4d0c7c28e292bda65b47b9988d1eae5572a84d5091d9642cc8b48c0112c6524c9b78b752ed24cccbaa8aed17ae5894b7392bd12ca41d44b4840319b23eccc168e19170e50a4d0198272bde33bc96d90550dfa520c788839b0d9a20f434c85f32ce663c409a813332fa3f2c7e496d926d20cc4c02947b1e560c942bf95c723aa3e1444381f530164d0c8f2814d045e17bc2f394509e5704d40998fc931e2100c37e89650d9a4ccc41e8f2b1f3a3cdc981938531b640049a1920f00f26074a669243203e4ec47428e8f110e65b4a7b567399de53e467b8b7522ae2f5c64e8b8724ce35a41cd95b123963b54c028c89311a0cbc96399f11f4a345c7ab8f792ce64a9cb7c93ef24fa50f2788c963292642ccbb493332eaa2bb4c16916917ae300478896a917824eaa788d76912c6524c999896520ea4af4859896329263c44b5f86990be639044af8fc116024dbc5ba8fb318025da4999975515da60b470c8b872852680cc1395ef1aaa33644b28cef22d22f5c4b48d6929b63c9468b8c8932a241545e092a12c4a3aaccf74e4192c6524c95e97691e224ccc4b290752c9f259449386cd107a25a420198631e4a593c38482151c824d0cb1893d921324e14b3898da9e23258ca4990b32ed24cccbaa8aed305a45a45eb8c011e225aa45e093aa9e23455c64e8963292642cc9b78b751f663004bb493332eaa2bb4c168e1925264af44b290751ad235545c394293406609c493954f19b233bc34c85f322d22f5c96d90551e225da4999975515da35545e0976919b23004859896329262e1c7b19a03304e45a45eb927f251657bc95e8cef25b6415481d894712ca4ccc83a8d69193a553c9b78b751ffa49c458197752fe65b9cbfb8b9b335a57b49e695c9254633dc95396e3255e50bc7db8c8924ee5604aac57f3aed23364600982712c6524c5c390b322d22f5c93f928b2bde4af467792db20aa40ec4b2933320ea35a464e94f92fe63a0467b92a31d26258ca49976912ca4ccc83a8d6912d2249c3668cd9257a33bc41083072b02636c9bc988d2d4e4b1c94b8fa52dd93a4e68b95cd33de5bbc7498e8d255642c488792cca4e35da466c8c012166258ca498b871ec6680cc13916917ae49fc94595ef257a33bc96d90552906455c64e936f16ea49c2788c95f160213fca0394e12e1e251c7888bc12c4a5b9ca7c8e8119ee57246818d0527aa437c3fc8ef3249d3b2e4b289270d9a4ccc41e8ecb26f212a43c197951d8e59a2baac963308a5d549a3503b9782258ca499769216617cc66c9157193a4dbc5ba8fb3180240ec70c9293257a33bc5c3999f340645a4a41982515da2f5c4b294e129225a6496d9055160649c6b1292672dce4a8ca7c97f3257a33bc67b90b322d230044b1949326de2dd45eb96252dce520cbb48965266641d46b49157124e1b3441e8cd9170e49c4ac08d1733de443ca468d02a4e33274644988d258e3e94b7792ab255e3edc93b929d2a0266b4938941eaed34af44b1949321664dbc5ba8fb30d3217cc8b48bd7170e3004bb482631e5216149148a01128a251c9ab896329263ca485a895f2e1655f482e95faaafb258ca4990b31e5248a45008945128e42d4abe535792ce355c9ab96bd29ba359cc69909507fe68e488d93953332415c3219829218643e4bd093892b5e578482e8e5d242e4d0c9b68aed00d62f0468b982d1ffa3864b1595ef2b164194677896318025d948dd981919125fdccb896e7253239ac9509647254e))) (q (ReplayFast.packedGroup 5 0x2dd47d98c0122ae2c04bcc8e19170e6564d0198272bde257c99989670736355cbb48cd912ca4af467786990be645a45eb970b280e4b6ca70977512d235a482a8945128e5b6481c83eb17825c7cc78984527f62bb433e962522aa5b9c9e694f92c91455e5e0976919b23004859896329262e1c8ab936f2666259c1cd90a5242e2bb4a149a03304e4f24b5f8c8932a217cc34c905d27f61a1433e8965257a33bc5ba9863279a3a048bb995f2e965c048455863aed233644b1949321664dbc5ba8fb31802455c99989670736429490b8aed305a38645c394293406609caf792bd19de4f24b5f8c8932a24154c318d671ffa17cc34c905d27f61a14b0b8e5d1f925ce4a418d5712ca45a45eb92a32dde573468b82171e9251ec86599b72a5a0ee4bd782e31ee6439ca1056ef970e3ff4b7790f7255e3edc93b929d2a0235e46bd941f11ca238c1be837b2a525fa4bfb96e72e9633dc7d192c722b657ec58156bfa166258ca4986992666259c82e85f326de65f4b0b8e5d1f920e6c85292172d7e5da44b2803904124014bea9995336e57d4c028529046642548f29236b0c7618c8c753c9a2ae4ccc4b392bd12d2618c8c7c39b1cba463c9e4515797825da466c9157193a258ca4990b326de2dd47d98c0124fe241ca3e8e1925264af46778b8712ca619458199593406609c96d9055321e161437e933312ce0e6c6ab883d0d3217cc5eb926715da1a0c2799845304a4d2425585ab0b4e4d144a2894723963b547ce980519124c0c85f90431ca650bc97b90d3123e5754c6d97eb254633dcae484032db267c4a528d1710b25734cfe93e12ca557266b395c90be635e46bd959911ca405c98c55c9ab925df4af690b1209a506c2e890450c7a00d407181e708ee415ca8191ad2246060c73e9248a4cf5da466c9157193a258ca4990b326de2dd47d98c0124fe241ca3e8e1925264af46778b8712ca619458199593406609c96d905529064ccc4b3839b1aae1a642f9916917ae589493396e7254653e467b988d31e24fec75286852f5e3dccc9192a921ee4abc7db931f24ed62368ab8c9d16ea2f5c8e58ed5191262349638fa51e12594a98fd29d263e5402c91d0b322d230044b1949326de2dd45eb96252dce3274a41976919b2259495e8cef1f46648c7bc527f97824af44b48403193a258ca4990b326de4ccc4b3839b1aae5da44b2883d19b233bc5c3916917ae49fc6008f633406609c94595ef25b641547ab8aed308a4d2425585ab0b4e472c76a8f9d191242fc97b90d32e913d5ebb48cd9180242cc4b19493170e3d8cd01982722d22f5c93f928b2bde4af467792db20aa4ccc4b389692072) (q (ReplayFast.packedGroup 3 0x589c4b1956b32ea4a44c7552bba576259a815d02b325a60942d3894533aa52649de53fb8b7617149fd551bac4e55aca8d9974a577098c95d5627a6ee25ac1d082092c4e61144ae536f92d64dbc8ab9a392666259c1cd976921662bb44b2883d26de258cc229349095616ac2d38f9d2b1a434c85f91caa16742cc8b48c0122ae5aa44b1949317ae60b45e093aaa2af258ca4990b322ae257c95e97692666259c7d9914920ba57ea8a4c96922920d747388e4729b607dc201839b12c617cc8528e5d20ba3c948c78135242e3f247e58f8b32fa38ac7168e292db24ac41538e2307d60bfc17c92609f67258ca4990b326de) (ReplayFast.packedGroup 2 0x12da25849b7895d32ea589c4b2877b10be25acb0f9376ac4f2574b1384f312c5589e4b696272ad6241ccba895d12c61a0c81592bb2c4e546c4ae89630d0655ac483903d33aa65d4948957326ee25ac37098eb1e663a2424f8f0b0bfa4c4c9fd966d209e06347ed98ed04d662fc2b791ecb1d7)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000008080000000000004000004008000000410200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000008080000000000004000004008000000410200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000008080000000000004000004008000000410200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 58, 87, 98, 122, 175, 183, 205, 207, 219, 234, 242] 0x404000800a000008080000000000004000004008000000410200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
