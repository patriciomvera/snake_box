import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20dc5fb882e872325244a58b4e871f237c49d438d967624f4600893a870f286459e438391a22b7453a437f89a22e9c269437d8f061e3c1514369900a217a1b3c89710b50d964c3822486c7169c5a0435d86ba2cea1adc80516850d4e1258598869b11bc28243458caa2cf21a0cb33025e14cc0d6430f863e0c3a19dcb3515ea20b219cc12f09950cde5a187fd15c62b2a0d8c1b116650cd64a6894704510c5e4e789d304510c3e18b8222861b25ac4b7822486172cd41248b8704890c264a08b3a860f0d8c1b48226860b3f347ee427184e238a2181c2711c4d0c061388e2485ff09c471142fd84e2388212ec25d1a790bee12e8d3a85cb097469c42e184ba34da16ec25d1a6904ce0998d2e85b704cc69642d7826634aa16ac1331a510b4e0998d2684cf099c68842d184ce343a167c2671a190b361338d0a8597099c68442c980163402162c28d195d0b061468cac85770a3465542b9851a32a215bc141191909ee13d8c7c856b09ec63d427f84fe31ba148c27f18d909ae62f829104d63142159c29118990ac65938740855b2c9c32d42ab964e180a154cb270c010a9e59282da814f2ca4053405b9652016a02bcb2900ad0a9616a88d7167d0a8e59987c517a61f0a147c3a104450a0659d853104f30bdc1aa42778e1e1c445a742719c3a000470f41ad835a2cca052c677014a2cd2133cd050462341a099cd231a4a04c6098874f02662cd2098c1311665098e6898b7f1a29097669882351a65096e6798cf116f2332a005c00b19be33ba005c2a304c60a34658827519460a04649827b190609e412e826704e209dc12d800b1fb63f64609400b8016308212dc25b185d09de13b8c3884e309c4623426784ce315a12ec25d18cd09e613c8c7484c70a3413a814104f609fc6628cc7196a32bc64f8ca1192e323c63e8c6f051e09ac1318c4f18a2312c61f814318790a3e62f828f18b50a8e14682750282336c66e8ccb054233046578ca1191a32145b68c868543332c6598b7519690a461488c3b045630f2148c263187d0a3e3768b2e851b32941198ca684eb05041408c9082830a34147827504d6098c6308c6318b6313c6288c4b187e050461e428f84fe31c2146c27b18fd0a06140827f04f231ca140c27b190109fe634800318d509ee63b822d18f109e612e827518c90976133825d18a9099e1388267188909c613b8271186d09de13b82791fb23f5c60842798016307a13bc25b185909d612e826b18a50976133825d1885099e1388267186909c613882751fae3f54607427580163072138c25b185509ae12e826318810976133825d1865099e133826b1faa3f4c606426b8016306a133c25b1851098e12e8c3104c6099c7e88fcf1811099e0058c1684c7096c612425d84ba098c7e98fd11815098e0058c1884bb309c12dcb291845002e5928c14801300245e4800a84af00245e3800a849700245e2800a847700245e1800a846f00245dd800a800f00245cd800a800b00145af8006846b00145ae8006846700145ad8006800700145ac8006800300045ab8002846300045aa8002845b00045a98002845700045a8800284532cac5938b4a844f2ca45928b48844b2c9c5958b4684472c945948b44842b002c58f800884232c54005420f9626002a106cab70015082e55a800a84132acc0054207949a002a102ca490015080e522800a83ff290c00541fd91ee001a0fdc8f3000d07e6478800683ef23b400341f391d6001a0f8c8e9000d07be473800683c722e400141d3916e000a0e8c8b50005073e454800a839b229c00541cb914a002a0e4c765000d071e3b18006838b1d8400341b78ebe001a0d7c757000d06ae3aa8006834f1c9400141a18e42000a0cfc68b000d06763448006832b1a1c00341858d0a001a0c1c683000d05fe340800682fb19fc003417b8cfa001a0bcc63b000505de31b800282eb18cc00141738c5e001a0b7c62d000d05a6315800682cf18a400341658c4a001a0b0c623000d055e30f800682a7179c001414d8bca000a0a3c5e1000505162ef80028287177400141418bb6000a09fc0070bb2001209ec0070bae001209dc0070baa001209cc0070ba6001209bc0070ba2001209ac0070b9e0012090c0030b9a000208ec0030b96000208bc0030b920002085c0030b8e0002082c0030b8a0002081c0030b86000206cc5b5001103462d98008819f165c00440bd8b22002205dc54d001102e62a48008816f11ac00440b588ce0022059c30d000902c61858004815f0c2400240ad860e0012055c30500090276181800481370c04002409785fa001204ac2fb0009024e15a8000811f0ac4000408d85520022042c2a10011020e0a3800481030514002407f8282001203ec13d000901ee09d800480f304e40024077826e001203ac103000101ce05e800480e302ec002406f81720012036c0b7000901ae05a800480d302cc002406781620012032c0af0009018e056800480b302ac002404b81020002024c07f000100de03c8000806301d4002402f80e60012016c071000900ae0378004805301b4002402780d60012012c0690009008e033800480430194002401f80c6001200ec0250001006e0028023000d00660028021000d005e002801f000d0056002801d000d004e002801b000d00460028019000d003e00080170005003600080110005) (q (ReplayFast.packedGroup 6 0xcf459c4033845600ca0d9c1b3166512de25b8b3e896712cc59f44b5896a2cfa2eec235029114162828b408bb708c4394424384862cd2122c245166909061208b34855f001c1574247848e2cd21abc35716750d0e1a18b38867f0cfc59c45d994f22cfa2ebca7b167d17564898b388ba729f459f45d1922a2ce212bc257162d173e48c8b3886bf0d7c59d435586aa2cea2e6cacd1685172e5688b428b93002458e45c795922d0a2e2c85f166d170e5398b3e8b832b4c5a145bf959e2d0a2decacb168516ee37b8b2e8b7308b431e45b78df62cba2dac6f1165d16ce3798b2e8b631bd459744e990b62cda167c857166d0aee27184e9169909fe16782bb19f633f412d8cdf19ca333c13f80c79966031c65a42bb99be0aea2d7cb3710b22fbc42e45ab8b1204bc12e45a59aea1f446bb438387062cfa2d1c47b0445167601782268b332d045d785048aa3154462e42bb857633a2210c4211f45165e2108fa08a8b151464445298a5232622cac15502ba0a3a2c9cb39008600c419f4591967a234450d89aa8b1b1ef45994587922e2ce22c2c21d170208822becb3d087a110c59c857591a226ca2b9ce9106d63a4a2b8cdc51082371a2b7cee113aa3b8a2b6c91b008d15a659986191546112a04ecb39067a027419f45679666225c30687c48acb1f7c0f08229000a089a2b1ce03053638022aecdd31baa37146e38db9173236c22adce91129e3a4a2acc9e3169d15564168b348aa7225c42b44a78d56215a1bdc2f709a90cee30e8b2e836b06d459942c993a227345a742c181de2d8c07542b7959e25b459e42a1966a19d419d429b8536226c597429b966e0a6c59a889f165d0a3633a86f084eb046c145818884cf1cc439a828b00720622131cb3902ca05bc489425d8a7a129a0a0c22b0bd104ce4ba89710449032e748837b1d25002e131855304ba04cc13d8d2104ce0b0415b800b028209d41468d011a060a841648cb319e2321406542c9991a32841648cb519e6325c3738b2e859332bc64e8cad1986335c66f8cea856f0adc65e82c904b6334a160c2c904b60b0466b8ced0016340a2a9c15f1a95098e6af8d5d0aa6098c6a7455384f6347416d82fb05a3057c6a4427b85a2154c15d8ced04f60b0466c455399fe0aec66f8ce8857709ec66a8cd3054209fe1358cb884f709ac15b8cbe84d70aec2a9855504f609fc2a8826a8aab151464545538a52326a2a8c551165e316430e8c5a8aa32cec2a88b2f18b6186c62c45519666316c02a8c588a9b383c0038e108a9739240028e4a8a93395c2a48e57063a39622a4cb390a92395c1948e588a932cec4808e588a3f2cbc78a83b91e2d12c628f84b1167e3ddc54d8f748a3f2ce47ba851f1eed12c67ba844d1eed10862108f9f09623e72210c4211685151e7de82571f7d0b167e280091f8d0b0615b8cc3058a14a413a8c9e856f0b042a38545056d151e2948c9c8a8b321404c8c8682bf34fc6a0815f168114ee71e82f91c7508fe11f8b348a6f04940dd81b484df37141378dc68a5332540528c968a4f3a2c74f8ea11d223a4c7428bb11cf5148e1148233044d148607982268a2b285c5098b4e8a27000418a82c7057914364bd86470c790e261c4894f167114267ac84e71eb5141e59987bf035605cc11444fb967a13cc60189b089eb2cbc0c1819f0de513ce4d48b3c83572ccc22581ab0f7d13161c58381044d1306599889d0e9a112a03ccb3500f202841134459966a049c22c44bf9dc23b8c4f38b3c897707840c344b996862b246018ad0851f0e74147424984922cd2258c5630943128459f44ad965e1aac255c8970de1129e17b84ca894710f459c415b82b61dd459b44a195c2159c5a1448f965e1bd40be87010451122e0f381e90445121e4368871008a03a2242c151022606ec0c74477849e044c110446d83d2021a235cb3f0a2211e4257446989ba137c1134467840a073c1088b4e88cb142c28b8b4c88c72cec1af83b9165d11864af89690451117e59e88d1140a25cc56e845c82fb2cbc37a817d0de10c1e183833e88bb26ac59e445b94ea2cfa22cc24f048d01e611f824500f2115e128822688a727944f482288437086c5b4821e889b144c5a0444b8f762cca224cb3f09be0454259444785de1374222c4d5170a133a21dc23509be04540ec814888730bbc20183e4885f01dc113436593120d92214c9030449104e59b8873082510867ce8f9f15ca2cf21fbc53107ed0da659b887316160da220ecb371126201442e44158a621412209cb370ed61a5444b839a88232e0c0d943b387662ce21acc3591675103e6bd8d90881b371412a8dc6881728f45a743f9946627f21fbc2f706c10fd65e886fa87e72cdc3b5886087e326cc59e439595de0e521eec77107ab1cc439443d39f1208ec7c543cb95de2bcc1c843c9959a2fe456940a5814a2cba1e3ceb51d910f0679082371e450eee7d483ba877f234459f43bd906e2cd2125c24b1f650eee1258fb0877328fc22f8b3a876f1bdc5e786f8876b1a4431e43b384520cd447d88bf12310ec6599853903610ebe3e587cf169d0eb67ac84e11eb50eae4a28bd312850ea659c89151802244a125cfad04963eba1ccc399165d0e9e407880d04490e6e42d8bf910c10e663788bdf0de50e5e59788970d2a1bc21cacaf3169d05e60bc822486d31dac1b44393966a) (ReplayFast.packedGroup 6 0x1c4614d80a50b691c3e06086f08dd70e8406086ea8e0b04340a585e286870cfc5cf83428e072cd412880a104851c062eb81f908b51bf646286208df7120c237847d167e1be656f85bc8def2ccc14e83408deb0a6c14c85fe849306fc021862e848f2cd41238b7104911046599841103611b9618c80c30dc9168e23c85a2853b0a5c14e8b4c829f00e4061814f00651bce17a82bc8de30a2c04580e6852b0a0c14a85fe8ddf061c5c481888ddb06ec0df82268dd7028c236c08b08d91ba614586e7821a0622372c03b02d600ca371c6a30b711b8650d8b3c8dbf0cb419782228dbb281459e46db94a2294c11246d994a2237c31046d594162cf2152c2a511a62ce2366cef11daa3adc76046cb967a281422e46c9966e1dac43585c48d8f2cdc3bc86b1059d1b0e3cd87870b891b06136821686d7257c1b58b388d7f136c2bc84d48d7b143c18985048d73162409684ca8d6f3cf47a643019e623c3418046619dce3be229dc53b1dad197e75e8ed68cb73af476846599d2e3ab232bce6b1d0115367358e868a9315342a446559b963782329cdcb1bcd193e16e8db48c9b367c6da464b9b3e36ea169c2d31b21057e0af8d6c8c17354c6b6456382be359a2a5cd531acd14ee29d865b1d7d14ee17e86591d5d0bf616b85631d310b5e15c854b1d050ae629d82b905ae0bf4719453b8a7639b215cc60b0572195c6fc460b8c1219546f146098a46194c6e6452385ba193c6db42dd85ba19346d042dd85a6192c6c942d385960b746be42cb82be0b4c6b4415f8596057c6aa43818716254c4ac83810a4515963eb81d90ac916b659b8779112e1a9c42b43dd8462294c40683dc8aa329043054547955a18222a1cafd14ad12c657e874285bf2bf432f429f961e27b2030c29f00c1017e2a1805e85b716b416f426b84d60b6a159c26b19ca0acc2a38cf8859709ac16584b119cd10862a8842087a70f4c33046b58aa21982359cf571ecd1aa67aa8f668d3b3d5c7b246999eaa3d9234bcf371e911a4e79b8f468d233c1428f468f9dbe3bd2346cedd1de91a2e76f8ef28d133b7477946879d6a3b2a342ce8d1d451a0e7478ea28d033a34752467f9d1e3a9233ec2ff1ced09c66f682708cf737bc13846799b86375a33bcdc11bad19ce6e18dd88cd736646d5400b8016362217dc00b1b0d0b6e67282ca84d70b6c1358cba85b732dc66842c59f6a0b12168cfb51f7109ee13d8d70856b09ec6b7400b84f6002c6b9427f856a355a13dc66b05a20bec16d827f04f6347a335c2b51ab5199e15a8d58858b3edc162424b9f56092a210cf9b084119867cc84208b2f3e5c2cb465d9f2a165a1e9cf7307a515467b883d28a8b3db42a845299ed6151228fcf130a510c0e788830287833c3c1e0851f1e350f061e08f268cb73aac32cce950ac739fc2a5c53b1cd10bfe71c82fe85cb38dc17242e19c6a0b822a4ce3105ad14ee17e85490a9638bc29d8e3e8a97152c72645498a92396a138cdff04e10b566fe82d4859b37ec166454d9bee0ae217ec65705fa15346fa85631c0915362a68e128caf377c32acdc90ca736cc327cd9d0c9b363c325cd7905bb3594169c15f1aa10b2e67b82b282bf151c0af82dd05a6345c67a82ca82bf057c6a1454799c612c665b8ccc8523312c148430598920a42162c305058a151c7e142c5858a3f2a182c3050962151c7e044b1858a3f221e9c3d31f0e12c47be43d387a63e422a8c5511f0a12c47bd455187a63e3a2a2c5451f0612c47bc454587a63e32294c5290a3e3c7a294c3c11e550c0e181851f1e390c0e1e08f2886030c0428f8f1886030f0479242ff85fe0c0429d8e468603152c72a42ff8a92398a172c2e505fe14ec72242ff8a96394a172c5491cc10b8617082e50a76390a172c54b1ca10b862a48e5e85af0b5c170853b1c810b862a58e4e85af152472e427184e20b5c2b18e0c85af153470d42d586060b542b18e0a85ab153470c42cd86020b342b18e08859b153470b42b985fe0ae42b18e068573153470a42b5856a0b9413f8d1b05ad0ad60af8d4685670acc17082d5059a3462159c15f1a890a4615c85290a8a0ad414882b30aa119167bf85351f01190e52987330ffa176a31fcf0b087e3c221dcc3b9165d07be59d8b39066a08a448d81ef06110ade2b08577056d041e11881630252041a2accee11dc612fc2ac457d967a2b742be463d845a190c31e463b845a192c31e4087845a022c0434639966e225c2534637966e2c24253450d845a14321eac23107a911b6116846c8c6b08dc4f08a4e8a9f28e459743b5845a0ed219ccaf515ee0ce459a452b96862b7c5288aca89c71f5c0ec8cf319e21c342b280f6847714ac11d84e306de153a319c3e9174e0faa318c06300e20f9a0a4c23509be04940dd8115029118be0c58b7b031900264508009154a28f458e455f96862edc2af43ab87562cea1cdc39b166d02fe11980be8c5b1efc599462b8f8a2cca314c8351669189e4198b348c4b1f0459946238f862cca310c0011179187e11d8ab88c3b29dc59f4603800a23e2300c93b167517fe42e8b368bfb216459b45fb93622cf22fcc9ad1679029e05280a6857b000415e45f7935e2cf22f9c91d167117c648d8b388bd7251459d45e992862cea2f3c93d1675179649f8b3a895f12bc59f45e38462041a2f0c2350ecd177e1168086867b))) (q (q (ReplayFast.packedGroup 6 0x235e44c8f4291ab055445948d390de2a5412b48cf8a02134a463c5330995230629984d2917f1ac435782248d97026436548b9966e1ac445c48bd8236170a217c18f005210ba45cc10b020622e459b48b7916e2cfa459c519116522ee3f48003044d229e4538b36917321ac38d85fc916f18745f385d2916b000c2018226916701140c4430796720c4c18348b18256132a457c07f099d08661458218915b056c282437786ee2d32455cb370ff621ac2d748a98526086205cc0b501722d32046c76b011921c64388b36914f2244363487191221b220e9c11b031905e64358871031505360a681d302f120b673d8b3b1d363a743c1c55b1cce195a2f9c5810b1e172a0b3c5f302ce07ec11445778d4a15da350c0e700d203a20f0cd751aee07640f0822680fb062403e818a8d2304c426746458c3216c219dc0b3044d015602a833b167517be66f825a86cf1a9c3b986150bdd02363558366810b023404281b083672ccc09281bb0365183e11a82288ac72cf430785f885a72cdc3508b090b5d0a463c18d610522332c2b18b33081e204c169427f8f06358c5998d4f038609fc6b58d7e88431914210463f8c7e1a42180c82d0c7e0c02294c6450a510f0631f83c08ccf1e0c3334549854a152215cc783054a0a4415c8e8685c30a9417046098f060a443048de685cb0a94172467d854a19f215ac783056922963c1827e82bf0a443c1815e84f71e0c13d42d78f060a9414882d68c9f1e0c148864e8a471e0c148852285fb0a443c182a505fa3ab2451c2910f06158a450c2910f0618246f0489f8f060a4416942cb8f060a44165425b8f060a4412d42dd8f060a4416e8dba8cd7002c335453b8f060a94148853a8d6b191435a43d38c8a0f4a2a2c6450a891a5e41686968d2720b434943038c7e0c0a28fc63f1e0e147a44dc82d1e6522664168f34911b04b42f1488784460a3c17a83e280530624014818e8aa7154c59b4883967a089443b88c308b921fe5c7850490fb10346e940ed81da2d84075487b8bf22fec2fb487792f225ec11243819d220e047494861887a00ec073485f9b8a09b46e3440587fa10145a6431b862a0c6c111485d9686201457a85c68e7f1cfc2c488051669216e679870719e1216659a8589025e090242bcb37100a2cdc20e889317da215a429cb33112e18aa428cf631e963d3a427cf590fd23d6a425ca2f13f9212604c845c908703a45b480ec907f2d0428c81510a0920f60488251044120e608c8838907704bc0da4839808a14740c94837966e13a42e286a7074d20d673e8b3b1d3e3a84419c5731d0a39947374831849619741dd8826905f23ec47f822485f72cfc56e88c908b5002e3c182fb001635840e1400b856a002a416cb411e5a120c79747839a26046c68a46458c8a2d02152c2a5167918fe31f87831671209e7dd82c4904b1a9433785b89037018c02c80ea902716946a7481185ee1ff629884ca8fe300e4288804f8232062201ac04f006a00ca3f4ca8d151608a23f3c3b914620fb23a0c741167d1f9617b845507d91f8e01c80328f9f16ec0ab85b48f972bd42c583ec8c1f2f5c1f8448f965e08a4307848e8dff2cbc37f86690b751f2601a804d00650ed633783b4889b2a6c2268b3e83ef161c0fb85d08f8b0bcc15e458d807a00ca0d7c1af0b191c2e234837e8e131c2c3848b4e8f872ccc3e4874b0c551f0626584d305de1efe04082268f7b2ccc3e4874b05451dfe09882a2893f1dfc2f9409f86e2089a044c09f011106760bf819d0b650ace3e48228830b06140bd85b284d737144228dc684b709ac12d82b2860b127c2694291860a011c14847bb866a1d723dbce9b0c6339bc742402781d6039c3188027044d1ed67ac8a8d1eb5070e6ba81c31aed1ece77084091dc51ec601f87388f5f162417b83e317720fba3d6c4cf174a134a3d5cf3f1e9d1ea604884688f4f35d43ef8d768f4b366c6d147a3833a210c1c88635169d1e866e288491b8d114e77084531dc51e7e08c84b48f3b189c0d785548f2b2ccc59a874b077a07142c6419587e2065422e478f85ea132a3c4c8c30c4115062a08b328af315e426d84ce8f0f35d43eb8d768f0b000411147839e121b8478542a59c560a94716476389b61d8a3c0c0a507c51dfe5e685f08efb2cec1dc85e50eeb18645974345868a1944073476f99e633c43b6c0f701fa089a2efc5db04490c5e114831711ba272a0b9ced91ddd05860b981610c55022604485de8ecf014c0a747659e863d447b0476389b22d323b0c04707511d7e6d18db88ebb161c5fd85ce8eb719242dc452d89b214b42694759965e28e459786750c3216d23abc45b036e174a3aac5b717ba16c20b3c5d102ce17ca3a9cb3d11a22bac22e45778ce216e2250c57709411d4659e8aeb0b210fce43583f28e9f030406182228e8b0a9459e474396721464022833c848b090c5c182448283089439381408e831cec54685c28e7f15fc2c585c68727132c1f18131014a0e4a39cc18b16fa064239bc09d0dda062a39ac10101fe2d32397c77b02b20b3a395c2cf17da17fa394c51902321ca40ae81888e53146408c82c70e4a0622123c5ed0281048e59a824f0246091a393c7790eee0892392c15504451c8e05285b48e432ccc55187cf0c59141e30085e503e2141a38dc7730ee208922f7c5ef02811c6623a84730445) (ReplayFast.packedGroup 6 0x3e942c58fa688c336fc0fb426d866a118459d8531064a0bdc22a835e84bf210412f8b3484d309b41348226900f362c0f68d8c83eb2cd46d88dbd10f907b60fa8b37100e07b459a436b9d220dac74944b7896e2e042594a0f88ae1612506c6e11671282e0168226940f225c41b404380860c1a501c8d71ea12426483890904491c960ae872483bf19542a440419672089c02081de8603196c18043eb87d62dc41f64a019b3610346d188e493ff04644fcc28b107927de5d7843493e333cc67887170e2a2d3a4f6c5a11681041e088810693c317bc06349df9b4a36e43ac49dd8fb23a223cfcb3f0a221e7a4edc22301460f8a3fbc7f70ff208924eccb3d140a0fc24ebc0990bf1274608d811908b5183e20189e50c1d273e01f8023030d273659b886d0b5d271e59b87fb0b5d131674884c51d25270e1668dcf1bc92706748887f1d2517c62f88046859b1a5c16645498d2e152216ac69705a919ee34b867a84e31a5c13842d78d2e0b5a17ec69705f926e6213842d07c526ce09884cc87cf162405083e68c1f183c11342e785ce0af2283cb3b1466141a4d8c74d0c851f9e1dc87e700ce23a24d7cb370eee18e23b2c6971b5219cc6de82710f4a1d924d6cb4108de26ae288850489af04bc26b49a982621d344638b3280cf0fb403383e28aff15fc2c585ca8a4f3a2c29348279d823b6c34789030d321ad41258827077619742a28f611ea2235c1818eef0d9a269e2b78ecc8f4b374c0fb85710f4926965a18805160e2bcc2df49a389de13c4113448389062d024d0c613048d244e59986111225246659989091231267e5998619112e06aa4acce9112b23a4a3acc40d1b9d02a627880a88a371d6444e8b2e87e7146c2268b3881971fbc59b889110e22f941f9409f9d223a4c065809e8c4718ac31180550a6a0d524cdc86710ea2d3a035c06b0485266630887cd0c5922ee36a8a050e8502a627788ba80bf017c05449978ffa14c44cac07b09a9264e33885b4931b2cdc40289608ed3041408b87690e621d344bb498b94a60f52129c12f118d0936129824d169922be09388ae930b0a4c2e2488b90ca222c2e249819d22118474946979be60a4c6f8427b8d2e09ec4be8d6a84f709ec6c1497d9aea35dc6b18b931ac11a7e75483a31d4d091e34f824692ef1b6c2ef470d8e1a1c4c11449718d2a2cba4b5c1e7090222324b2cb95042d258e023828b0321258659b88910ef60b3a174c2e90579175e59f861d17fa175a47ac6a30d4e089210ec1c1037a2d32034c06911ea087405f495f84ba14f417b8bbd0999256e6a7860b1afe36040e18d610a95255e2fb875d087f10fc59c4955822607640c748638d2a218a4a4c3c1128b3bac776856f1d9a196a02ac055165d24fe4b9893e928737141348dc692832cfc49fcadd0d25226644982ce8cf3169c5a046738cf219cc6e28dc71b7a36c45cc8dae908f2cfc56f845a8f4728144b989fc801f0034007828f05e211541f14693968616f45fb85c08c7f211c3d142ff8c7e0bfa28fc51f05fd0b8628f8692859b0b3417042b5856a360a34bc27b1b090bfe44c869685cb22647a242a585ca0a9417f8e788fbb0b9473a47d985ca39ca2a0cb3d08a61f743ec85588a7f14fc59d8aa70a811ab63568b2e90730a2c41c491d88aa0c4421a477d88aa1df236cc9830db1236e3fc86490dc51af635e8b408adb15b459c4323864624722bbc9810aed21fe4a984c512b2183a43dcf591eb6142446d475d90f62cf2395c87f1681144e3ae8b3888e711cc1ce82f50a25198e3958b36812f025c05884cc8c831fe433186410dc50d0e1a18b38855b026415642a78e8a0a9a16cc745164a0b62305c6670c151c0659f8add0e0124f657185be92772bd42df493988fe24b62408222924f1fec2de45f58bea17c2491cadd1685173636d85cc923f234459c491d88fe1f12181cf010605246e30c844a9233185c28349158e9a245248bc96d1685245639985da92271f34312490582d2055c31549038c7e1a4a480c7e10c3d186e165889f081e070c6b0405580aa186c599421d80b2019410e48f981220b0244dceeb0783226c77e83c091ef2a147ad4245848a2cd247ac06d00e60872034c06900de0872159c7cd056523ce40188010449214600c80170edd1ace79c8f3f1ea61acc35a824b104e0eec32e88510a890e164498b2e86f33a441bc8e9286eb3a4c7488375070a198659d855b16710e267488bb11d250de61c4837916750c06330830091e32cdc3b588ef91221712476cb410a3223b2214c905085123b6282883f0ef62cca2f2cb3b146618642f24869966e222443485fe91d72cbc51985b486532cdc1678be10b890c76194831d1676240459c40fb8ec603d407d846891d302bc11348e7966a36bc2b888e59b72373a471c53309a22e9c46047658cfa37a434282d5078e0b943448e730c7e3a243498e9f0d323acc35a8ec504963b644138eef07763c0432e83030a8a22643b245278a4e20d229bc5371665238601f81bf0325115e12784568b0f011414580e48137132c04d84d28abf2d0c2c081eb0abd157659b8b09044a0e9c35782ce83ef37542ae8daf1b7105862c381f702c208a21dbc3b7165d237623f86f284d709ac3d0822891b713b45a641df9672143c18341db83b6077c5a64593813a164c11348d99dde3d847808f510606)) (q (ReplayFast.packedGroup 6 0x29d2595cd9b1b46192c57e4b259db63bba0eecd7503ba35da2afc54d156e291c2ad8e7d0cad11c623885610abd1abe3578b2493b3366c29181df0fd222822fdca0513b22f642fd4a279b8a371c1378a269653353c0ef88a10f422ae655c8d7494fb3d640548f5a948335d43eb8d768ed33b0453e467b824220243b442a58cf60a92138c271054919f633d867c85a309c433e424b84960b42343ca410d0d2c4e5208ec6948b290476242b5856a291213dc27b14890b566f582d494873604521469f80161a7a48cc9191675188e15186228fcf28c43f3489991322cda568cb13166d299e5338b369493292459e44a7894e2cda52bca57166d29b601f80fd01dd26863bc89a0877f146459c83f30a220efc1d4493f927e2d0a440c293110129562418a5492eb2b4459b47f392ea1fca06bc0d71679032e0658b3686cf23fc1b3405780aa015a158c11b0561182630488e693bf29b459e469793be239a32ac8d70d2d152632a8548964f05f419a4b25940a212a585ccf319e22c2c3b74abd9db229ca0a5c14b0dd12286450854894fb3bbc76a8abc94e7240c7778a728c1329f44ef42cd8c120b32591c40f0c951956327840d0ca92c86309844a963f011c0c4418d831e2d840c6427f84fe290a58ec4550f5d256e4ad8a42948f3a745234ad18d2a224c5684487808a121c07482830b892c6e3508226963322441944a7d961a373a1a3c43d068d1f162c482f708aa1f1419089da8ea71d4c53e4b1785de089a58ac3350bc92bae2078aeb1aed19966798cf10cca1dba0edc1db044d2c4e3f7889991ea2262588c66f11b52c3e5718b42961b15c46d84aeb9a9e2baa580cb010a912c2e002870c96071ce40c8811b08b51d663ac8b34894f224c2534a69837a29a2172c2e51ea12c065538654900f3a447498959100d2ad66a78b331ac6070c55a482d948e0e244164aff9d0a2ada080ccf3020233c21c2c3850d5a03141674afd91ce10346e74afb8d5a09f41674af79dc23b8c578c3ff080e2d32510c045144103e607c80fa81db1d8c07d843701d92bae207861b09c635d2573c03f03212b4e59c8045087a2b4c5674ae59bd20b52570cf5913463d6a569c70f06352b463f7886d0bfd183e204860e959f2ce40228926959b01dc2674acb94823b1c3664ac99afe290a563c7a704d5276e14789da958b1c0c4d146cd9e723b3476c868f12062cfc76086cd1daa0c0c79c86b311ae3d647ad87b50d2e13c41da889a957b0c0c77588d707821a5a3e2c2f7051e1f144ed4ab98aca35da3f9c6490fe52ade74d8a468fff2d0c57187ff0b79199611a870c8c7b199431e4ab58a96103a412c047008a17423f9c7f310492ace7708ee31496101c1ff81da9563200c08f4241972a0902557c40f1b492ab644b891a954f103c3264aa180f6090a54ec8e71b9e103c42f81e08b2f3b8477187b30c1d0eee2cb83ba9383195c4e08658953739c4742460f93d2183a54bc64d03bd29fe74d8a7d948e3b021b8ce9106e23a4a524cadd149129ee0b4800504d528d66ba8d7703c208cc3eb48e79b4a36bc4738db9146929e66f282cc94ef103c6d28db886770fb4033833a94eb3b6434786cd120629ce1818a718d32235c7a88f610a8a20c23dec1bf005618ba02dc05500b50bc617882bc8f532ccc44887bc81db210c01f87a901d91c467ac87111eb526664cc8b3294db3b0c76a89451d6d29a6144818a806700ec0194a6791ea295a532c22514bf19c446d4a57912e154c5f884e8949f15cc7324a4d8cae1962493cb39087a0cf20e2c1c5167d097e5a18ae3124d048e6e2825f1b8d01e609180788bc704442f147b78e9a176a25bc4b7167d1bfe6b086ff16651d4e73e8b3b1672399c2b987b68dff228c37f40d78ca21d4a06ac0d701a9292e3d98227116b3b842018ee28dff103c409861a891f1bfc24740d581aa06221dacee11dc61ecc45a8452823f191c1da4109823e0422524c8d108b91f5e3eb87df04512106086896a8b03163c2c085c082d337141348dc682af055c0b4862c8bdf049c2ee41c5823217ba0d7c1c5035d209e3eb818e8bd72ccc30c84c086132cec1848bd10bd5201e4a982288ecb1c1c157465d8cba0eea2f7c4a115ba12ba063c0c70bdd1ace42088268d3f1a7c42087648c37201c063861a8d2f21043594291818e201c14846598d3e196215cc807018e1a5c15c4609818e201c30446878d3e1a1a1e3c69f078d057e063815e8c9f031c403864e8a47031c40385229147031c45148a1818e201c450489f818e201c44f42cb818e0b2a12dc0c704b5103e403840e85bb201c06382dc8cd7201c335400b900e002c6cc8dac8a771a7c40380c70d2e14ea125c84104950eee42083ba948f1a7c7584a45900e365a521c8071b29290634f8eb2850b0a140de818e8ea728643a943f587ea16ea51fc1bb032528ee08785e285fb2ce421e874285af201c34f80c705ae196443e82fc906321041e988308fd310346d74711934608cc3f44459966a049c59a824f08b21c441214a359ba2366c326401f803e0d82515cadd167928a64d184cc84a7162412948478e66211a513c2651699194e32982cc944b2d0c56f892694470ee451883e4944314740c44a1f965e28cc3224a1d80e200bc4744a15810201fc0c8450782fa141a508c8d113b1042608485e290fb39ec1c48e7c9083) (ReplayFast.packedGroup 6 0xa3a4c5c5a112422cd45a188051352262c59f85391355262e17b8b4315ba262c349867914a222624d4c539166a26a44d5486390e6218a4d4c5a11686300c4028921167e0bdc4c58b2f12f2201433c88989317262c529857f13512c7e59f8a990e62294c1c1493b9686201449d48c1825e230256dc0ad15b52bf6049892c84af285c12b44e789da139c5a64ad38d5628c45694adb812a1332569c4290f4524f65a187fb127929ce73785271d16291433f8ed90d0e1a3c53948a992ca22a2565c15113592af63a7843484af2c1456d8256956321cc34a839a935705444d54a65892e1352186c30d14c9058e0b58162893f127c59c4a9d83862b22538cf690a89277e09288c086f3399459c8ab70abe0de45ac48f791ee3d62034c09100d119567618f3913be3b541e08ef106060b8432a47f7852621cc07345fd90d61fdc2fe48e59b46239453c4a61956e080a146c8930519058e0b182228dcb014c37249598ff621ac4a9c5fd17c61712340c153034221da0a5cb3915a601140a5426b9cf62cec34286811d223a4c4ac8e8912a61f6413589919b9e0b52494c9911dc63adc1c549218b522d0248fc689148a2af248ac807156d209e3ec8afc8e931d2439689768f63011421e80e88f433b547388b5e8c4f19d4313448f965e224c2474437886e113c4fb45358a6a2d02063c0c70a662d023cace9f0d0d0e2e79c868912062cfc73785271d0a080c5228ab71db23a4474989591dde0e2c181871114e11e0e55a869714f11da60ef857113b11a7e73885271d0a1a1c34f8a748c07276432786028d3f2adc3c18a468c77156c73346038ae2077a2eec91f0ba10c8614588b285e30c84178453f967639ec2ad8a4c818f031c2d08b4088931e8442f8ab884c309840ea85dc818f031c59d85311681031e59984491686031c4bd89790e4e2cd4402853f1682169c2d48b2f0bc32ccc30c84c1113115b621b876289ff04d422944fd92f621dc36d891489ef10f448e4449966e169c5a042039e72291476c868d12061da20e2c55f0d6506be59d8e7d0ae62bfa063c0c7166a2d045988bc1035e16a45a041af89ee2d0c57a81af100a03642df41af9682169c59b40d995ba0712063cb3516822cc47b484f70a0213f406c8f931d9a353c4528d611ad636bc13d80c7167e3cec2d389eb0b3616a46ed8f4b0a6211241d68b3b1cf6156c0d78ef70516046475b87b11166399434f8a430a96337c12d41af96822d842d48531167627ac27f88bb11fa0fe4597404f8516013a063cb3516822cc45a18b61100a3da427b850109fe3e4c29a8add134a3d2c2988b3b1cf616a434985bf14a629440d780c7040623d4597420393d6156c6a788a51ac235ac50c8ccb13c2152c5218b351b5e09ec6d48dbd0f4a002c33985a71bb62b9415286850b520a2c77b8aef14a2201459988910b5e0b3c393822d0c7a080c21580c3165e337c16288dd044619bc58886190d2e043437485b71b361e5453c818f11660334233826d0fba1f847328cf11d6e2a3c744861f1cde2ca41e38e9f14ba157c5654203966a201431e89eb1432286c1458aef11a22ccc4488b2f0cde18642dc85b70c7616d43ca899d08ce1cd407580e704da2a3c38680470a262a044948602818f2d045988b4316c22cd456e85a90d26294452980c711ea2cba063cd4f114a09ec0058b3516662d045988b4309fe2d8440285311676169c4f585a915ba1a4c2df85350a0213dc0d7856d1b36369c3398daf1b7a23447c98f691e9639ec424828b1dee29442ad8ddb112235846b585af059e1c9c063863d0a96290c6d187a51b722b9454e82a514f21a143ee8e891d3e1a1c1018ab1165d080e2f0842b165e237433786190e9e16dc2da8795021a1ba40e7820304da22cc02386cb0ba9209621c82268d972a545a545e185161cd47328e6f1d0a2adc58985e10d9a3ada2f0c28b14c6046458f83a88adb294452988050ada2c44597456d8e4e226459741af9686201456e85a90d26294452989eb11a2169c5998891083e10b421988bb16b623f445f88dd0e4e0a543d1822d0c7a1b2c5b1873501ce00e42b68825044609b44908a5914c204343a581af104e17825b1c64714912d865a085a7166d1dd63ba88ea96bf3a1453f4b5d94962acc01f818689631b6c34942b18c0e170c25882b096b72d0c4028891161224fc4538a5314a21572575cb0510de1712162cb2f19be2baa125c24b05892c9e5978897167623f459786ab1466179430c8b268f63292c55987b096b3289c0ef4ab195621c9a1a3c519068d2c363298b0d05992d5e30c817c8c2f225c3bb872711ea264a1a3c045068d091e30b824682cf06540b383f096ab06bc31441db8806076a1fcc6ab07f1141e59d8b33165e225c519850696432ccc44b8b2096a71f747444b51807e18ba5a5ca8f07292d26145890d13a222ca2efc7270bbd21060f98228800f001c5a746e782aa2102198c30f06621b9a4f5cb3906320bf214fc29f13d50b4e59b87fb10da0b4a5a3c64708b9055e0ab82288fab33cc3868cf08fa71f4c3ea8b4e965319340ef885f165102de05b8b4c968b096c2a54afd9d122b1e74f8a44953b2bf454e8dcf081e00145634735808a10f407343ff99e61cd467841db88120ffc0ed4b318b422d024a4c65f12912a8659a8b2d08ae2a841134b2d81660bac1f24a759626)))) (q (q (ReplayFast.packedGroup 6 0x2ce47328835090613e45b5857f0f96019c05782270dda21e241acd4f114a09ec00581c30c162b246d486731bb60b4459f8b3b00a225b417b8f4b12e63bdc4bd8c030b5636bc6de87a515ca1f6441a8a790d2e2ad42d681a90db615fc2654879824a063403f84cc906b3a2433f83c71e722cfc7668e6f106a3a1452286cd156e3a4c4b48597103f1c445394749890211fc3a7448f8dce0b543a7440b965e21a42478879145a102a2edc9751b3513f61ee896d074625cc7a5838b077210dc0a88b3f0a663bdc601855b11a20e0c2eb8e9f0d0e12f455b8e851cde39945a489110c5e17a40de82f909ce133225ecb130d9a3ada1c5cef713ee10f475b8b391cca0f1c2ad8e6f1d3e3a145228ab70d99080e1358d4f114a09ec00581c312f625e401387271ac635ac5648da90ce62d040a88b711e722cfc7a585a71bb625cc2d08f931ed224844b68ecd07462cbc66f825b156a3694595860911ce36fc0fb828b12ea1bac3738ae519960a9416e8cf319e2214407e871315c2165c101841705aa088c115803910ee1b6c07381a104260f740c442d585ea11fc12942039dee27dc21e8eb7167239942ad87d90d0a3a241e38e9f123d009e5978b4104d62dc42d38921100a224c4a9832919be353c452827b0016070c4f0860b159236a4339897316822cfc4bc85a71132294c5b58af315de25b4601857f052625ec0828749074610dc6ed8ef7040615c4321873309fa04c44148d63156a36bc6d288e71b7a07dc53c82d50fba0a94744867f07ba3ce47a58b410296332c5a081510386353c29985a11f26167c5d7859b1ed23b3428284851616193c0ef869f1eb221ec25e81bd050a062c109803f004e105c19d42038afe0a4c5a081510a66167c2cd8203087a011428c862f04ea1a840de86ed0bb60bbc1c542039a9e229413d81c3199627843058ac91b52366c6d18dbf03ee002c3398b410b4e376c57282a5052616847c9859f0b363da47668b391cca156c3ec86851d123a7c343881f07e612141da8b0b0c362cac53c8e6f1d0a2adc1018eb6903f353c452827b038627843058ac91b52366c6d18dbf03ee002c33985a71bb62b941528b390ab61a1473287d91d123a7c3438b3f11a20a4c79c89d10ba6207c0a881c31a9e14cc7a5804712c606240de81bb09f2139c43d88e309aa29d40cc82ef156e358c3b78e85059a39ba40fc3a9131e3b8c75b8203156e3a147378a791656186c67987d51502119a22dc5890dd61b9c44343dd8a320fcc1c18b38829714cc177809b15b6133427c814b09de175a1c5c2bb136509ae5a085a7124225e44bd871b165e25646cd866b12e625b45a08805124225e44bd871b06e62dc459f8f4b0b4e376c2d08f931ed23bdc7668c031132254c58f83dd0e62294c33d886710ea2ce47338b6b1ac62784414881f15e6199c6d78dc704f635ac33b8da7153a0b446de8da30f4a36e45728dcf04d61f6453c8e6f0a4e1a1c1c58e7b12522cea1c5c45b152215641c58eb696e32d042998baf15952c663938b1896df3d845b6c5450fe12dae2d485a109711fe63fc85b895e32ccc0da809b0dd9279e37586e70dbd25ae375896b0dbd060e0df803f160505ee0bd81830eb9001e4f18af113ce001a2fac94d0be92c3637588309143148c58640df9b62228206ec0dd01be06225b4cb3f08de11a43cf4b318d46198a418c5a3166114fe732853e8fe32484418435796760d5c5d6835c8fd320142e347398e7201f4505465385161fc2207cd9b166a36c42068a96859b27843338d6b1592152c2078b2b1b36148c16687e90ca52d9635680c507352d8e4a18b0a86e70c941b94b6188d20bb426a4b5f8e3625625adc45500a2014c147833a96532d0c56e8a3e958b0d9c112437386e611bc5624219823208621b6c36d144d2b161b9853913550db61b6826e947f1b6c2de46c181221b0249fc12f16691b9621e874f12390dce1b98b2e8cf30e9c2de437782a21464022828b022628fa1b9c67909062cfc2d08373124210f41bb8b35090211fc3724377927e0dda4c5c81b11f201c41f24679967e0dcc2d086790b562cd2178c39d05e119e621e8b4312420ddc355867910ad0dde5a185a706ee215c1d186ad123924b614587348b1f0f1c3444373965e16845a18373167e2b74490892d090616f40f68b3911a222dc2e08693166a163c2818b350dd614e4562848108fe088c3a78034925b0dcc2d08b3f1242169c1bb85ab16690dde5a1885716521a9c2584373967216845a18b1f1242262c4bc83a310ee169c47a822b10ae2cd437585ab064624b2137cdc51b8e09bc0b4826506e60dda12bc87504ad22a614988a88e2b33cc38a8cf095fb0bb4113498b864a262c5974ac5966a0bdc0978ac50999262e57e846f13152bf64c585a112422d6c0498b350dd6058c241874516862cfc56e88b70a72162417b8481025e2bf4372874f099a2b6c1158035167213c41138b1f0e0621dc0f685bc96b7115444985a1168620144c5848308de2cfc56e89210b7a24fc4bd897907461c6c2d38afb113210d458f84a280d3115c0348226931716ac4c54b599dee1aca083c1e7020d2d2e04880be9663088c24581068dcb1bac372822296531a8c42b498b965e262c33c85390ee616845a1877110ee2cd449088570d4612c459f89aa89632d0c56e84b09317262c59749a98256) (q (ReplayFast.packedGroup 6 0x2c33982d116720fcc4b682f712e6115477b8ecd074625e44bd8c03100a00443d980670afe1b6c52988ff02961c9c0a28ab50a26239c4a68a791d6e207a042c085002a006c05c8e651bb60dcc0e18d4f0c162b24452827b1b5236f43d28ae50fb2002c33982d112f225ec4028a53032e29e40a586970e4e2ad205cc57f033902165a08533004e39ec1b98baf016620fc73285a71bb6070c6a789e10c162b24452827b1b5225b42d58daf1b7a1e9457287d9001619cc1688acb167e2ce446881510b320fcc79c82f708aa39f47a585a11f26167c2cd8f6912420e8c60188050dda02141f98973074625e44bd8c03100a1c9c44883850b8a0b3c4fb829308860efc02381430db62c0a042cab511ce29e40cb8b6b0afe174c3e584451022265c27689a302562d6c0c18361010a02e20cec33b0889065e59c83f31cca25b44b984551dee3b344bc897b100a1b6c52988ff029605141df8513131e253c7718eb706c229cc0288ae08297226459740b39682009c73d83731a9e229413d800b0386052c66589e10c162b246d4867312e62ebc3b3853315963ce40a88e7d071225b417b84551e96169c6ed85a11f263da44908ef71d9a0e8c4bc897b1806201424184f9090211fc5b5857f0dca276c3e58067167239946d78eb705a236f45978cdf0f4a2b943ec8683078e065c6a788a504f6002c0e1860b159236a433982d105ee3d2c00a88b5016602bc57084cd06c229cc0d48782832f1bb40c6811b032e1c9c3db8898832f070c6a789e10c162b24452827b1b5236bc6de87a515ca1f646b18ab511ce29e47378527148a1b342af828b0c0612143b7414b9682009c73d837302a225b417b84551cfa14cc2cf8baf0b36169c49083a312f225ec60188051632052c24184f916d615fc3e5806707c602940ce8971032d06760ce80b3015e10041fd84cd06c20874098812f00aa069411d8b2f169a224c34a841d077a16dc14982650ec9052e5a0853315962cfc0a8896d05ee11541d1897b180620fc0a5859916720fcc46885ed10ee1b6c118857f07ba174c0338445132e068427786ed16b60ca414d83b0833b089c02887bd06c1065e0a885330a6e0a6c2ff82930909052e5a08151107e166459c8a19077d01364f086671ad62b246d282dd0c120b32013cb410a6625cc2d08f930b3e2ebc2cd85a71ed2248477b896d074625e44bd8c03100a0dac5a085330b4e376c4b985a11f262ebc7b489211dee25b4766897912f620145b8826b1a9e070c452827b0016009c35683850e4e2cbc66f8d63083a096c6b58ab5159236946d48dbf03ee19cc57282a5009a123c473404d94f21f7474487490cfe20fc59c8e650ab63a7c3438e6f15fe337c59786ad03863ce459f8f4b1bb62c4c53a8ed91eb23d6c3da88f70d1e19542788a8b1512196458586570816332c3b4864f091e36ba013c26b12f225ec0138727009a2ad466f825a809b2d042d38ddb040629e41358d4f114a09ec00581c312f625e401387271ac635ac5648da90ce605445b88b3f0a6625cc2d08f93175e3da44908ef712da3b346d28dbf03ee2b9415287dd1d1219fc02684830db620fc2cc8145167239941df855b1cde263c74f8e851dc63adc1e38a60809b25b44b983a312422d047b485a11f263d2c5b885a71bb6080c53c826b1a9e229413d81c312f625e401387271ac635ac5648da91b4a36fc0fb8ae50fba3a240058673054a19fc1c58b2f11260ee40a88b3f0a662ebc60181b712da25cc4908b4107463da42d08f931e962dc42d38ddb040629e41358d4f114a09ec0e1897b12f2009c3938d631ad62b246d48da51b7e07dc57287dd1d12002c33982a50cfe0e2c5978371168209ac4bd802702a22dc459f8baf0456053c01c88770db606841ee804d032e18ba026c97316822ebc1358b7112f62cfc11586db004e21dc0d08b2f112625b44908805180615fc0a7805500721d9c1d18f690b423e4c7a585a71bb6080c53c8d4f114a09ec0e189790e4e358c6b58ac91b5236946df81f715ca1f74744800b0ce60a9433f838b0772167c2cd8ef7009a067427e8e6705fa39bc3a285271d0a187434381c9122a12f2026c97316822ebc1358b7112f62cfc11586db004e21dc0d083dd165e224c4b68921100a300c2bf8b6b029e015402680390ece0e8c7b485a11f263d2c2d38ddb040629e46a788a504f6070c4bc87271ac635ac5648da91b4a36fc0fb8ae50fba3a240058673054a19fc1c584170b3e166c77b8dc7029619a44158daf09fa2ce4733833f1cde149c7428687097a2adc5238e930cae21fc0ef80910c9a176c496414b8772105c1cc828b090a052c58d4371882e10dc0a88f390b3e166c77b84f9090211fc1118371008a2ce4732855b1cde3a7c7428687156e12f21b8c9731dee25b476686eb1b5e376c317870f037a07044ba887b144e366c54b869e836f20fc2cc8b3907e60f7446885d303421a040db887711ea18540a2817d0f750dae59d845505ee0dcc140835f00a22cbc66f8acb02a2096c41a8b4116760dcc6a788a504f6002c0e18cdf04b6182c5648da90ce62cbc2998acb1e96376c7b483850e921c9c41f85ab1ac62ad47328daf11ce36941688dbd14f207dc7378ae51d0a1f64744867f0a4e1a1c43c8ab706ea0dc41b583790cca193c32685db199521e658986cd1d6d20d64fb843d1d6e) (ReplayFast.packedGroup 6 0xeb47a584a9092e3cec2688531167639ec2ad8e850d0a1a1c55b8f69124210cc5ac498f842e04624c4c5350a620b9c59d498785ea0244237878f099e14bc24d80f9092e085c05f828708091e063248b288eb720c441185890dce03145978b330182030c147822300020bd459e8b370ff6225c3568921084a1e942d687770e4e0c3443b87810eb520c606080c305aa20c2411c5a11685189631688230c4925de6de8dd292eb1a3c19d496f95062a1c5a748858dfe2a5a2a3c547110925a659d8e7b0ab62bfa4accd751aee1f6c3f08b4e8bb3176459f42cd9ac62ccc6a782cc8b9720142e545d9823622f460385d8837301440df81b88f3b2cd444986750f391c1607e80e4825304a438247558eaa2cba166c1c30599246e08c8a208a0f2cec59986190a0d0b9e48d8b3281f72ccc0df80fa85870b0c173488d822222320abc99f02ad213659788970d561dd231cc225105e091a091cd771aea37146e38123109a15920b7c17d0b6205bc114455f930e262459b871b0abd163609384d28aef278455a433d96be2cda01ecb39067a2cfc01e81e703d20c3c41a8b328ac311bc2cc433d867a25cc59e433d867a07ac59b8b0903da16f456e8b3c882b3d4434e8b6e869b143c1a643419ac60ad40e48da908c207d46d2885715690cf601e8b331672079c0f4830f09060b720d0cb33025e14cc16a80a102c60d02047c483082900f620f8b37161207b431c876b1672146435585af052616b44d783650ef6079c0f4830f03d610cc047803d0ac2062419e86a102321d1459f8b3d165228243238add08b9023e0f381e9084e10cc2168b39166e2c240f686390a321aac3bd830f0446000417e8b3d0b1211fc28285311676237404781a10aee0264323892c84cb2cfc16382648ac32ce401e85610b26062a26cc52509b2134227ac3b9146627da0c2c4f5030a13ca2aacb2f14720a3218fc15d063e16320bfc62902fe15524a9cb2f0d5628cc0be494d929a2d024a7c74513d525364bc897b0b52169c59b87fb10d61c6c3dd8b2e8cdb020450545218cda274c4e540b7805e02c429080b6868707b43dd40bb8d4216741a140b7817602da1c7c38f167524ee09282269253054419048e791ce2d0a48fc6db144924565a18979165123ae5a1896d1651239e36d8adf0bd922e611185a3147521b65a1897316511c2e237870a87572cec51c83aa8f1317e42b1809901cd091641787888483018c122423f848208fa37ac7fb10da1bd2450c58913b509ce1498273073508ee519823a913f16845a1488b8242045c08d811912ee2cfa444c9af06c920ee59985331075221e34a8b2e90ff1a5459746b9968621dc12f41fb85ee1ae20d8c1b103f521e617b873690cb255c3a2833c8ac300f403e413d827a04ec3ea8b2e856f158415b8b42828308943098140856b0ad46ba827b114a353c5c88d768557011c15542a9808e0aa2430c8a105990cc65d483308d5f25bc357404d913e01321f7c89f07dd217658c8b368c2f185c59742dd85ba2d021bcc379168120fe1928b408beb17d459c48358a662b2a415c959166d0a361468b2e903f2ac459b42478ef2091a1a3c319068d1fa65758b368f7f284459e47bd8a6a2aa22f6cb430b9630142de447b8bda2cda1e4c3c91685095e54f8256820f11ec0834767864e1d9a3ddc953166d11c62388b428f4b248457d478392de297a247c48f03911d9600a801103c11d1e00d801703c11cde2c483e48e5b0114374472b808e039a34fc589088d17ee2fd8b3c8bdf12d42f7818e8d2f222c59b41a187c60294597889703411a3e1af802506a91a06287872a8cf31fa45a146598cf22d0a1aecb3b06ba2d9c1af42bf857e0b9a32aca07166d193e3a3872d0bbd134626a8b8709a118262d38b3689572cbc30986a7095517f63fd8adf0b9517be01487be83630c9459d40fb80a206c207cc0fb01f203cc23441ad85f21332011c1b5004606b22f6c4e917e20b3a2f3c1ed100a1fec23b8b348bb7011459c457f8e9e2184111455f966e2c243fd88b90bf913f65a18b0912fe24ec603885c85031b6c5a141fb9676115414041f383e607ec2f344cb96760ee42318b6706b912f659b86951399123e56485a512b511ae0ac877b166d113659d88fd162910fe4ca84ca878b0f147704341868206d401187c088172cec29882f306a9101e5b0822688030bdc4cb42e9857e0ba21fdcb370ff61b221f7c04d14f10fa6113846913bd0e3e517838e87bb3bb41e0404396721464008801300850ec659b83b10c710ef65a8822683b7101c0ed43b18ef61412101c20301c90e660bc838b82a21cbc59943798a7226aa1bac7fb044a1b6c39985de86e31134282436b966e219444485fe85fb2cdc393863885bb14cc41f426b8516115c03481130435099659f811908d508ee47e87a2840701b402c83e883ef01c403183e88393199c5998d631ad62a720dbcda303ea36fc3d241a980aa186414041a58a22046437681510319068630c88ea833b286c21f41978b120fba0a5c4690287089c22b85ee8173115417b806681672ce402286a10e6d021616188dc804f24844b683a3180620145a08f690b42169c5d78f931e9614cc0138e7d1cf6115417b8acb02a22cfc79c89e1016620fc2d585991b5e02147328ddb06e6070c6a7860b1592229413d8da91b5e36f43d28ae50fb2))) (q (q (ReplayFast.packedGroup 6 0x2c2456947318e62175a422c105111509160908244828323d40a0404d809a2182357c8fd0d5d148e2918b36906b263c5a0480b908a2cca2fac5f5167115862b08b40900714cc4c4422f845e2d022fec5fd16851cbe0f3888c8dc72ba446945b1823a24521fac3f5165d15de02a829b0b61157e4bd880a84e709cc59d411794a6045a2a5c66f10061b8a094c1e70251091e41a8b4082fb23fc123415782fa055a283c507165d04ce47e8a0502660fe21a0c1c9168616845a042c591fa212a0e4c1c90a962d0418c82c51666248450d8b3d13da097a0e4c9210a960b142af834104e2072435683a31402399c27b8b2f167620ac1b3877110ee2cf20e4cb2f19be096c0e4434193f60d022afc5a71681152e5a085a7166d0d062af82708393358c15a81c913c6376c1a08a1084e3358c15a827f13c6376c1388ae50aee282a162ca27166e0b143b5892110562cba162c2c513c2256a162cb411a9e229413d8a27166e1fec6ed89e304e22b945048a0b165e28ec1628ccb124212f2162c921166e1ab459788910a3201143fd847b0e5e17fc374881913c21ab46a7874f058a00042a587271ac219bc3fc8027167928ee5978a3b166e1fec2d484bc94770a2c66589e11a9e0b142a58d611252084c39a4a278b4e2d023acc6730eb1286e24182dc94232b9413847598eb209c2504cda903e9280650082d11bb6169c5a04a019402353c452827b13c627844ad4a01940209ec4f086669403002c5088a09140128466d3867305a2376c2d38b40941b096c3334a0b9b5236942304a019bb60b444f18a0113c22cdc6cd87ef039224844384977966a36c420689769413169c5a0495f825e257a503cb351b5e15c44bb4a019b622cd4005840d0ced278e0058da90ce515b6237856c93bf3ce45378f3a83af2acc0ea81d715ed274e2d08b4085070a4c14187ba936703e41bf41cb83961452291c7770aa5037e29180de8a7f14fc59c471799e61c5c67847698b4e248419442c18582283407540df8ed2037a4a2c963077e06322f7c4af0bdd197e32f894491731c9445c44af815a12ba14cc29b0532198a4d5c74511a227aa4cccb4312da2bd41e449958d562c2411d498f8a2205442cc498d96762ce42ad8e7b1cca1f647448e9f0d0e3b347378e85156e248453a4613965e184c44b8754857b299415e47df9aea35dc3b287110fbe20b60e18b32835f06bc4168ab68eaf1d5c0b349878b422d0a088c2d5022115862998560913b1dec2cc4657956e291c43e865685432cd444e874d05411dd659b841306e62cca352cb2f0d4a19bc3ba480b9016047a2faca190be90e961d2892316791cc659f8731116e2314112494f85f2094a23bc28b08ed244e09384df099d211e49c8810908b26645f4891284fb1ab413e82ce84ab211412a8b3490633b844f18ee29047120c237861c8fe32d0c4b6893c8f1339f459d85450d0a293c3ec441591ae105213ccb3b08aa09e2313caf50c4d17de59e8a4915ba1e2227dcb3d09f617dc3a280d88f13253c22e47819672011428c843d0632027217ecb37074e0bf23adcb331ac2169424b4759836e2b9239cc51907611bfe5568b328d0714942978b4c8cff2b74327c91b167d191637f864c8aaf120c2c585570791178e34782268b230cec26a4579908e2cfa2b6c2ed09ba13422a2c67f0d0621f474445278c8a2cba282c9e10a9513063bb84c087db2d0428c850481571d6453c4095812a02ac1f644979ad62b2208bc105022e0484406864e811b023459b41b5967a0fc40ce87888047008c3e081b4817703a404e80ba8923026422f448f8a6a14cc599876b0c5911063bd89ac881f169c5a043ff8b52169c167438d888215b2148c8c109a2133c098898884e7186451e8aa5071908be0ae89ac83c717e43ae894e838b03a43508738825b2d0c59e8ae30f021642088c6e70445034e59d8a39061a237c062c1e30c0102162c4846f018603140608b3710622ccc145811101a61dac3bd851113ce1b9c08c828f044600a417a808508d210bc26740d38dce031459b8b2f10622ccc44b80c310462d943ad8cdf04b6199c13d800b1ac235ac2478da90ce6366c0db8ddb15ca0a942d08f930b3603042c4846f075a3d2c36f828f044611cc17a88dd1672399426c8b3d1d6e1f6409680c51bb6337c12d8667106235846b5848f04f636a43ad8d9b036e2b9406080c3044611cc73287d90dbe3adc59e8b39051e021446e82f5166e2cbc599889710462d94088800b0ce60a942d08f930d5a11bc1d68f4b0262049c3b782271312134424d8491092e12744548f3b01a60a445958a791cde149c7458a450cfe0f1c11784550d1e16a47b485990476263477b840f038908be59d8e7b0ab63a142d48f69156e08ec5ac412d90221e3c2678579167639ec29a852f09be126c24b849d0ab6267c74483ff11523cec3428e9f164e0ed406983c7148a3bdc345829112062cac34c8a791cde3a1455b8ec11db63bbc18188d71ea23d843f88f690a8904460628b3710622ccc59788970186208c3ad828b19be096c333827b001635846b5848f1b5219cc6cd81b71bb62b9415285a11f26166c060858908de02840488251167a08bc35681e7025a178c08882210ef609ca117c6df051e088c23982f511ba2ce473284d91d6e1f644c38585045e36c45008a791cde149c4c78a4508de) (ReplayFast.packedGroup 6 0x39ec2ad86851ac6353c45286c911163bdc0e18ddb1ed20b747328b3d1d6e035c1e38ccb0a0a2abc2308ae504be14a47428e6f19be0fba2a9c5a11681051e5418b410aa62ce40a88533028e2cf22a9cb41165e16842a98b3c897f0b542c482f70b56120425f4553828a2a0c5a08973132a278459d44dd967e274a14ec151053a087441d44d788de162417784dd09ad144e16587c489971c9c2a9436b91ee126c13b898884bf399459c8b3b1cf6156c413420d94de1fec2d68a610db61ae20a9c22705de16420a3c7fb12e60c6437d83ec828b2cf40a28b410632248459a8a830ff60b7401386fa828b2cf45a08baf16722cd459788931506168449081510a661fec5718a6f13a62cfc01388d104be24f437d852b134a2ca45298aef06e223d4568841d06d6054c0a2814710de1744289851512ce257410683910b862cec39d82f7099605ba541cb410b422d0a4fece6f12d1276e7ac8f5b0f6a13c458546c98d9209fa4b8c6190f8d20c62878560897f11543b389da862b12fc4188314882b151428e83c7082914a67668ed90d1a3d2c79c89030d9a14a455b46b39e7239ec7668e6f0a3a3a1476c86b30d1a2adc48185288deb3ce46798cf110a203f437a45299e722cfc5228a650e2214a218ac7d30a810b1e18a82c68deb1c4c57085298b2e14a228ece7b16762d4c4fe448d92e21bd2163c0450a3a0b1c4934305891a0c1238cc7190f1d29e6049878e840707dc1014a759b7221841578aae94e70e7c1d1869294df25ec58841af9ce23a140d74115808a10f416381150e9e02ea12acdc704aa371204fc01b0032027a532c135026e124a522c0110026027a51bc6eb022127f6563863b043d27865a187fb0df616aa4e9cb410a6611bc41a49b5962208924c4cf591eb623dc4278a890e11261e1748226855f1d1c585425984b20aba4c0cb230ae5195e32b8ec092fb35ac522495f8ff62d0a3e2cdb10f8a2cd24abc9210b4e17fa492c5a116851f7655b87dc900f2d4c419421f9cde087a30ac61506191f1655787c48c8f2abc591421f92b6087a294c699100d0eee1dd8f690a5111ae47d846a8a1b143432389bb1369172651b85c8923f088c3928652922b225c29348e5967e11a44be46c9912e1b246a7860a91c3274c25c48d9966a36c42068b0090672b1c4198988918b1034472480791b22db23e2cdb90ae710344e144159db21a2c7778903060610521e0c573078115b6298856c8f5315bc7668ed48df32cdc3558a568db3068411f46d5923e2d0a120c5330e1501be03782408d03281c6cd81b68cc339bc48a465f82a223822fdc76b0f511536738854c8ae7197c59e44fb8c9a2a9c4288ab889b31be45a144d78a66135a235c8c50db105b60b6846b1665055e597861902ae149a262ca19149112ee28880288493054428c824889373d645448f5a892726044038b390ae62cea04fc09f098a1982074c79501d21a1a1c6c60b0eb6353a15ecb390516011428e80ba849b35844f0421f958e2624074c87d1d09028e59e897b168d010632384fa801f169c4c38b2f01462cdc02086950d5a0bdc298846f144e003c234832508aa007c2cf859b01f2210c143838c81470bdc2378a27001e11a42c4895f102204c45998b37112e0c94298844108aa188c00f80a30056010434a86ad167a1a3c37f8925125607ec2cf859b0dd603e4074819d087a127c3a282f1045e088a051c455064a2cdc02086950d5a0bdc298846f144e003c234801f0926126c2cf859b01f203a4077841b013211bc17885310b322cf419281fb045e036439287c5014625b458e895680830bdc298846f144e003c234832508aa007c59b858912be2ccc2208897102204c4311839b052612ec2c4895f16662cdc44b8531064a11041cd886b0dd60ffc0f682930a621624020832508de0bdc51381fb09b208bc147822305e20af424d821f0b3e166c1268085086d12ee08c802b8a2212ea00fc02b003d01062188b370b12257c59988970a62110431b880f101a17ec29885890d562c2417b846f144e003c234856d122611543478a33121227f436a80410f462cf22fdc9731679065e237853106261a02007cb2f064a11bc17b8a270a6207ec04885a70b5216845a186eb14ca16244af8b33166e225c2208b3d08aa028417b800108e6003c178839d057a195459c896d0e8a126c0cb87af052601cc10b8ae30ff617ec1f887a50dc210d2532c223045d29863bb89b092fb2cfc23784b68c17182c5648a4312fa1412438c7ef10e1297e0ef81e1154d291e59189c311a610344f14a459592070a51ecaa7038528ee23f82f30ff9289e29884d094232a4430f41e583ca00f22b2c6a10aca0a8a505cb330ef22c82504cae50f11280644581f493f72cdc3bc8a5693db141455349e39b5e2a9a37ec82f0df9239e3fd85a11242239a283cb2f0d56141a12dc25b1592290c4be8b4493c328346b58a430eb6353c5a2482d90c22abc6a785a510591d663358758931f192c445867303ea28420afca0d02bd26267508a448fbb3a8458946879d421a1a2a2c7dd0a89256e3ee8e8a8fb31f642a249158fb23a2a469cdd114f10ad615a8da6911b0ad46d4400b856a002a13dc27b1b4d222e13d8da88c9709ec005461b8c36192a326c61b0c99218630d8da48c172784305466793c2199a12dc25b0c15068605181a09097)) (q (ReplayFast.packedGroup 6 0x29f452d81948f0724d422543d587aa08923b9c46b15891dc65a1898314a20f223a0cb4315c61fd42dc473d90ca17e239dc97b0ffd051e0a3838c8e5f0bdc22a88a08483005c009812504811c661248226853f183c14f469b9666358c34d46f7844e0bbc266469b838627b21eac74d07a914365a18a1912da2b7446888eb0b8e1a6c28645c796861bdc2e346fd8a62110237bcc070b7d15d659e8add0ae91bd617b868e8d9b056c6dc46c985ee14f426646b782b205b419446b5875a3ce2313c3731a9d0b366a7815b1b3617a4166407980222cd400c8703170601e2193c627166909e642881d280a72cec29e8053064e09e2150c2a11669197632e89c2894f201425346b39daa291453f468d8d1a2d0234ec80511221da2346c531135919de016818685432024150467391be272a0b4cac71066027c52281691385197632e8b3c8cd7366c3d988b50cba297a224cd9b071a368c6b08b331a9e1414224465d84aa250c1da443b849e10ea32dcb330ab3156418a8aa30c5903a60748ec08ca311cc11145838b16160c25c464b8c72399a30dc6db11c1185657980088bd311242f489811026074a2fdcf4b0d5117a62b9844887bb226c1ee87b31382196a224cdaf1b722cd44e18449148d0e36333838c8b732d0c57a85b883eb22340fa45d18e32088a2dcc96d0b7d126e75b825e835f0bbc19e40e9835e03a213bc27704510dae47b849b06d62d3c44783f48b6314d426945a98386125a2c8ced514ca29fa0a3c1c3028d154e1d6850889db3cfc276402380462cfc4e9452d9cf62cec342863b0fb1035e59c8e6501ad14a66b58a428a271adc7af450991ae1a72276c8d71ea5137676d8ef089b73b6434644cb9db23bc2262c64b0ced12fe3358676891b192c339400b801619ca23acf930d690f4e7c983d2889f3e4c32e4415813216e20abc15716650cf62c58a288673132c59b42bb823a1bf214ec5a116810a664188b40851324545974271898a2cf2122c11d048909662fd8b32847f08fc59a4197832e2d02106c871166d074e0ad861a834311d4397410b821616c20afc8070a39056e305886081e706f4144829701e60962011c0231681051e0af8ac8828b0f1c34540e9967239944fe4023804616845a187fb0b522b7c2f6848301d216ac07480230b422d0c3fd85a915be17b4097853314a2294c2418baf16762cf43f8858b0672230417c8b2f11ea18543c181510b320fcc24a89ab05ba1d0459c882f165e2cec51c8145128e05bc19a829b112e08cc2c48af0828b2cec51c85e881d3008c59a85a90b422cf45a18af50fe1035e73789691d81033e35588930cc5008e5a085a7167a008c5a08a830ff6033c4a689210df5033e541802301ae25340a28b4115c61fec49085a10a5628942df80cf02060cf459740cf94a6253439e8ae310d604bc2c487fb0db6192440e8821165e23d406788da81af008c5418145168216244608b3f165e136c097852d0a66026c571859f1242166c5d7882b01f2056c3b887730ed620c443b8b39010a14cc2cf82d5025e2c343e4870b08ae028404880bf07fa102420286f70eba0a1c00e865101dd033e14c80a5047d008e4908022816706f41448b0280472cf454187fb165e008c25e85ad1682054429980b31682051c26e89ab15061fec5978023097a332c0a284bf0b5a1b2477b81c31a9e3d2c6ed8f6913a6035c241847d0df61d2435c8f93041a0e8c2bc87770c861ee475b80cf087a0c64486891101d1033e66f8b3b0ab639ec452898f0d0a28045728e6513ba1e5479c8ecd019d02ce59c8519087a0c642d0859909061d2435c80b30eee0a0a074c77d0869035e66f8b41028a051c25f8b3b0ab639ec6ed8d4f114a192c54187fb165e1b2444586730a66054426e80230b32146473282d10d0a16841068a0115ca27743ca8f9313a63ce47b484bd19963bdc0e18f4b1d9a3adc067c25f1db21b343468969120639bc37a851280472cf40a38b4100462ce42d08f930b36167c28c8e6704e2358c54187fb165e1b240a284bf1cf63bdc6a788a502a2070c7a585331bb63da44e985990df61d241d18027086e337c50080cf168a2b943e287d913ba39bc07486b31d6d008e59e8b41028e2a0c3fd80230df60e8c3a4843708fa3e4c2378f3904e2051425f8d63165e1b2477b8d4f114a3d2c6ed8ecd0b3e166c0138f6914022b9406780d70f6606840e18ddb0f8a337c5a241a1882a3ada06bcb41028a051c54187fb00461bec1d18749086e167c2cd80cf1bb6353c4528b2f0d9211bc0a88533004e28045728f6909f213744d5847d1f263ce413884bf1cf62cec2ad86851ac63bdc56f81c31e9604bc2c48cdf168a1f144c6804514d2035c5a0815105de1bb431740d7899a0aec27386ed03a6208a067cf591eb61424276829c80472cf45a0814702a214cc5d78a830ff605144e980cf1f26376c6a788a5165e1b2444581c31ac6008c2468ccb0a0a2abc2308ae519be09c425f8e7b1676156c3428ef71e963adc1e383ed1a9e399412f8f691e723b3476c868d12061b3437a896907de39ba067c5a11681008e5a08151028a20ec0e081bd025e14cc2c480230342167c4608a830b36101406b83a30c66113c10e80cf167a009c42c40d7968205440a281470a6616240978a830ff613744e98baf0aa63e4c04d85370ede2cbc25f8b3b04e2) (ReplayFast.packedGroup 6 0x2ce418c8b4081a711d437c40c588420312065cf4b1cf62cbc06580d3165e248442f806b166e008c5a08b33166a22443f785ad167a043c5a087ef0eee16845a1810b10ee26d2087c47b0d4616845a1810b14c20892069cb3f1e760eb44908e6710be376c0358b370046358466f863b140e2b944ee8b3906821f641268ef716822cd43f785711b5e2ccc25e820d1996353c28282bb13862cf475b8631043e0f7448186990b423adc10f8b3d0e8211d41f3882b0495032e5a0885f166e008c0358b3d01a62cfc2378921166a2ce442f8b3700462ccc06585190d5622443f784bd052a25841d888b3021e031a069cb35167a2ccc49087f3166e1aac5a087ef13f6168443640c58776092a035c06b168102ee03e883a80d701ac59c8319087a2cf442f8b3700462ccc2d080bb165e011428c833f018a10f418c8b4310be2cdc0118b33165e225c298859f0ff61ab434a86a30d4e27dc2c689210b360d2437d86d5144e23b459f80f9090d031649081c48177217c59b85a116861fec0118b3301a61624597889707ca05e459c8319087a16845a1885f166e008c5998b2f112e0f9428c8acf0e8a011419f8781167618642c487fb167a1ab444386a30d4e13d4490820308de02ec141877711da1c9c35c853503a20312101c92110be2cdc35386a30d5a146402280231666225c5a18ae30ff62cfc08586db11ea1c9c1ba8733090e0a0c098861d005e1a844d1822700fa140c467417992422ce428c8045063210f442f8b3700462ccc4e685af07160a540bc807d0b2620ec2128202838b2cdc44b8b430ff6148c4fd838b011e1ae205dc46f1672146405d81c50a02137a069c92107b616845a18b3d12da2cec571885f166e1fec59c831900462ccc2f686fb165e295c291861913f623b429a80d287b72ce4035843d06322cec2a785a116862cf44b68ae310be2cdc3fd802316661ab44fb89210b7e1bec2c5888707b6272459788db095623ac59f891305791ea6481873982e61a64181847514061be6416824b9242092a055c85f166e008c6b08d4f19be2d141268b331bb602aa23ecb330ef22462035cb4100d62cf459c885f166e008c59983130a622cbc23e8b370ff62c244b986fb05a511f65a1847d11da248437c42d3966e2c243fd873880d72d0403585a1168501ae42f8b3700462ccc03582d30ff62c2459f8b39165e225c35582950716246a1f3c6311d9a1ea2169c85f166e2c2442f8b3700462ccc435808d165d01ae59c8519008a217c59b87fb16122cf44b986fb15c616240118b3305a62cec2d0852b04f222fc45589c7052610f4597884d112e00f42d6831907620bf43f980a50ce20e2c50f864902f201f439e859301ee10241f380e5099201aa055cdb101550f9642f8b3700462ccc49083fa80db206c1f2840900da01c416083f086c300841b04063953611845278a7e80b310241f2806300b203c22c6c3a312e62472162ca0512fe22fc16244df89be16322b9c5731da90bee59f8a5105f5217e2d38b408af31b6c2bc822490471d1419e882290b30bd426a483b8d42164a3d6c0f701e11c2609388af099e02040c342778e1209da359c6b313851ea63d4813709951eae3d68a27024e2bf2322c9bd1d990cde3a2819484f3294c19b41d3938609e44e185210c8a074a359cdaf14ed132e7668eb7167a05cc26586b30b2d18464098f4b0f550c3e18785928a832ccc3d983b508a6150400986110546123c419c1310e151e0e49b87828f533adc10f86310b233adc59e81730996164422945ef967e144408c85ef0f3d02ae15d80aa8f0f1a6c0ad87470f0d178e05885e28f0f1e1c5854645827a2ae227dcd61168a191409e84fa85770aec3c38a768acf2cbc5198b56862b2ccc22983150acd0dee298837a89bb2c943d484dc855f228c157434d869a2d0215dccdf04b629d459742af99be2cbc55382af05751c7e16f871e8e773adc39d8b3c89ff39ec5a984fe8573087c1e389030d3211d4125844f10120ae4501483191361ad617286a908ea1ad4125482d9012113a35ac44f1012204c35a87aa90570c0c3d0844e82773adc0748ed50275209e59b87fb0979144e7ae86b50a2515ce2b98a7e90430c0c3d0ca0310111cee0b984cb0cd61e82005c65700151a2e15a800a8d0f223400546578b52223231dc81d111915ce31885218c8e15cc4f188d2862f25b4290831682773adc09d42b9860605cc265866b057115366d88b35081a131227fce7b16761a2c344863b0c61129639d8b4288c3153432b43dd88c2269c343413b894a04ec1ee40e99cf603a2252ceb7167a226c27f83dd9cf60f7459d43d586260fb215cc54d0cae3b520a3c8f307a904566cd8146809b013406f8e710571043e59c810f094a0452253cb371612129a2d4c6670b520e3240ec24d141a25f2409cf6314e10f4e7b083d290133d8453847959e823d3a3aece7112b511d67b4847488433da421044db8f2a136a343c68709b50f1e1e384da8d131e54344468b8d0e1a22230c6870d15056e0ad84608d372abc23045e9956e3b0a0a3c1470bd10dae1b58b2e89f713ec34d473d8eba1cf221dc1270875033e0678b36857728f4322412182420aea163c2c71671051e0a3882c900f0a9429647ff95ca1d6429647f58e4a0fb23c7c53502621e3a0dcc12f0a7a06e23e2cd9b10a2217c44247b99eb6))))) (q (q (q (ReplayFast.packedGroup 6 0xd842cf8cdf07760f6c2998241088e0a6411381a3136623e2003cb3705762fdc04f810b01da1c9c003855f165d001e59b82bb17ee027c08580ed0e4e08b43bd8add0d26120c46888491a9e22942ad83111dee2d044488ddb15ea3b347a5860b1116001c5b986ad165e16bc30c866f162216d42db8d9b077228b40e78759036e2b943658285019a03dc389804f15c2165c53d8f39025a1c4c3078574825b0a7c73287d906621b9c6d7875f1386198434489030d3211d4125844f1012280c1818173158e3ada003cd4f114a182c445848d166e0aec5fb809f021603b439387790ef62b743498a5309062344424855b06222d044488ddb15e624b473282d102e216bc003809f15ba0aec3498b3701da1de45fb810b0e4e294c0b8863d0b5e2344424892d05162244023872b036a04b4524818903fe081c2934189966e1c9c0ba8add11a222440c48a95151e0e540e783f483132bd45778b370ef206245a0877b008e013c0ca813903fa0ac41554195966e1c9c0ba88910452098c1fa4007877e0ea444e8a59152a2a3c53185310a661494297859b1eb63ce473d8685032a001c2ba41959a9e358428288d115ba21244968e65114a182c445822d05760a2c77b8af51d9a3d2c0ca80390332353c6b08505114a182c44582bb17ee2bd47668f4b025a105c20d8eb71b361f2c0db82f515ca088c3738daf08920ae20ccc199051e3adc52486e7103236bc3408449041d065657a858b01ce03bc03e8417083607dc0ca43e5945a18d21edc66704f606dc3ff8ae50c3216946b0872105a627c44518520877710f423782f706f611544c5846886c32cdc47888910cc61a8c30c876b093e20bc3a689d310a60df43c683a886930e344e9434185762fdc33d810b11ea2cba198c0c30e9e0a3c17a87ca853f030c14585190dd201f4198874f051e261a142c28b01ca161c3b0420f95ca0ae20ccc9f7165e0ee430c866f0b69065658b87ca809f14440274189826e04fc155829f0c0905c647a8b2e81db027c15d8add0d26294c5fb810b11322cba04fc28b06222d0459b889105762bd45fb858b167e11bc08c85110b360d24194838501da353c4528bf7166e22441a483290c16222c2468311070a2d0459f8511075a3cec77b8ddb05762bd47668f4b0b161d1446588e500321ecc0488eb7146a24b473282d102e205442ca8d610172141404f869b0b1e2b94481825f0d3205cc1818a0307a6092c404844e82e308cc288811908de0a2c4488653031e1f5c1b080c70b3103b607683290b8a2cfc1d68f3b0516353c2ad8ddb1d9a3d2c0a885951ac2062409f813908a6065404880b9125a06640b88d75073e3ada0ccc6a101de105c0fb4195800a05446b08b3f08de0eb479d8d4f1bb63d2c5b4846903c23adc250837b109224b41cf41899a9e05446b08505114a182c4458b3f08de0eb479d8ef71d9a3d2c0c481511ac2165459f83ad1e76353c76680190f66024405c8a35125a0e7c75b418996d211a475b84a106f6212422e81951cf624b440c8a411cca366c34d85210ffe2b9410f83c707ce240c181869914060f4c1258809089d03b60c7818903320a14471859f01d906265fb8b37112217141458b3f123604645a085110312011c1d4820f059e2cfc08c8b410a220a2c0c4818f123611bc59b85990a6a2cbc30c86a30bd6189441787db06810e7e77b8e65114a182c445848d0a0a1a6c33e8ae50fb239ec4ee868912061a6412f81730606280c1e9824b1012113a1b0c8290dd60444151434996822cfc288811908de2cdc3bd889d0ca60d243a280c70dce1bac4b5828f0de6247a1a4c28b16822cfc2888119166e1dec0c78af50622166c237889d0a5e075c2988e7b123639944e98d6103121ddc1d68f3b1a9e156c77b8ddb05763b347a58b2f19be096c31d8b450d0e0b443428349008e0ea459b8bf70d2a157c2d78869105e083c1a0434999961e1c57289dd0d12240c34c84750496113c4048a03060605cc5638eb686830f2c2f8400b9cf6399459f89d31ac20eb479d8d4f1d9a036c0718eb719e2332c005865705a21a142c789030d3211d4125844f1012280c181817304be2b9466f815a86232cdc5fb8b09114e0c443b5877b06822cf2187c28b1672011428c872d00fa0c3c317434185162c2444882bb17ee2cbc352899510da193c59c4311966e22445fb8637165d0c06237870b07d21dfa0e2c0450de20712069c69901a5037e28e817306061ad4501889b0d523b5423a80e90496037c22787df10110b4e59e8eb70ab214742c787a883a7353c0e942bb8b422d0213cc2f50e4903163548a4d06020312101c02f06c103163ca88130a260312011c85f00462cda0e2c28b008a1ca20bcc3ad1011043e0af887d158d032e5c5818681771fbc477406b80d62d0459c80450a3216540658b4310be2cdc0118b33165e225c05d892107f6013a05dcb2f167e248442f8b3700462ccc44b8b4100d6165459c8319087a146402280cb16862cf41d187fb104e0fec13c852b11ea10ac14a80bb0c5d032e1cf806a813f39ec296868515ca027c51a869a80d72ce45a0806b0196043c59e8519087a0c44597885f166e008c599891d12421ab40e2410f8b422d02035cb3901962d04189885f166e01ac59a87ef00462ccc298810f16862c244538b2f135e0b4c1b286fa821f16845a040cb8196) (q (ReplayFast.packedGroup 6 0x162c0a1807703aa1f0434180ed025a2ce42808a2082872bd45a08b3f048235843a38d4f114a125c343888b0226005c009846908de162c1bd83ad1e760a2c00d83111dee376c15d8f4b0346050c6d7868115ca201c2828a77013d04fe5fb818916822cdc4488af315de08dc1d7848f0c322cba076cbf707462b044bd8979086e1c9c1c2400586223bdc5a08ddb05762bd4766858b19e633c4428813d020203fc07e8667165e337c3898a7b032a353c1458ab904b6222c24680ed032a0a2c597885b19e633c407e88511682162c00289a302e22ce43c0843d0a320114113807d0e1e044c0ae87251272068c17a8acc800b06541458cf119e62cbc38987150e2e216c09e8b41166e2fdc09f8215160a2b642d6820f0faa2c2c0cc8113000a138c3f581a30fda2ce42a886cb04da2cf41558a170ba900160ca8b2f041e2c2c089828b10b618645a0858b031e2d04597820f0faa06640028bf70b5a1c5438b8cf319e203f44288b371122162c3658b3d000e081c56187770e9a174c4018300831f2ce421e8321008a24a40d1816d02ba1c3c312808100ee24e42d8413f965e1c5438b8b4115e62bbc4f88aa3031e04fc3e986650f021b2c1e5861e831f2a8c0ca828b165e18645a08b3711222c2c089818f07e62a3c1058485167207fc316418f9682065459787d503322c2c089895115460a2c6798cf101fa0aec5fb861f0fc2068c59c818f12422cf456e8007158614442e9418f8516044c242818f02da24842f0810b167903b659f8b6908de166c2348119167a3adc2b585970d06135438582ef044e069426f80771ac21a040d1850515ca0a940764171965e2fdc59b8aef15e605c458285ad19e633c407e826317ee2cdc4488b41032a2bbc5798b2f02e22c1438b87150d9607f459785ad042a0a2c6788cf30e261c5442d813d166e071c27187d5161609b43f581f902261fb40d18551055608a20fec28b10b633cc67880fd10a2162c11a81130faa07e40fe8ee304ee10f4190804503461c3c0ae8077127214043e0427786222d0409e8af5046a09b40ca8113165e1c5c38a86cb166e2fdc58285ad15b2337c6a7825b19e233cc389885b0c32224415d8ecd1e9609dc02382ab0196181c0dd82df1ac214141428bf7166e2c142d6821511222bcc577816d071617143f4862b0d46119c3a682ad11050a160278f39050a285c59e42858cce222c2468ddb1cca0b4409e885115721a6c57287d90ab633cc67880fd15c23bdc59b86e31b361484330868912061a6423a824b089e2024501830302e62b1c75b427784522cda131cb0b022e081c59e40cb808e0a2c0658962845317541d982110b8a16bc3518726841f2cbc5fb85ad19e633c407e8b41166e04fc08b86650f022cf4103c877000d07fe3bd832083471464022818683331d1446689ea832b2cbc38b861919e633c407e885116822cdc4488af315de2fdc3b5818913e20ebc551848f0f8e04c43a5870b0faa2cfc54089511421062659b8b0510ea23c20b8c7150e2e27c44b78a810fa904b6490800681db2cfc1d68f3b1e9639943ec858f12061a6423a824b089e2024501830302e6097c10f800f0d65027e7328e7b1d9a3adc12f83c712061a6423a824b089e2024501830302e619741f34007813e03b45a08af3000e284c5778a1712b22864370855b06220aec57a8ecd17ee162c59f83ad1e76353c77b8ddb166e3d2c4e98d6102e205b42ca838513ee1154280812d008a06243d9839f1d6d062622a8b3f08de0eb479d8f4b08d23adc26a83c5073d05c63338d4f0c16222c59f89d31ac2141434d848d15ca0a9428881190b3611bc1d68f3b0516246c2cc818f1cca14c429787d91cf6075c4ee868912061a6423a824b089e2024501830302e62b1c75b412d88de0a2c35086f108d2216439240ed813e0a2c579800715de285c5a08b3711220aec5fb8add02161a4c2418a5301da3ce452e81190a22298c59785ad11ea226459485af07162274337818f0a6a0fd40e7846707962402076c2bb15ba1a4c5298bf7000e027c6a78af314262bbc50b895906222d0457a8f4b0b1603b415d8add0d26294c2418bf70216001c333809f1a9e182c4458af31426285c1888ef716822cdc6ed8af51d9a3d2c2c580230a6605446cd85990eb206dc28c8ae51cca1f6459785ad11ea2ca42a5866f133a3b8c75b858f1206033412f81730606280c35484750496113c1b5880881db35842828b2f1432199c6a7860b11161a6c2468ddb15ca0a940858a13142e1b8477b8b3711223b3430c85ad11ea2ca41c5822d0a9619bc5888099133a366c7718eb70a4215142c7890301da0ee42da40ed8d26120c0768e650b0e24b4022842b03ee0a7a076ceb71dee3b3410f81730606280c35484750496113c1b58808819b0bdc22a837b0ffa1d9c4cb89a90675027e579800714262bbc50b8b41166e224415d8bf711e21dac433899b075e0f2c5518a930c3e027c33d810b11322cba04fcaa3167e138404f87210c322cba04fc46f11c604c44b88b2e800f0c445a08b3711220aec5798aef15ea2fdc2c5800711e2198c3b5887510ce0f2c1a08b2f0c32027c46188cb11321d340668b3f13a5033612c872110a609dc4cd83e50565027e59b88f110e6332c59f83490b3611bc1d68f3b1122198c3568293041a366c43388750ed63bdc6ed8ecd1e96) (ReplayFast.packedGroup 6 0x2ccc59e89731682038c29981510b32146459c8995165d03be5a080ef167e00145998b37167a2fdc59782bb1242215c35186a7004e2ca208ac32f02d61f22077c005166611bc299883481db248401380e2819f2cdc58480ce81c70aec241846f128100165a08baf0009036e2cb87110e710256262848d0ae2366c13d400b8da609c2002cb41166e03b40028b39087a002c356828b0a321e04022833f10fe00c63d886a10b3900b63b582bb17ee1b6c0858146801724845fb8b3711220c440028b39087a03b45a082bb15ea162c16789610b5e198c3bc81710016043428c8045167e18bc2c98091167210f4022859305262cbc0168b39008a0a4c21e83b9084a001c144402d805a0e8c1d0839d0afe2cf408f84b0805b2af417a8066800f1b3c41d400592422cdc5a08115167e00140038119051622445fb838b059e12ec3bb8779040e2cf2005c28b11222fdc490838b1235001e0028b41166e22445fb876b07fd001659b86ad022a2cfc5a0889117ee24840968005000e1adc071804e800f0c4475b8417087a2d042cf80ed15ea0a2c08a8b3f0a22166c08c8b5d1a9e0eb479d855b1bb60aec7668f4b000e1d9401f89cf0cbe061c6b0803107ee0e7a003c58b15ea2d0459f8311082e106c003851102320a2c23781f701b6013c0c38501005a054a003c43d0b3e0a2c288859b02322d742ad8ef71bb60aec7a58095012202e400580ee800b04b41888b410b3e03b457a828b022a2cfc288859b02322d746a788a512422cdc35683ad1e76001477b88911bb60aec7668f4b17ee2cf475b8b2f19be1a5435186a704b6332c445815b059612345728143000e081c1d18ac312f21ddc3a684350bbe171422a88171cf6201c166815f0b1e05cc48183030d32280c1e9824b1012113a04ac227012a23920a1c28b007e19dc421412d965e2fdc0c48b37124223c44488369199608346cd876b0d5a2d0408a8b3f08de0c4477b82bb15ea3d2c5798aef0b1618640968443087a105c20d8b3d030a0bdc29883731022003c12c872102620e4c3c1837d0c460b9c31f878d12560582096cddb124208346cd8b3711220da46658311022a2fdc478886703121dac5a08ef705762bd47a58af315de2cf40c783a3176a04b40a68cdf0285063e6658b3f06920eb479d8ef71d9a3d2c21a8cdf08aa0f6c4e941859bb62cdc433876b19be050a0a6c2f70a62007c101884282872cfc1a483ad1e763b341ed89d2827f00fc3824115966e04541458777167a1de443b82bb17ee04fc490810b040e2ca44488b2f0c3223d42af854b0cde16dc04c8a6c827f2cdc08a8777167a1de44908b2f0c322cdc3568b73051621dc44882bb17ee042c19c82070abe19bc20a803f0e0a16da08acb3711222fdc3d2813f167a234459b855b01da00141888b4111220aec5fb8b2f0286353c4528b3d15ba3adc77b8b371122376c15d8af51d9a3d2c5798aef17ee1b8450c8a171426332c4ac892107fe182c08585ad0d46222c44c86db0e9a298408b8a73108a366c1da843519be06dc22a82cb15ca39ec3ff811502be163c0b983030a3e1ad444d8ed514fe03a431889d91cca24a46b0414392420b3c2d686a30962353c4528cdf04b6222c2468619167a2b7475b80ed000a0c4477b8b41166e22446ed82bb15ea3b347a58bf70b160e8c560897906522264665874d14c2045c165815b108a0ed408a8ae5054a15142c7814305163adc1dc8455030a39ec28e81730606147c35a889b1daa29fc3188e65087a01140d189290ac9050e4fb843d1cca087c0b983030a3e1ad444d8ed514fe11843188e7b0172009c66f8d610f0627640c28ab881a7277c5358a031eb6034a09fcb2f167a19ec15d8bf71242042c44c40ed924204fc0098195166e04fc00980ed0eee1de41038b3c81db2fdc59b88910b8a0b3c0a1813f01da2d0459e89ab031e062433d86c310ce1e641e5814d0b9d063e15d80ed17ee2cf40858311168226ac75b8b3711220ca466585c5059e2b0c0a1813f0226001477b8ddb15ea3b347a58af315de353c0c78bf7166e224415d80ed167a042c0ec81bb05461d3444c8b2e831f032c59788f50e9a29843db8cdf05960b34013818e832b001c59e418f9cca376c333860b111612341688d9b036e2b943ec821f078e1d1c11a8b371ac20a8c2b489d9039a145423083a91daa137454a89df06060b8418a8830828703b459b813f02260a2c0098b4111220aec5fb817112420b3c59e810b000e2b0c4bd8b2f0b5a050c47a413f967a2ce4076811305162d0459b889117ee04fc5618ac112f625e43938b2f0b5a050c44c413f81da2b7459c8b41166e0aec2c5813f16822ce4022851902260a2c59b88910a020c840c987d1091e1864597413f827e10fc17a8519113a011421e869d0e1e1fd20b8c76b03fd050e0a3874d034624a40ec82a2827f120c490869281db005c0098b410b162cfc2378469167a03b421f84cf00ee04fc2c58b41167e11bc076843f002e004c23484cf0d222cf4120851102260a2c00d8b3711222fdc560897b12f21c9c15185c50f221404217413f825a2ce4280883881db03b459b876b167e006c00b8013168222445fb858b02862cfc5a08013002e2da42b584690b36044c264813f04c21a0a0a1c3010f22248447840ed967e2d04009801716d215ac59e83110b3611bc089828b166e))) (q (q (ReplayFast.packedGroup 6 0x1143c0806b051614642d3815103261bb441e81eb007a2d0a020cb390a320c6421e8045067e0d3c59f8b3d12e62cbc30486ab16120b1c08c8535146611bc37385330e9e2ccc30c889702e2254c48c862d0a0e055c21d890713e607cc15e840f00820bf208fcb3f0c121e042b6847116762cf44ca8b2e81f72cfc2888119095e1e7a03dcb3f0b422d0c37589ff0a220a2c50782270132212444187450456168c17884b700f622e2057c21d015d03be59c8b3b0ab639ec7328ecd13ba136c24d40ed963e0d9c43b40eb8b4e2d0206fc4b50966128419b40d18b0a085c25081ed0b7d027659c843d04460c6c01d809c816b2d0c2e085bd03da162c0028078815f11940c640a799be0aba041cd611a9e2d141268b331b36112420681d280eb2864160406d960e2a9457c85c880bf2d0c0028678809301245a1405381be13fc170404b836e1ffa024c0050b9500de5a18add10ee1732016cb43100a00144b98b090b8d002e1b6836f04dd00160028b3b107e2d040028b3b15ea115417b800b166614f4347802306ba014c2c580ed051e1f2c1f18067016a02bc02f80ef0802139403f808309d624e401b80490436088406882870b3e2d32005c92100da2fdc59785ad166e224c025800516762bd422a800b05ee0aec2c58b3d02162b743498a7312f621dc3e580670e4e00b43a687bb05262d0459d82f70a621a3c1af80af044e100427c8503090a2554311406d8b4e2d0202fc35d0d1e23a2025cb3f16822484597800516762bd422a800b05ee2fdc2c58531064a11bc1af868f0d7e100440884d5080e25d41d0839d14e62cf42508ae30b3602442d3842b0b3e106c59b80b700961dd41b980eb16660a4c478404b923e01d410c400b9682169c0028b3b064a162c57a80051676120c200837b05ee002c07680fa8017162c5fb8af5000a2afc561805f166e012c55d8af3166622445998b371676120c1bd84010a620bdc22a868f12ea089c59e841b00162cec241837b080214c417b845512ea20440d8841b167a01545998b3702621ab4053823100da110459f8a5111ea2cba036c7690b8a112c3118293041201b43de88c311a22aac2a18a54814f2cdc35681b1167614c4147822b003a2cbc34a86a30d421b6c1498b3f08821eea005c95708560b3c1498441167e2344005806c80bf001459d84830b162bd41bd840105ee017c59980ed01f5017e59c858b15ea001459d8483080214c40258abf05ee2fdc08f800516762ce418984830a622afc5fb8a5314a2017c2d380a6823f2cfc095811f032e1af459b816d11222614092412b800a2cec18984830a622afc5fb8197014d049659c83130a62110444881250b4e0ca2092c6ad167200441dd411f96762ce4189822708aa1a3a053c96107d9017e2d38b3711ea2cba025c483000a2cec2c5804b06f62d02025c11f15ea120c002858b16822cec22a8b3b102214c405880190036005417b835706be054c596832b009608e4053805f00b5047e00d848315ea001459d82f70b16111412e812b168203ee59d82f716b606c2077c0b912761b22065c44301962cf204fc46f0482111c04f4077942a064403b84cc81db14cc24088b081c7337c5978d9b0a42270c451825516c5033619688dc81972cfc59c88d10ead027e08a8226800b2d042d3800516662cdc59e80cb1672248404f40cb96820c64076409f966e001459989d3167e2cf415d8bf70216027c56e80cb14a623d459740cb804e16f204fc11f01de2d040028b3313a62cfc59e89ab15ba3ce40a88ef71bb6008c6cd8d63056a09fc0db8ae50eb2070c1458d4f166e0aec57a8f4b17ee162c065831d11fe04940768e650a0a03343ec8647000600440df803f030606442418ac30db622f431e80a9109e0dec04f40cd800a2ccc08f80ef13a6156c75b8f391dee376c0118d9b1ac60ad413f81b715ca1d640e18d4f05762bd4766858b1cca03ec28287d9149614842c7890315ea292c75b8b3d13a63ce45a082bb1d9a3d2c2c5821f02e60c0c35a8a0311361aa476a847514fe092c318844f1cf6202417b84551eb20cec1d180e3019903b65a081510a6603b41f64125968214cc076837081f7044c59980231b36358c15a827f0eb206dc5728e650fb23adc59e89d31e722d040a8853303860a2c6a78ecd1e96005c09281bb03662b840c88cdf003a2d1429086470572027c6d786eb108d032e0778b41000a2ccc4e98b3f167a26ac0a8853305162bcc57780cb023e03bc5a080051666274c59f8b3d13562b740a88ddb0046366c6b182b504fe06dc572875903860a2c6a782bb15ea3d2c5798aef17ee162c12481bf007e0644317811b021a0fcc1c185c309062b0c0a38b3d13562b7459981510a660bdc22a87670b560dec07d828f150a2a3414d839302ce072c2ff4147828e008c6cd864719be2d120a3ce650fb2004459e8f39167e3bdc04f87b914fa284c50b817b06d5032e0a38235090a044c0dd85370a320fcc0658b2f053617742e7841d12960cd4233866907e9051e2ad811f01de2d040028b3313a63adc79c81510a663bdc0e1827f1a9e008c6cd8d631bb60aec57a8ecd1e96162c5258147168200145998b3d01da2cda0a3c5990a32033415a8759036e2b9473287d90b1e240c73d825f02e60c0c35a889b0a0a15ca09fc10d0e9e03c2096c6cf027d047e59b8b09000a) (ReplayFast.packedGroup 6 0x4cc59c8781007a0cfc018876b103d00f659c803d008a021c145830f01221eb2003cb2f00222ccc59d8619112e1aac50f85a11686019404c80cf02ee010411a81ab000e265459e400780222ccc3b58b2f112e16845a18b090d560e2c14584311672146421e80450c5e10cc003895680832cbc03280cf0cde2cd40088b33112e16845a18b090d5605dc1c5817501322cec2b38069086211340608b3913e60fb402085f6819f00445998b2f112e1aac59d85671466026423e85a116862c240678099165e00445998b3b0c3228cc44b85a116862c240348065014a06ac3bb872712120e3c30082f903a21cfc4dc40cf8182241c2d382fc81832cbc59d86191466179430081f102dd026659d801116662cbc35585a116862c2421885350b4e025c44b80650132040c08e81750aba11044768b3f1672117a04cc01116662cbc35585a116862c2421885350b4e025c5518aa5112e287c034890907f21b4404c80c1165e16845a18b0900d2004459986ab086214d42d3809712120fe44768b390db903061cd80c10ff600040a08211039e1b743cc81651102151c15440c18b422d0c2188535085a10cc03280a503da021c59787f51672265459e409996862c2444b86ab0c6e1b1c2d7844108ce2cfc56a8a3e812f2034291408b901a212a01ac15d006901ee128809101a101a644f8973167901960088b330b422d0c032880d00d227d4255836480d316845a180650ff60a2c4028b35101e20340f680111666213459d8b2f112e1aac2188b3d00d2004c00d85e7049e044c045821b094201ec2d08b4300ca1fec14580690bce026408981ed100a2cd4127821b0942078c11a8b3d101e00445998b2f112e1aac4d585f713e627bc25587cf0b760e9c36d819f1082188203dcb3f00f627bc50288bb0b6a0b1c24480550e4a042403c822280f721243a2807b13d501a659e85a1168601944028b3500222ccc4268b3b012e11540348781023e0bac5028575080610b41f540698b422d0c0328805166a1fec59e809700222ccc4268b3b08aa07b4584843100d22814060845513fe028459f8575081221e2060c227016f2cec29886f480d32d0c4028b350ff6115414581ed167227ac28c843d008a1d14021833f060e01a405084a1016e08ac22d40b796861fec0f68805166a27e408689ff167e1bac22a828b101e0e9c36d80010b821c94111874f0b161f8c0da834b00b1025e2d08b4300ca1fec1458805166a203c40681ed00222ccc4268b3b165e225c3558a31109612ac2dd8b39074e146421e804500020c1c04889f901ee04fa047cb451146353c3ba8cca80cb00445998b2f0b422d0c04785a700c9023e00885a116862ccc4268b3b011e025c5848431016e16f40088b33109a2cec04785a11686003c59f8a2a816f162c4268b3b08aa2cbc241840106f62044261842d0a6206a4347835f0fce12b204bcb431612171c0078b3e811f0044599884d16762cbc2d08b43161210c459a80050a6211540d484ad13ea171c33c8b3f090614442d383b081130e642d7407982ba030c3f140118022227a039c0f10e0e039a012c0c3022900460128011166a1bac08840659612225c36388888023004459e402f8516054424283bc8023201459780110b4e033a008cb2f004620140028b0912e60a742e38b3f023216fc250805f090610b4008828b02a217bc33f8091167203444ca807300ca2cec22a8632804b1684597832f0ece2cec0178119167e00940168b3c804b2cbc3b38b3b166a169c012803d132a2cf2012c113165e1d9c59d80c3022a00944ca8b3c804b1e04012402f805e2cbc355876716762c240028805167a08ec25c8a1b167100be59a8125132a2cf2012cb35044e162403c4011913e2cbc0088b35004a2cfc2d084fc804b004459a880511260c9c0028b09056e00942d084fc804b008c14585110232197c23780fb04d2085c0488b688023169c00881eb168600bc0128b3d002207ac5a18995165d00960128b3f002211bc0f381e90dbe0de459d402f807a2cba012c01103d62d0c584897f03da171c2c5812f004a00440f58b430b4e00bc00881eb16862c240448b3c805f00f4597402596761d9c51d848a802310c42d08b43083e10cc490802f00220a2c2998025011e2cfc08f81190a221bb432f814a804b169c145815116721e040378519008a1bb419f81930226089c0188b2f004a104c208408f967a02265a1846b11fa28bc3d182c50d5e1ac440688ea80df0a2c0a88b3900de044c459406f96721e0438c402f965e0a2c0488011145e1aac017832f0072030c0a78055051a107c078858900dd01463df85db036900be08880888023008c145892512fe2c240178011002e0064048883d00d2128421380891676167c09786e70a721d9c192828b02a2088c49c8a3b05e615ec2c08a2706be023c0c085170866107c05b402f965e1b9c59d8767124a167c097832502a200bc59d892512fe04bc29c8325023e051c2138b3b05da0d7c04b855715ba2cf2017c6ed018200fc02881b9052e00bc0458b3d04460dcc51d840b0c5e15ec2288464805f109c59d8051007e14e4192828b06b2102c017874f083e03c2060c02308ae089c0a48477022604ac59f4089818210b404440b7816e03c20a6c4230832021c07380f1014a1c1c1db414796760bb40978589118d04ae24881259672)) (q (ReplayFast.packedGroup 6 0x74c351811702e23b3476a889b1dc23b8c3d983b50cb627a453e8aa503ee18b421d8f388247217c59b895f0216008c599820f02c20752080c0231ac22ccc42f8b37112e24845a085a10396353c0e88ccb0a0a08444468ddb02022b9466f81e48203217c59b806b16762d0459e85a100463adc2ad8e7b1cca3584108868701fe1a1407e863114fe3cec0b28ef704be277426e83dd06060b8410440ff90be376c16881b91cc902ae0118b3310be2cdc44b81cb03a2332c4af8b3d021603fc011885f166e2ccc0ba80aa81ff074c10780aa81fb2cfc035885f166e2cec59e8b410b4205944908baf0b3e166c0118b3303a2332c44b81cb042203f466f812281fb2cfc23780231ac2353c282885f1bb62ccc6798cf110a2040409e80fd01fe03e40558ab90ae22da44e1856b14ee1a0c6d784d1135a1bac13c412388de008c6b08b3310be2cdc44b81cb1a9e07446658ddb07de077409189c30d9a36c46d780050b12021437586e7127a247c1d180e702060bd421b87270ec60a42108c0231ac216a2107c85f166e008c59987770ef204ec4af8005162200da106c30305fe0822020c041165d082e30185491669082679d8b3f1e960eb40f841e98a1207a2103cb351b622312075c75f01d506ee01181bb166502ee01180bb166507fe44c8b2e81d7270c0758dda83fb003c59f410d8516043446a411384a2085a082c105022616fa072c76d0da203920fcc725061d06fe14581bf15cd07de73d8e6501de0f9c0f9c90303d507c634c81f083d71a640f541f18f4206620f5c821033107a6404819883cf01ac3a841998332026423a4193800a064a071c5a901c5032e21e80ca83cb096c3c3408b81162d020eccb3f0af22d0a036c89500d9025e59b80971685075642f8ad083a7217c5334079865e01e201ac32b006903361ce80cc83a3217c4138b42839b217c34b41cb90be0fec5a141c990be1fa45a141c790be295a0e1c85f138e2d0a031c06301d106ee42f820c837307245a14095812a15320d9c74d11e21e4415141ab926224cc22541a3836e1d64504419f847208f451d419984960264227408d811a2d0a036c06d168503b60768b4280a301445a141978c362d0a002c005168506260c48b42832b16345a14193862e2d0a0c7c773168506161938b42830318545a1417b84e22d0a0bbc46b168505d65308b428147028c5a1417191ce2d0a0b7c55f1685059e2ec8b42822f045c5a14165932a2d0a0b0c9b11685056e4a68b4282b319545a1415786ea2d0a0a7c257168505365b28b4282932c7c5a14147903e2d0a06cc0d9168505065248b42827f19ec5a1413b90ee2d0a099c857168504ae41b8b42824b190c5a1411f8afa2d0a08ec413168504561cd8b4282272bb45a1410994a22d0a082cad71685040e4bd8b4281ef203c5a140e792f22d0a068ca531685033e4068b4280af0034061831f054e015c030c06105c503263338a0112ee0e3413d80231b350316392883881831ab40648b36813316845a0408d854223d2045c16d0ed6246a043cb33166a1d2c5aa406989822cca032c28b0bdd014659b880511220b3a020c8f51326089201eceb71cf604ec17280c48063253c122402d874e2d0a008c39d0585001e00385a7166d001e03280a50b422d0c003802d16721e0421e8043007a07b44028b3508ae00440938589048500460088b33005a2ce428c80070a620104241889d0b422d0c01e8805166a07b421e804300d61e045848b2f112e1aac0348431044e27fc59f840f09d210cc0184041805a01ac3c08007167210f4021803d03da16845a18805166a09ac25084570a621464584801116662cbc44b86ab00d2019405284310b02090c093822713fe2cfc020889d00a205642748433006101460168b39000e14c402083d480630a2c59c8519087a011419f878100621b5c36985f6808300b43c08007167210f402185a1168600f44028b3503da019405284570486049c113809106161b9c298828b0a3210c4022833f00222ccc59788970d561d2423f84c700e603c450f8a1d144615dc03c8355029a088a01ec02d000e2ce421e804300d614643c085a116862c240088b33165e01a4218803d0906017c2de8b3509420794135403d8a62169c1d8402d8866001c2d08b43165e10c40088b33010e16845a18b0900ca0104218803d000e14c42d0815d06e200d4115828b16862c240348065014a2cf422f89ab15ba00b40ba8051166a1b5436d886d0b1217044e881ed137627e422a8aa10f55010659e845f005a05d459a8041020a20344364087967e169c37e84a7001e2cd2020c5a116862c2459786ab00ca0294214884b0f460ee422d403d800e0a2c2d08b43161200445998b2f112e1aac0348065014a10c4241846f167e124401e815d00721f8c020841f00e5010602a875505ee1cfc4dc403d96862c24241805f166a11bc59f847f0902029439789390ce211b41d28b3d011616f2003c5a116862cbc59d8007132a2cf2003c0070a0610b420f84330b4e010403485a116862c24241805f166a2cbc0088b331676225c3558a1f00ca029459c803d0826023414587b10f361e5c3868b3d08de1c02020c5a1000e120c5a18b0900d200445998b3b08de2cfc14581170e9208d402f8b35165e225c3558a1f00ca029421885a7083e10b428184f908da24e41158039167a) (ReplayFast.packedGroup 6 0x22005c6a70d4600da004cb3d00122cdc59a800b124204ca005c20f000a1a9c3518921032d002659f89d3166e001c1358ccb167e2cd40028b3d041e2484099826d0376366c6ed866704f60554025800b0d022b946d7875f075a3d2c79d88931dee2ccc6b085a503121dac30c88f100121c8443380551d9a038c1304155801636bc59a89210376366c59b826b19962cfc0028b3d1682083c099826d0ebe1ab45d788931bb60dcc22a8b331ac206a42d281890ed623c400480c50e42219c02a8ecd01c6376c3338d9b04f62cfc136868115ca1d6475b85450b1e14c46ed86671b3609ec0038b3f04da1a045728eb71dee08340b9821f1cca0d3427b859480ab2cd400286750416023451c82c90ce5002e6ed8667166a24840dd8d9b04f62cdc0038b3f167a2d04107826d0d022b946d7875f0b3e166c5d78eb711263bdc59d8e7d034606c41b984550a620bdc02a8b33016e0d7c3b5817f00161f0c24989c302be048c10681c914fe18c4732868d02aa165423986e484db0e344e94193966a083c0028a390f3a19d446f819284d72cdc59a8b411126083c34a887312ad04f62658137027909a659d853105ee118a0bfcb35000a08cc419817e84cb009458640079682001a0eacf4b1e7639ec59d8ecd1d6e057c05583c71cce075410641e58fba07920c3c099030d05c604c8170820b0264082408d81320232131c0990d6901ee04c807a80db026403640ed813203b205ac0990169012604c804880a70264029408f8132023c5a140978132025a028c09900a100de04c8036832f02640cb4005813200120c4c0990311065604c819484c3026416940db8132036a12ec09905f62d0a0ecc09903b1096604c82b884af026435a41938132064a12ac0990949063e04c818e849702643b842498132171a120c0990a1908f604c85b882f702640bd4177813205da11dc09909b1028e04c80a2846f02644cc416f813205ba0b3c09902cd045e04c8116846b02642fe422f81321ae20adc09902b508a604c88ea82170264085405f8132017a0acc09902b1088604c8658843302642f6421781320f22013c099004e2d0a0abc09902ad053e04c814e842b026449e414d813205320a4c0990291051e04c814681b3026406c41c38132070a09fc099027d04ee04c813a82670264099412b813204aa109c0990501047e04c811e8423026425c411d81320472016c0990059045604c81148213026408441038132040a107c09906b503de04c80f68417026448b40e78132039a068c09901a1082604c892283ef02642e041f5813216fa0f9c0990b79033e04c80ce83cf02644af41e587ba2cf20f1c60b0c4e0e320eececd167a3adc2cb858e82d305a41e3402f8dda00ba0eac55b0e750746126862704b507361e081cb89da17ec3088198818b09642298541154a202a006c00d0e4a031411787e30fa2015424741c989ba2cf2053cb35081a36c466f81df11b2029c5a28ccb10e6353a0e3c4d5087e178c1af41b98182146a0d9c28b167e09943d8866d01890506048814082f33cec59f84ed0aa605e40cc41878b16001449f84d2830b1cec181418184fa218c421417589ce174a0a2c145134e136a0b8cb35112606120b2c0450516024400c80170eda03942c386c508b905867668a4b02e5050e27b8e648283046414589650431044e0488112827b3b342c841258c92079a091c3c7134e051207fc9d3167d01960a8806481fb2cdc599876b10022cdc5998891036502ae7668e7b0a3a0f9c1e381f281132cbc5a080231242217c59b8b33112e16840e580ab008a022459f80fd02da013a07ec0231666217c59b889716822cf42d0895f0f4a24840558045087a0a0c1a28519175e2c3c07e8ecd122e1fc44de873c81fb2d040358b3b167a248442f8b370b42166c0448b3f0b3e008c599889712be1e940e880ab087a121c07c81cd03920eb4237855b1cf63584108868701fe1a1407e8f3b1e96059477b8619111a376c091892100462ccc0358b3b16822cf442f8b370b42074444b81cb0156011421e895f05061e9435081cd0392022459f83ad0ab639ec6b082110d0e03fc34280fd1e763d2c6a7850502ca3bdc30c888d1bb60be4177827303c21a6c57282d28247040459a868103022b9416941018b120a42044c0231666217c59b889712422d0459e85a1039602ac21e81d112be2c3c0858123166a040459e892100d62d0442f8b370b42048c59a895f0216008c5998897039602ac28c8045175e167c2cd85ad161e05b43bb87270d7204ec18688f50c92236c241873d052a02240a080a511da01f4485890f0a6a076c184877d05f21cda080c2830f4a074c39a812501a204c42f980450d4214641098321030e050c28185010f8102ae59d806b0ab639ec0118d61167a08443438b4110be2cdc2d080ff0d0a24847a58b33112e072c6a781d11996059477b895f0b5a2c3c75b8ddb1cca040408580ab0c6229fc0918db103ea2b9412f89dd09ba0f7418182ff0d6a252429f813d0eee1c9c09d830d0c92190476681e31daa226c77087b3116a279455c866519be082a09ec06b10be2cdc59d8b3d168216840b28ef71d6e156c73d8e651242084408080ab0c6229fc7a580231666358434380ff0d0a376c09181f515ca097c4ee83dd09ba0c0c17f86b5166a257c08588970b5a18640e381c9039a)))) (q (q (ReplayFast.packedGroup 6 0x1840638d611b360ad40078b3f167a082475b80dd1bb613dc4fb80b919be2ce4732819d103a23440db8ae50116049c20084cd0906140c4d1807f010222dc4a2408b801216241f1833b02c2133410f8239040d01c6004805d0dd611545a0805b0a62162449c80b90802054a033c067017e019c0638d611b360ad40078b3f167a082406e8b371bb608ac038838d19be06dc3ac8ae50116081c002820f01ca040c4908196817f01c402e80c701ba35846cd868b056a2d046ed80b112ee2b9415280bf040e337c04540bf967a2d0406e8b3719be0742058c0090dd61154373845b033e088a045c05d1d9a01846cd8eb7167a2d0406e8b37165e376c0638d61166615140ee83c7026e04e43d3821f021e1f54732875d011e038c46c4071809e0c0c0078f39120607a47a58a0280cf002402e86eb08aa01845a0800f167e2b8405082f70b121cdc03384090746016c031405d8012001c0308b3d1682003c59f820b08aa1bac02e89bd023e27dc02d806280bb2cf40078b3f01ba2cdc5a08b2f003628e410580c7166618640308209042e092c24180d1000e2cbc47a84550a62031c5998897001e2cfc02085b5045626fc045805c80c72cf41048039051626ac0da405b8a6224e4045401d801e2cfc59e82090cc2399c73288d1051601140da400b841200141078555046e0344005401b80c2031c59e8b4101ba2cdc5978b33001e2cfc00d8f591eb62b8438884f109de183403180091682003c59f801b0a622b840488f591eb613c4030832508aa1bac05082f70362162419d873706be0e8c20483fd00e2047c2cf859b10f60a1c078801d01be016a031c0070416003c59f820908aa018c1e189d500b9018e00480a104a2024459780c71666225c05f876d0eaa1a9c3518037042e27144e485b280bb047c4fb401b800e013c73e8061018e35846cd868b056a003c59e8eb71682037459b8ddb1e7203cc6d8897715ca0a943c4801b0746082c76684f71cca27740f182070ebe057c1f3816906060b84284819910123d2c501401b8012013c0638d611b361a2c06e8ddb056a2cf475b806101e625dc57282a50f1236c473e800f167e08245a08325166e2cbc79c8f4b0a620454103815f0246240c22a86eb05ee06c434c835f0332202450183030392018c3a988d105161b9c66f805b003a06d402e8483042e26f4322816101b605cc00d81390cd61994047405d8012337c22a80dd166e2cbc19280c7166606a42c482f70a62376c20081c702c21f144df89b7072e332a02dc009000e16245a0800f018e24e402d828f04460dec02e84f7064602c416d82d8822b2cdc66f81d081e72cdc1078005001e2cfc1048b41165e031c59980e5020624845b585ad006d039649081f481c7083c002800f167e082421e8921032a07d2030c009167a2d040078b3f01c6038410585310212120c0638b3301ba2cdc5978897051603045b980c304120c9422a85890352022c0fd840110220dec3aa874f02620c8c3a280ad044e1db4119809101421ebc2fc83f10ac6081407280f3147209a40d8833300b6018416c40f39666225c06087550c2e16d40a689050ce2073c156871f0e39038e060800f167e2cf41048b41064a037459b8b2f018e2ccc44b80e30416085c22a81a9139227142da40e3968203860048455018614c43a482f70b12022c200833b06f5037e00486e681bb169c5a040d98b4e2d02007c009001e2d02063c0c71681035606780f711ea00b43938613025a0562063c0090ece28da05dc0f3001102562d68228811b03dc598406980d205ea045c00903f60a3a043c777019e0ca203ac6e7001101a636986bb022901960be802d0481008e0048b3f00460504032404f9dee001a01bc009042607f2013c0090dd61942004cb410b4e00dc59a8009004e2ccc59e8b37041e040c073892110b9002659a8b370012083c00289210491009e59a8b3d1242009a023c4830a661662004c00901fe2cca004cb3f006e2cdc59a820f11222d0400483250d1a248435b400996762cbc30c80ff00122cfc08c828b006e2cd45a08511166e2244107800508de011c59b8037166a2d04448820f02da1da2023c91b009e035406e80290b322ce402380e10a6a05f40348087167a05bc03a80c7027620bc3a285f503de08cc23480de806f00dc6b08b3512422cf4013cb37041e001407f8027049100de4908b3d006e2cd459b820f000a0844068824902762cbc2d68027166501560028b37041e084406882490276274c59985ad165d00de75b8009006e2cfc5a08511051636bc6a788a5012a376c305888b0d022b941528b37000e3bdc07f846f166611242a28055113a022c2988b391cca2cec73d851d0cc2156c31881e514fe07241064055967a2cdc59a800901fe083c00383851bb6353c452860b11161a045728daf012a0a9401b84490a8a2cfc1d68f3b0a0a3bdc0028f4b01762cdc59a800901fe2ccc0288b2f041e3d2c00383851bb6353c452860b11161a045728daf012a0a9401b84490a8a2cfc5a0846f075a04642888f3b0516141477b84a101b2015473282591d9a02340b886c116d2000c4e78193036102ee11e81f51d9a0e8c12c8e6509ee075202ac43d038900de5a08b3d166e2cd40118b331122083c0028b2f006e040c073872712422dac05d81d3034e20543144037800a248410a4009965e) (q (ReplayFast.packedGroup 6 0x124022851905163d2c2c486eb1d9a0c643928151019a0bd404982e91ac21c24080876f151a2a2c1da8381146a05cc02980a70606332c033803c80d318bc03e859b0b3e075c0b983030396280c44d81e91daa1ed44ed80e90702077c53f864d0c62332c033c0870c95018e00d8009001e007c01b8003009e169c6ed8d4f114a09ec59e805d167e082466f825b0096016c5978049112e011428c828b1e963ce42c48eb70dd63b3418c892100c2081c0af806302461dec392859502a2240c00080cd05ea024c1748d6102561c24080876f151a2a2c1da8381146a05cc02980a70606332c01e80691ccd018e00d804f0006007c6a7805b04b60184103815f114a09ec025862f0b36167c0eb858f120605cc18181cb1406226c0f48ed51eb21f7c07484ef11b22d146b0802f008e02d2030c037000a083c1244049803e000c01b8f5b1a9e229413d8f4b00ba3ce459f8b3d0b4e376c76683191242016c12d804b0092120c068810905ba23d46b08b4500c20014107833902060922024c037003e000c007801b003a013c2d38ddb1a9e229413d825b0096016c7ad8b3f167a26ac1048f391d6e3b34024861d0ba636c4103811b02be02ac49481231cce3584481855b168a061404c80d280c3007c007801b003a013c75b8b3d1b62081c12c815f1cce048c2ad89030e7607aa02ec0090dd611cc3928b2f006e002423986eb0342247c18c874f004e225c006405b803e283413d825b036e2b942d38dda80b300e40c8404d801e00dc51c836702920102021c00f0006237c47d83aa806f2cdc2d38b40806b1034004401f9b36007600180888037000c73d400f9676000e4908b410b4e002400384550036031c5998b2f166e000c0f385ad1682003c59f86eb003a115459e80090006031c59980c103862064597809701862cdc0f385ad1682003c59f8059021604ec109830d0ff2029422d401d806a2cf402c80d10426016c09d812513ed000e0048b3d0006031c599801b165e030404b8b37112e0a2c5b980c316820c9429886e70e9e109400082f30d1e18642c4801d0012000c06080c7167a2d0419285310dce1d3c000801b084a0bcc3478b33165e18640078b3f1356082459b889705162dcc1058a390c2e16d413e89bf006d007622d80a50e4616dc49a801d00022cbc0638b41005a282c0988a3a803b16b42d78339027610540964003967a031c5978b33166e225c001811d011a11540638b330ed6006c597889716820c94007853105ee0074101801f019e05242518180803b11540078b3f04122d04192801b165e14c417b80b70406007c421843d16722a640768367105e084c06540039682006c01a800300122d040078b3f003a2cdc00d8b2f01a2042447a89ab006a0a2c01f8209018e2ccc44b8325041606d422a86eb00b606a44db87230f5d000e0588002803b003c59f8b4113560a2c00d803f04122cdc0248003041607dc4de81b48007031c75b8b2f1666010c0038009009e3b346ed801d018e35844468d9b036e2b943ac82070a8a36c45a0801b006a353c0078b3f081a2cdc00980150ede2cbc522876500063ce459986950a0a332c46c875d021e0514481804d0462045c147845309ee05cc732830319be0b5c23081cc809b002459786eb168223d400086e70445010e04b8cdf1bb600740638d61111a366c0db8ae50eb2081c2a28db1001e2cfc5a089ab003600d40218eb704122cdc00980150ede2cbc5228765011e23643ae810f028a013466583870146002422a804316820c9400d80c7166602dc17b86e70c720004450404d8012013c003800f1e72240c5a0801b006a353c2068d9b002600543b78a450eca031c6b0804d14fe04f418181cb0dce0f04147814305ad010e5a0801b167210f4021403793ae035200ec0c70719006e06e801b003a2cf401b8b41124201660048b3703ce003c59f8209165e031c5998219046a09542d6810b0b16055c1178131046228ec3974037800e007406e8b370036079c0078b3d16822cbc59f80c71666034408488f5124216b419c813b061a08b409280e100b611544fb401d81ba2d0400d801d000e0024007828b08aa00e40ae80c304562cf459f806b11a22cdc0f38209165e031c59983a30416039c081815b13ee24840ec87270b36167c01b819d0b0605641f988190c5e01f43f281db09e50076007801b05162d040618b3f01ba2cdc0f38063003a248411d401d80121154007801b0072030c1158b3d1682037459b8b2f167e120c0688109006e0c3409288db05ee162402c80a50802209200dc00900e208ac033805d08aa031c59980dd166e2cbc00d8619071201846b08d9b056a003c59f8b3d04123adc5a088971bb614c417b858901020e8c08a81b715ca01dc0b08ac7003a003c59f8209166e0014107892103e90076103807f0012006c1c48eb700ba019c03b8161158e03746ed8d9b018e358415a8b41167a02041d18115036e2b942c482f700e211540308207043e0074732843d00760a2c03c805906a2089c056834680ff087c00e837b099a399c7328483026210f4490803b051607cc11080590242089c49781ab08722154391407780122d0459e858905ee14c4038800f002e049c20084cd0906268c0048127099a01fc59f8209051626ac0ae8039116e01da040c007001201742c482f7168214c403384550036) (ReplayFast.packedGroup 6 0x924016822b146d00a60b381bf0b3e094c4718a370b120bbc01c8457032200a43e080bd022500a60048151051628dc02e8058803300dc004801d00860544299859907e60a2c00682170306174c4e88187134627e40f6892103e5005601b8009165e0064014858b000a248400a829b112e1b62014c023006e010c0078b3d165e0d9c00680ed042e0424016892103e900660978008802b00dc0118b3d001e002400681490b4e03b41b3808d042600c41124011801e2cf4011803702ee0192006c46f0012003434f800f006e0024008800d00320054599876b0b1211a417784d1099e14d409886ff165d0046004800d0dd611bc03189e700210036007803700121bac0258b33001a0a2c08c8511165e186444b8047139e00a401f807902da1c9401585a30c5618b42c4878e808f0024011800d0dd616242378063019a0bd4254801d00120a2c08c81131226089a00bc023167a00140308103032d0036007803700462cf40258b330ed6017c49086670eb600340238b2f112e01241b3808d019e08a2006c009167a008c0258b33010a00347a5892100d2169c02a800f006a002400f80030036013c288804b00be11bc2d38ddb0b3214bc766855b1ac21a2c73282b5036e19f43428eb7023224842cd8db10ebe2644077825f00ce004c00b814b040e075c06b83e700a101a6004802308de1bac39280cd093a0bd401b8009165e225c0804067806a007c00d8003009e2cf400780371ac20ad40db8db10ebe264412f855b0d16399433e868501de3b3449085990a6a169c6ed820701ae0f9c76a83030a3e098c44d8b2f133e0ed2031c0090dce247a02fc0091672012c59980850019012e00482d50095014676a83031136147c12b404b801224842c48009161a099422b81070e9e1bac48f80230012007459786eb020e1b7c2d3809f025e14cc2378091060a0dfc24a8499115a086c45483428087008c1048b3c804f007c01a80ea80473adc59e8037009e000c00f80671bb6017c6b082b500460e340258027008606dc57280ef041a3d2c599876b00a2053c0318e6516823b3479d8b3f04be02ac0b98207006e003c59e88910189017e0048b3f0dd62d0408386df048d017600481bd0dda0874050840500b9008e0048b410dd62cfc08c8511175e01a40838151123e063423c80110382008c2b5805e80d3006c00f804f0006003c028855b00ce376c0138e651a9e229413d848d05a21a140218d6100d603bc0348eb704be01b46b08d4f19be2d12036c5290a421d943a38161041901ae00f88a504f6376c57281b70a0a14a2034c01f001e000c00d804f0012010c7668027167e3adc06b8ed516822ebc2cf80510ab6019c6ed8e651a9e229413d848d05a21a1428881190516166c3758f3b04be03bc1f38903060611bc3738179123e226c00887b303ae2d74009814a80cf169c5a04063875a2cfa02fc009167e04642cd859f034a054412880a101761014057805d81ea2d2a013c00916822cfc02e8b33020e143c013405196822ce459f805d16660c641234027804e05ac2b040478b4e2d02021c3631682006c00f804f167a00240018eb71bb6011c6b082b5071a012c02181b715ca057c0918b33167e08340e4808501ae0036004803708e60c6437586e7004e247c0068897165d011e0048b3f0b36041c237812f0a661bac2cf84d70b12021416a825311c6174413283cf07c203e404f84571695010e07f801f0012007459e8037001e1bac6ed820b167e2ccc490805f071a1dac1038051000a083c07e806d051622440238189037211bc08c807b020a0adc19488670f3e03ec0d98b2f167223d41c8804280bf2cf4004801d003e00dc4908d611bb6082c59f8d4f051604641c68207000a083c02f807b056e120c07d81e10a0a1482023c037041e24844784021965e002400780370b121bac4d580d9041200f43b58319087a248430c8897028e02340298047012a214c0678131009200843a18a790e49016e01b8483127208ac1104049806e003c44b808d031d00f6004800f006e248437585a7167a162402e8b3f041200f43b58b2f0c32225c0a3804900b600dc02e8b3d0b4e012401e876b165e225c0a3804680b726ac029848f10a604c4010872514f20332029c7910f161e4c12e812a80430024022828b0b121bac18c843d07da120c3a48939116e1ec435080790042014a023c0090dd60b540b18533025e2cfc1048589051614644d586e70222011c2bf8025116e0244029c9a30ded01260018035006e007c01e85a7165e225c490808d009236c425f8ddb01922b94403805d1d6e2cf40298207071a0dda029c0090036000c027800f006e2cfc009801715c2049c44b86191e96082479c85891d9a057c05581231cce240c468814901da0d9c06d8213044a04d43e688b7048a02a424781ac809300dc01e876b00ba2cfc59e85a71242083c09f810b03fd00f601b8b3d00ba2cfc2d38921165e018c081803d000a083c2d68196807b013c0018035003e006c0078037167a018c07381030b4e376c6a788a504f6017459f8cdf04b6012c02d8b2f112e011428c828b1e963ce475b8ecd124236c4103815f0246240c034801b0012007c001804f001e00dc02e8f39167a3adc2d38ddb1a9e229413d8b3f19be096c025805b040e057c0918903165e248444b806301ce040c393812b0746))) (q (q (ReplayFast.packedGroup 5 0x540078009167a008c01b8043000200240078023167a000c01b85a7000a2ccc490803d165e225c0468095019e01240f6876b0b121bac51c8619001600343c089eb00ea014c24780210026116402b878511e9000602289ab051604342d386eb000a2ccc01e8b2f14721864005820b063210f444b892103da033c0038019006e003c011804505160014599803d087a030434a88f50d4200040bb81f880331d542da89bf1392275c10b824b00e60354241842b0e9e0afc0b28226802b086408585ad01a20102003c009000e1624127812708b2090c06083d707be27da002c009000e008c0078037167a010c00280150906003409785330e9224842cd859f0a0613e42c486eb12722cbc115801903da2e540f983a3027610dc133802501da175c14580790072062c53486ef033608742738201047e13341e68352804b008c0218b3d001200dc4908015090600640f681f30206042c0028b2f0dd624e42c484f90a062ebc3a4812f0b4e2ce421e80330076009404880a1047e066c317871b0fee1eea012c035003e002402780030b4e376c0028cdf005200dc59e800f0012010c01180150dd624e401284831242162427c848108fe14cc0978005001a082c10c8217016a016c0f688c902ee02740378457116e090c1f0833c80532ce401e8d63103a081c00a86eb1272399c0128f4b1b6212fc0648ae5100e003479c8ae101563ada00cc037167a00240038023008600543758939004a08ac241858909f2140c5d7848108fe14cc09780050e0600641d180e7027600b41338b6b005200240078037167a010c011801509061bac49c822b0032039c0168b6b0a0613e409d8267000a16240978703004a2cbc299800d01da175c0d7802e80532ce404e843d0076115c55e892704860f644114019801200dc59e800f0086001400a84831242162409787030dd624e4012822b09f2140c299800d042e07cc02d80f70032091417c833d0bae1cc413a8038803300dc59e80090086008c00380150dd6248402d88c90906085c0028589025e1c0c49c802509f22ebc240847f0a66003459c809d00de10f422b88b704860cf41e883d91579001601b8b3d002a120c002820f16d5005600a8b3906320b7200ac01500322cf400480070046010c09486eb0dbe167c08183a302a2234400682d5146e04bc299874f045600e447183710b3610dc10980b302e9006659e8023003a002400a815105162344006812f0a6616641f9850b0a2e00a401b8b3d0012008c468801500320424490802b0012167c0a885330b32145c285812f0b16061c04d8031004a28da018c0091346115c05d84e701ea02842028b4a8057) (ReplayFast.packedGroup 3 0x7e00f8206801f2cf401b80ed001d000e00180ee805b007c345401b803618c2015c04f113500a600f82b4804f006c4ee4025803e06da010c04f120500660278302802b1ed4011401380361a12008c55b001d002e47f800e8013083c01b4007806e003c59e8003009e008c01a801f003600146b0868b056a337c12681b70002399433e8b390ab61a145998b2f112e1864490800d1e7215bc005817700223d2c6d8804d19961d7c6a7899109f6009c4ee86310fba079448180070b4e376a003c1df0a7e17a40e48303039607c444d87df13b614ea000c00f00862cf40118037165e0014599803d1472225c30c89210b4e)) (q (ReplayFast.packedGroup 2 0x1466f824d165e2ccc490800d003e00240118017001e002c00389a1006d001e665801d0105000e00d8f4b001a3ce40038001000a3584016802919be09340128e650cfa2ce4008801315ca000c01080271d9a1f7409e8019039607c47ac8f5b002a13c401583b5167900ae0158ed514fe3ada011c0610045) (ReplayFast.packedGroup 0 0xb410002169c6ed40018002399400180011672))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000000000000000000000000008000080089000000020200060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000000000000000000000000008000080089000000020200060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000000000000000000000000008000080089000000020200060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 45, 53, 84, 87, 91, 103, 123, 230, 234] 0x44000000000000000000000000008000080089000000020200060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j10.mp hpred)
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
